JAVA ?= /opt/homebrew/opt/openjdk/bin/java
TLA_JAR ?= .tools/tla2tools.jar
DRT_CASES ?= 5000
TRACE_SEEDS ?= 1 2 3 4 5 6 7 8 9 10
AENEAS_DIR ?= .tools/aeneas

.PHONY: check-all check-tla check-trace check-lean check-aeneas extract-aeneas check-rust check-drt

check-all: check-tla check-trace check-lean check-aeneas check-rust check-drt
check-tla:
	cd spec/tla && $(JAVA) -XX:+UseParallelGC -cp ../../$(TLA_JAR) tlc2.TLC -deadlock -workers auto -config XProxy.cfg XProxy.tla

check-trace:
	@for seed in $(TRACE_SEEDS); do \
		cargo run --quiet -p proxy-runtime --bin emit_trace -- --seed $$seed spec/tla/runtime_trace.ndjson; \
		(cd spec/tla && $(JAVA) -XX:+UseParallelGC -cp ../../$(TLA_JAR) tlc2.TLC -workers 1 -config XProxyTrace.cfg XProxyTrace.tla >/dev/null) || { \
			echo "TRACE VALIDATION FAILED on seed $$seed" >&2; \
			rm -f spec/tla/runtime_trace.ndjson; \
			exit 1; \
		}; \
	done
	@echo "TRACE VALIDATION POSITIVE CHECK PASSED: all $(words $(TRACE_SEEDS)) randomized chaos traces accepted by XProxyTrace.tla."
	cargo run --quiet -p proxy-runtime --bin emit_trace -- --invalid-flush-order spec/tla/runtime_trace_invalid.ndjson
	@cd spec/tla && sed 's/runtime_trace.ndjson/runtime_trace_invalid.ndjson/' XProxyTrace.cfg > XProxyTraceInvalid.cfg && \
		out=$$($(JAVA) -XX:+UseParallelGC -cp ../../$(TLA_JAR) tlc2.TLC -workers 1 -config XProxyTraceInvalid.cfg XProxyTrace.tla 2>&1 || true); \
		rm -f runtime_trace.ndjson runtime_trace_invalid.ndjson XProxyTraceInvalid.cfg; \
		if printf '%s\n' "$$out" | grep -q "Error: Deadlock reached\."; then \
			echo "TRACE VALIDATION NEGATIVE CHECK PASSED: TLC rejected invalid FlushBeforeDNAT trace (Deadlock at illegal step)."; \
		else \
			echo "ERROR: expected TLC Deadlock rejection on invalid trace, got:" >&2; \
			printf '%s\n' "$$out" >&2; \
			exit 1; \
		fi

check-lean:
	cd spec/lean && lake build

check-rust:
	cargo test --workspace

check-drt: check-lean
	DRT_CASES=$(DRT_CASES) cargo run --release -p proxy-drt

extract-aeneas:
	mkdir -p .tools/llbc spec/aeneas/ProxyCore
	PATH="$$HOME/.cargo/bin:$$PATH" $(AENEAS_DIR)/charon cargo \
		--preset=aeneas \
		--start-from=proxy_core::verified \
		--exclude='core::fmt' \
		--exclude='proxy_core::verified::{core::fmt::Debug for _}' \
		--dest-file=.tools/llbc/proxy_core_verified.llbc \
		-- --manifest-path crates/proxy-core/Cargo.toml
	$(AENEAS_DIR)/aeneas -backend lean .tools/llbc/proxy_core_verified.llbc \
		-dest spec/aeneas -subdir /ProxyCore -split-files -namespace ProxyCore

check-aeneas:
	cd spec/aeneas && lake build
