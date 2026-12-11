# syntax=docker/dockerfile:1
FROM rust:1-slim-trixie AS builder
WORKDIR /work
COPY Cargo.toml Cargo.lock ./
COPY crates ./crates
RUN RUSTFLAGS="-D warnings" cargo build --release -p proxy-linux

FROM gcr.io/distroless/cc-debian13:nonroot
COPY --from=builder /work/target/release/proxy-linux /usr/local/bin/proxy-linux
USER 0:0
ENTRYPOINT ["/usr/local/bin/proxy-linux"]
CMD ["watch"]
