import Lake
open Lake DSL

require aeneas from "../../.tools/aeneas/backends/lean"

package «proxy-core-aeneas» where
  leanOptions := #[⟨`weak.linter.dupNamespace, false⟩]

@[default_target]
lean_lib «ProxyCore»
