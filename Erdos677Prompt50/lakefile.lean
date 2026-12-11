import Lake
open Lake DSL

package «Erdos677Prompt50» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «Erdos677Prompt50» where
  roots := #[`Erdos677Prompt50]
