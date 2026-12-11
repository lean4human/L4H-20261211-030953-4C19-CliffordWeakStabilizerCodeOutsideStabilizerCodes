import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (d : ℕ) (G : Type) (groupG : Group G),
    letI : Group G := groupG
    let V := EuclideanSpace ℂ (Fin d)
    ∃ (π : G → Matrix (Fin d) (Fin d) ℂ) (W : Submodule ℂ V),
      let act (x : G) (v : V) : V := Matrix.toEuclideanLin (π x) v
      let invariantUnder (H : Subgroup G) (U : Submodule ℂ V) : Prop :=
        ∀ x : H, ∀ v ∈ U, act (x : G) v ∈ U
      let isEigenspace (H : Subgroup G) : Prop :=
        ∃ f : H → ℂ, (∀ x, ‖f x‖ = 1) ∧
          ∀ v : V, v ∈ W ↔ ∀ x : H, act (x : G) v = f x • v
      0 < d ∧
      Finite G ∧
      W ≠ ⊥ ∧
      (∀ x, π x ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      (∀ x y, ∃ c : ℂ, ‖c‖ = 1 ∧ π x * π y = c • π (x * y)) ∧
      (∀ x y, (∃ c : ℂ, ‖c‖ = 1 ∧ π x = c • π y) → x = y) ∧
      (∀ U : Submodule ℂ V, invariantUnder ⊤ U → U = ⊥ ∨ U = ⊤) ∧
      (∃ H : Subgroup G, isEigenspace H) ∧
      (∃ L : Subgroup G,
        invariantUnder L W ∧
        (∀ U : Submodule ℂ V, U ≤ W → invariantUnder L U → U = ⊥ ∨ U = W) ∧
        L.index * Module.finrank ℂ W = d) ∧
      ¬ ∃ N : Subgroup G, N.Normal ∧ isEigenspace N
