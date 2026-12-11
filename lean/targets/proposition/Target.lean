import Mathlib

-- Source: a numerical semigroup is an additive submonoid T ⊆ ℕ with finite complement (including ℕ).
def IsNumSG (T : AddSubmonoid ℕ) : Prop :=
  ((T : Set ℕ)ᶜ).Finite

-- Source: "A positive element of $T$ is indecomposable if it is not a sum of two positive
-- elements of $T$."
def indecomp (T : AddSubmonoid ℕ) : Set ℕ :=
  {h | h ∈ T ∧ 0 < h ∧ ¬ ∃ a b, a ∈ T ∧ b ∈ T ∧ 0 < a ∧ 0 < b ∧ a + b = h}

-- c = conductor (least n with n + ℕ ⊆ T), m = least positive member of T.
def wishpool_target_prop : Prop :=
  ∀ T : AddSubmonoid ℕ, IsNumSG T →
  ∀ c m : ℕ, IsLeast {n : ℕ | ∀ x, n ≤ x → x ∈ T} c → IsLeast {x : ℕ | x ∈ T ∧ 0 < x} m →
    AddSubmonoid.closure (indecomp T) = T ∧
    (∀ G : Set ℕ, (∀ g ∈ G, 0 < g) → AddSubmonoid.closure G = T → indecomp T ⊆ G) ∧
    (indecomp T).Finite ∧ (indecomp T).Nonempty ∧
    (∀ d : ℕ, (∀ h ∈ indecomp T, d ∣ h) → d = 1) ∧
    (∀ h ∈ indecomp T, h ≤ max m (c + m - 1))
