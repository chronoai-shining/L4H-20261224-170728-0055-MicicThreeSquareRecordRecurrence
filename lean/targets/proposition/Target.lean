import Mathlib.Data.Nat.Nth

def micicTriple (k x y z : ℕ) : Prop :=
  z ≤ y ∧ y ≤ x ∧ k = x^2 + y^2 + z^2

def micicSpread (k d : ℕ) : Prop :=
  (∃ x y z : ℕ, micicTriple k x y z ∧ x - z = d) ∧
  ∀ x y z : ℕ, micicTriple k x y z → d ≤ x - z

def micicRecord (k : ℕ) : Prop :=
  0 < k ∧ ∃ d : ℕ, micicSpread k d ∧
    ∀ j e : ℕ, 0 < j → j < k → micicSpread j e → e < d

noncomputable def micicIndex (n : ℕ) : ℕ :=
  Nat.nth micicRecord (n - 1)

def wishpool_target_prop : Prop :=
  (List.range 12).map (fun i => micicIndex (i+1)) =
    [1,4,10,16,37,58,64,130,148,232,256,445] ∧
  ∀ n : ℕ, 13 ≤ n → micicIndex n = 4 * micicIndex (n - 5)
