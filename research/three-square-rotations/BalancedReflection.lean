import Target
import Mathlib.Tactic

theorem micic_reflection_reduces {n x y z : ℕ} (h : micicTriple n x y z)
    (v : ℤ) (sign : v = (z : ℤ) ∨ v = -(z : ℤ))
    (divides : (3 : ℤ) ∣ (x : ℤ) + y + v)
    (wide : 4 * (y : ℤ) + v + 3 * z < 2 * x) :
    ∃ X Y Z : ℕ, micicTriple n X Y Z ∧ X - Z < x - z := by
  obtain ⟨t, ht⟩ := divides
  let A : ℤ := 2 * t - v
  let B : ℤ := 2 * t - y
  let C : ℤ := x - 2 * t
  have hzy : (z : ℤ) ≤ y := by exact_mod_cast h.1
  have hyx : (y : ℤ) ≤ x := by exact_mod_cast h.2.1
  have hn : (n : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by
    exact_mod_cast h.2.2
  have upper : v ≤ (z : ℤ) := sign.elim (by omega) (by omega)
  have lower : -(z : ℤ) ≤ v := sign.elim (by omega) (by omega)
  have cv : 0 ≤ C := by dsimp [C]; omega
  have cb : C ≤ B := by dsimp [C,B]; omega
  have ba : B ≤ A := by dsimp [A,B]; omega
  have av : 0 ≤ A := cv.trans (cb.trans ba)
  have bv : 0 ≤ B := cv.trans cb
  have square : v ^ 2 = (z : ℤ) ^ 2 := sign.elim (fun e => by rw [e]) (fun e => by rw [e]; ring)
  have norm : A ^ 2 + B ^ 2 + C ^ 2 = (n : ℤ) := by
    calc
      _ = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + v ^ 2 + 4 * t * (3 * t - ((x : ℤ) + y + v)) := by
        dsimp [A,B,C]
        ring
      _ = _ := by rw [ht, sub_self, mul_zero, add_zero, square, hn]
  have narrow : A - C < (x : ℤ) - z := by dsimp [A,C]; omega
  refine ⟨A.toNat, B.toNat, C.toNat, ⟨by omega, by omega, ?_⟩, by omega⟩
  zify
  rw [Int.toNat_of_nonneg av, Int.toNat_of_nonneg bv, Int.toNat_of_nonneg cv]
  exact norm.symm

theorem micic_reflection_plus {n x y z : ℕ} (h : micicTriple n x y z)
    (divides : (3 : ℤ) ∣ (x : ℤ) + y + z) (hwide : 2 * (y + z) < x) :
    ∃ X Y Z : ℕ, micicTriple n X Y Z ∧ X - Z < x - z := by
  have wider : 2 * ((y : ℤ) + z) < x := by exact_mod_cast hwide
  exact micic_reflection_reduces h z (Or.inl rfl) divides (by omega)

theorem micic_reflection_minus {n x y z : ℕ} (h : micicTriple n x y z)
    (divides : (3 : ℤ) ∣ (x : ℤ) + y - z) (hwide : 2 * y + z < x) :
    ∃ X Y Z : ℕ, micicTriple n X Y Z ∧ X - Z < x - z := by
  have wider : 2 * (y : ℤ) + z < x := by exact_mod_cast hwide
  exact micic_reflection_reduces h (- (z : ℤ)) (Or.inr rfl)
    (by simpa only [sub_eq_add_neg] using divides) (by omega)

private theorem micic_sort_shorter {n x z : ℕ} {a b c : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ))
    (ab : |a - b| < (x : ℤ) - z) (ac : |a - c| < (x : ℤ) - z)
    (bc : |b - c| < (x : ℤ) - z) :
    ∃ X Y Z : ℕ, micicTriple n X Y Z ∧ X - Z < x - z := by
  have hab := abs_lt.mp ab
  have hac := abs_lt.mp ac
  have hbc := abs_lt.mp bc
  have finish (A B C : ℤ) (hc : 0 ≤ C) (order₁ : C ≤ B) (order₂ : B ≤ A)
      (hn : A ^ 2 + B ^ 2 + C ^ 2 = (n : ℤ)) (gap : A - C < (x : ℤ) - z) :
      ∃ X Y Z : ℕ, micicTriple n X Y Z ∧ X - Z < x - z := by
    refine ⟨A.toNat, B.toNat, C.toNat, ⟨by omega, by omega, ?_⟩, by omega⟩
    zify
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hc]
    exact hn.symm
  rcases le_total a b with h₁ | h₁ <;> rcases le_total b c with h₂ | h₂ <;>
    rcases le_total a c with h₃ | h₃ <;> first
      | exact finish c b a ha (by omega) (by omega) (by linarith only [hs]) (by omega)
      | exact finish b c a ha (by omega) (by omega) (by linarith only [hs]) (by omega)
      | exact finish b a c hc (by omega) (by omega) (by linarith only [hs]) (by omega)
      | exact finish c a b hb (by omega) (by omega) (by linarith only [hs]) (by omega)
      | exact finish a c b hb (by omega) (by omega) (by linarith only [hs]) (by omega)
      | exact finish a b c hc (by omega) (by omega) (by linarith only [hs]) (by omega)

theorem micic_rotation_five_extremes {n x y z : ℕ} (h : micicTriple n x y z)
    (v : ℤ) (sign : v = (z : ℤ) ∨ v = -(z : ℤ))
    (divides : (5 : ℤ) ∣ 3 * (x : ℤ) + 4 * v) (wide : y + 2 * z < x) :
    ∃ X Y Z : ℕ, micicTriple n X Y Z ∧ X - Z < x - z := by
  obtain ⟨a, ha⟩ := divides
  have divC : (5 : ℤ) ∣ 4 * (x : ℤ) - 3 * v := ⟨3 * a - x - 3 * v, by omega⟩
  obtain ⟨c, hc⟩ := divC
  have hzv : -(z : ℤ) ≤ v ∧ v ≤ z := sign.elim (by omega) (by omega)
  have hzy : (z : ℤ) ≤ y := by exact_mod_cast h.1
  have hr : (y : ℤ) + 2 * z < x := by exact_mod_cast wide
  have hn : (n : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by
    exact_mod_cast h.2.2
  have square : v ^ 2 = (z : ℤ) ^ 2 := sign.elim (fun e => by rw [e]) (fun e => by rw [e]; ring)
  have scaled : (5 * a) ^ 2 + (5 * c) ^ 2 = 25 * ((x : ℤ) ^ 2 + v ^ 2) := by
    rw [← ha, ← hc]
    ring
  have norm : a ^ 2 + (y : ℤ) ^ 2 + c ^ 2 = (n : ℤ) := by
    nlinarith only [scaled, hn, square]
  exact micic_sort_shorter (a := a) (b := y) (c := c) (by omega) (by positivity) (by omega) norm
    (abs_lt.mpr (by omega)) (abs_lt.mpr (by omega)) (abs_lt.mpr (by omega))

theorem micic_rotation_five_smaller {n x y z : ℕ} (h : micicTriple n x y z)
    (v : ℤ) (sign : v = (z : ℤ) ∨ v = -(z : ℤ))
    (divides : (5 : ℤ) ∣ 3 * (y : ℤ) + 4 * v) (wide : y + 2 * z < x)
    (tail : 3 * z < y) : ∃ X Y Z : ℕ, micicTriple n X Y Z ∧ X - Z < x - z := by
  obtain ⟨a, ha⟩ := divides
  have divC : (5 : ℤ) ∣ 4 * (y : ℤ) - 3 * v := ⟨3 * a - y - 3 * v, by omega⟩
  obtain ⟨c, hc⟩ := divC
  have hzv : -(z : ℤ) ≤ v ∧ v ≤ z := sign.elim (by omega) (by omega)
  have hr : (y : ℤ) + 2 * z < x := by exact_mod_cast wide
  have ht : 3 * (z : ℤ) < y := by exact_mod_cast tail
  have hn : (n : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by
    exact_mod_cast h.2.2
  have square : v ^ 2 = (z : ℤ) ^ 2 := sign.elim (fun e => by rw [e]) (fun e => by rw [e]; ring)
  have scaled : (5 * a) ^ 2 + (5 * c) ^ 2 = 25 * ((y : ℤ) ^ 2 + v ^ 2) := by
    rw [← ha, ← hc]
    ring
  have norm : a ^ 2 + (x : ℤ) ^ 2 + c ^ 2 = (n : ℤ) := by
    nlinarith only [scaled, hn, square]
  have bounds : (z : ℤ) < a ∧ a < x ∧ (z : ℤ) < c ∧ c < x := by omega
  exact micic_sort_shorter (a := a) (b := x) (c := c) (by omega) (by positivity) (by omega) norm
    (abs_lt.mpr (by omega)) (abs_lt.mpr (by omega)) (abs_lt.mpr (by omega))
