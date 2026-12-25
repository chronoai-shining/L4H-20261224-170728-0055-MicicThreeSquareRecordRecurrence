import Mathlib
import Target

namespace Micic

private theorem sort_triple (n a b c : ℕ) (equal : n = a^2 + b^2 + c^2) :
    ∃ X Y Z, micicTriple n X Y Z ∧
      (X = a ∨ X = b ∨ X = c) ∧ (Z = a ∨ Z = b ∨ Z = c) := by
  rcases le_total a b with ab | ba
  · rcases le_total b c with bc | cb
    · exact ⟨c,b,a,⟨ab,bc,by rw [equal]; ring⟩,by simp,by simp⟩
    · rcases le_total a c with ac | ca
      · exact ⟨b,c,a,⟨ac,cb,by rw [equal]; ring⟩,by simp,by simp⟩
      · exact ⟨b,a,c,⟨ca,ab,by rw [equal]; ring⟩,by simp,by simp⟩
  · rcases le_total a c with ac | ca
    · exact ⟨c,a,b,⟨ba,ac,by rw [equal]; ring⟩,by simp,by simp⟩
    · rcases le_total b c with bc | cb
      · exact ⟨a,c,b,⟨bc,ca,by rw [equal]; ring⟩,by simp,by simp⟩
      · exact ⟨a,b,c,⟨cb,ba,equal⟩,by simp,by simp⟩

private theorem shorter_of_split_largest {n x y u v : ℕ} (triple : micicTriple n x y 0)
    (hu : 0 < u) (hv : 0 < v) (hs : u^2 + v^2 = x^2) :
    ∃ X Y Z, micicTriple n X Y Z ∧ X - Z < x := by
  have ux : u < x := by
    have h : u^2 < x^2 := by have := pow_pos hv 2; omega
    exact (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide)).mp h
  have vx : v < x := by
    have h : v^2 < x^2 := by have := pow_pos hu 2; omega
    exact (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide)).mp h
  have norm : n = u^2 + v^2 + y^2 := by simpa [hs] using triple.2.2
  obtain ⟨X,Y,Z,h,Xmem,Zmem⟩ := sort_triple n u v y norm
  refine ⟨X,Y,Z,h,?_⟩
  have yx := triple.2.1
  rcases Xmem with rfl | rfl | rfl
  · omega
  · omega
  · rcases Zmem with rfl | rfl | rfl <;> omega

private theorem shorter_of_split_middle {n x y u v : ℕ} (triple : micicTriple n x y 0)
    (hu : 0 < u) (hv : 0 < v) (hs : u^2 + v^2 = y^2) :
    ∃ X Y Z, micicTriple n X Y Z ∧ X - Z < x := by
  have uy : u < y := by
    have h : u^2 < y^2 := by have := pow_pos hv 2; omega
    exact (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide)).mp h
  have vy : v < y := by
    have h : v^2 < y^2 := by have := pow_pos hu 2; omega
    exact (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide)).mp h
  have yx := triple.2.1
  have norm : n = x^2 + u^2 + v^2 := by
    rw [add_assoc,hs]
    simpa using triple.2.2
  rcases le_total u v with h | h
  · exact ⟨x,v,u,⟨h,vy.le.trans yx,by rw [norm]; ring⟩,by omega⟩
  · exact ⟨x,u,v,⟨h,uy.le.trans yx,norm⟩,by omega⟩

private theorem no_prime_square {p a : ℕ} (hp : p.Prime) (eq : p = a ^ 2) : False := by
  have mul : p = a*a := by simpa [pow_two] using eq
  have div : a ∣ p := ⟨a,mul⟩
  rcases (Nat.dvd_prime hp).mp div with one | exact_p
  · have hp2 := hp.two_le
    simp [one] at mul
    omega
  · have le := Nat.mul_le_mul_left p hp.two_le
    rw [exact_p] at mul
    rw [← mul] at le
    have positive := hp.pos
    omega

private theorem split_prime_square {p : ℕ} (prime : p.Prime) (residue : p % 4 = 1) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u^2 + v^2 = p^2 := by
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨a,b,equal⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have pa : 0 < a := by
    by_contra! ha
    exact no_prime_square prime (by simpa [show a = 0 by omega] using equal.symm)
  have pb : 0 < b := by
    by_contra! hb
    exact no_prime_square prime (by simpa [show b = 0 by omega] using equal.symm)
  have distinct : a ≠ b := by
    intro eq
    rw [eq] at equal
    omega
  have build (s t : ℕ) (order : t < s) (positive : 0 < t) (eq : s^2 + t^2 = p) :
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u^2 + v^2 = p^2 := by
    have spos : 0 < s := positive.trans order
    have lt : t^2 < s^2 := pow_lt_pow_left₀ order (Nat.zero_le _) (by decide)
    refine ⟨s^2 - t^2,2*s*t,by omega,by positivity,?_⟩
    have intEq : (s : ℤ)^2 + (t : ℤ)^2 = p := by exact_mod_cast eq
    zify [lt.le]
    rw [← intEq]
    ring
  rcases lt_or_gt_of_ne distinct with ab | ba
  · exact build b a ab pa (by simpa [add_comm] using equal)
  · exact build a b ba pb equal

theorem zero_root_has_shorter_spread {n x y p : ℕ} (positive : 0 < n)
    (triple : micicTriple n x y 0) (prime : p.Prime) (residue : p % 4 = 1)
    (factor : p ∣ x ∨ (0 < y ∧ p ∣ y)) :
    ∃ X Y Z, micicTriple n X Y Z ∧ X - Z < x := by
  obtain ⟨u,v,hu,hv,split⟩ := split_prime_square prime residue
  rcases factor with ⟨m,eq⟩ | ⟨hy,m,eq⟩
  · have hm : 0 < m := by
      by_contra! h
      have hx : x = 0 := by simp [eq,show m = 0 by omega]
      have hy : y = 0 := by have := triple.2.1; omega
      have : n = 0 := by simpa [hx,hy] using triple.2.2
      omega
    apply shorter_of_split_largest triple (u := u*m) (v := v*m) (by positivity) (by positivity)
    calc
      _ = (u^2+v^2)*m^2 := by ring
      _ = x^2 := by rw [split,eq]; ring
  · have hm : 0 < m := by
      by_contra! h
      simp [eq,show m = 0 by omega] at hy
    apply shorter_of_split_middle triple (u := u*m) (v := v*m) (by positivity) (by positivity)
    calc
      _ = (u^2+v^2)*m^2 := by ring
      _ = y^2 := by rw [split,eq]; ring

theorem example_1282 : micicSpread 1282 1 := by
  refine ⟨⟨21,21,20,by norm_num [micicTriple]⟩,?_⟩
  intro x y z h
  obtain ⟨zy,yx,norm⟩ := h
  by_contra! small
  have eqX : x = z := by omega
  have eqY : y = z := by omega
  rw [eqX,eqY] at norm
  omega

#print axioms zero_root_has_shorter_spread
#print axioms example_1282

end Micic
