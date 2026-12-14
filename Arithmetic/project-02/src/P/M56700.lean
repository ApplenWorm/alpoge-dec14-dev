import P.M82452

noncomputable section
namespace w439130.v240138.w881490
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω] {B : Subring K} {g : B →+* Ω}

def w145145 (g : B →+* Ω) (p : B[X]) : Prop := ∀ i, g (p.coeff i) = 0

theorem w619457 {x : K} (x0 : x ≠ 0) (q : B[X]) (h : eval₂ B.subtype x⁻¹ q = 1) :
    eval₂ B.subtype x (reflect q.natDegree q) = x ^ q.natDegree := by
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero x0)
  have e := eval₂_reflect_mul_pow B.subtype x⁻¹ q.natDegree q le_rfl
  rw [h, invOf_eq_inv, inv_inv] at e
  calc eval₂ B.subtype x (reflect q.natDegree q)
      = eval₂ B.subtype x (reflect q.natDegree q) * x⁻¹ ^ q.natDegree * x ^ q.natDegree := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ x0, one_pow, mul_one]
    _ = x ^ q.natDegree := by rw [e, one_mul]

theorem reduce (hE : v110078 B g) {x : K} (x0 : x ≠ 0) {p q : B[X]} (hp : w145145 g p) (hq : w145145 g q)
    (hpx : eval₂ B.subtype x p = 1) (w255491 : eval₂ B.subtype x⁻¹ q = 1) (hd : q.natDegree ≤ p.natDegree)
    (hn : 0 < p.natDegree) :
    ∃ p' : B[X], w145145 g p' ∧ eval₂ B.subtype x p' = 1 ∧ p'.natDegree < p.natDegree := by
  set n := p.natDegree
  set k := q.natDegree
  set s : B[X] := reflect k q - X ^ k
  have w986635 : eval₂ B.subtype x s = 0 := by
    rw [eval₂_sub, w619457 x0 q w255491, eval₂_X_pow, sub_self]
  set u : B := q.coeff 0 - 1
  have w884060 : g u ≠ 0 := by simp [u, hq 0]
  set v : B := ⟨_, v807956 hE w884060⟩
  have w606797 : u * v = 1 := Subtype.ext (mul_inv_cancel₀ (w122703 w884060))
  have sk : s.coeff k = u := by
    rw [coeff_sub, coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_X_pow_self]
  have w508339 : s.natDegree ≤ k := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have rj : revAt k j = j := by rw [← revAtFun_eq]; exact ite_eq_right (by omega)
    rw [coeff_sub, coeff_reflect, rj,
      coeff_eq_zero_of_natDegree_lt hj, coeff_X_pow, ite_eq_right (by omega), sub_zero]
  set r : B[X] := X ^ (n - k) * s
  have w057762 : r.coeff n = u := by
    rw [coeff_X_pow_mul', ite_eq_left (Nat.sub_le n k), show n - (n - k) = k by omega, sk]
  have w578787 : r.natDegree ≤ n :=
    natDegree_mul_le.trans (by have := natDegree_X_pow_le (R := B) (n - k); omega)
  set c : B := p.coeff n * v
  refine ⟨p - C c * r, fun i => ?_, ?_, ?_⟩
  · rw [coeff_sub, coeff_C_mul, map_sub, map_mul, map_mul, hp i, hp n]
    ring
  · rw [eval₂_sub, eval₂_mul, eval₂_mul, w986635, mul_zero, mul_zero, sub_zero, hpx]
  · have w466488 : (p - C c * r).natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans w578787))
    have cn : (p - C c * r).coeff n = 0 := by
      rw [coeff_sub, coeff_C_mul, w057762, mul_assoc, mul_comm v u, w606797, mul_one, sub_self]
    refine lt_of_le_of_ne w466488 fun e => ?_
    have w702372 : (p - C c * r).leadingCoeff = 0 := by rw [leadingCoeff, e, cn]
    rw [leadingCoeff_eq_zero] at w702372
    rw [w702372, natDegree_zero] at e
    omega

theorem v929462 {x : K} {p : B[X]} (hp : w145145 g p) (hpx : eval₂ B.subtype x p = 1) (h0 : p.natDegree = 0) : False := by
  rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hpx
  have e : p.coeff 0 = 1 := Subtype.ext hpx
  have z := hp 0
  rw [e, map_one] at z
  exact one_ne_zero z

theorem o097893 (hE : v110078 B g) (N : ℕ) : ∀ x : K, x ≠ 0 → ∀ p q : B[X], w145145 g p → w145145 g q →
    eval₂ B.subtype x p = 1 → eval₂ B.subtype x⁻¹ q = 1 → p.natDegree + q.natDegree ≤ N → False := by
  induction N with
  | zero => intro x _ p q hp _ hpx _ hN; exact v929462 hp hpx (by omega)
  | succ N ih =>
    intro x x0 p q hp hq hpx w255491 hN
    rcases le_total q.natDegree p.natDegree with h | h
    · rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
      · exact v929462 hp hpx h0
      · obtain ⟨p', h1, h2, h3⟩ := reduce hE x0 hp hq hpx w255491 h h0
        exact ih x x0 p' q h1 hq h2 w255491 (by omega)
    · rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
      · exact v929462 hq w255491 h0
      · have w031730 : eval₂ B.subtype x⁻¹⁻¹ p = 1 := by rwa [inv_inv]
        obtain ⟨q', h1, h2, h3⟩ := reduce hE (inv_ne_zero x0) hq hp w255491 w031730 h h0
        exact ih x x0 p q' hp h1 hpx h2 (by omega)

theorem val [IsAlgClosed Ω] (hE : v110078 B g) {x : K} (x0 : x ≠ 0) : x ∈ B ∨ x⁻¹ ∈ B := by
  by_contra c
  rw [not_or] at c
  rcases v365672 hE x with ⟨ω, hω⟩ | ⟨p, hp, hpx⟩
  · exact c.1 (hE x ω hω)
  rcases v365672 hE x⁻¹ with ⟨ω, hω⟩ | ⟨q, hq, w255491⟩
  · exact c.2 (hE _ ω hω)
  exact o097893 hE _ x x0 p q hp hq hpx w255491 le_rfl

end w439130.v240138.w881490
