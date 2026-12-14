import P.M93538

noncomputable section
namespace w439130.w618655.w584360
open w902588 w497509
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (L : w325526)
include L

theorem w826404 {P : w877358 k K} {a b : ℤ} {f : K} (h : P.v494659 a f) (hb : b ≤ a) : P.v494659 b f :=
  h.imp id (le_trans hb)

theorem w778331 {P : w877358 k K} {a : ℤ} {f g : K} (h1 : P.v494659 a f) (h2 : P.v494659 a g) :
    P.v494659 a (f + g) := L.w252861 k K P a f g h1 h2

theorem w058150 {P : w877358 k K} {a b : ℤ} {f g : K} (h1 : P.v494659 a f) (h2 : P.v494659 b g) :
    P.v494659 (a + b) (f * g) := by
  by_cases hf : f = 0
  · left; simp [hf]
  by_cases hg : g = 0
  · left; simp [hg]
  rcases h1 with h1 | h1
  · exact absurd h1 hf
  rcases h2 with h2 | h2
  · exact absurd h2 hg
  right; rw [L.w633397 k K P f g hf hg]; omega

theorem w133803 (P : w877358 k K) (c : k) : P.v494659 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.w041664 k K P c hc]

theorem w372545 (P : w877358 k K) (m : ℕ) : P.v494659 0 (m : K) := by
  rw [← map_natCast (algebraMap k K) m]; exact w133803 L P _

theorem w621548 {P : w877358 k K} {a : ℤ} {f : K} (h : P.v494659 a f) : P.v494659 a (-f) := by
  have h1 : P.v494659 0 (algebraMap k K (-1)) := w133803 L P (-1)
  have := w058150 L h1 h
  rw [map_neg, map_one, neg_one_mul, zero_add] at this
  exact this

theorem w305260 {P : w877358 k K} {a : ℤ} {f g : K} (h1 : P.v494659 a f) (h2 : P.v494659 a g) :
    P.v494659 a (f - g) := by
  rw [sub_eq_add_neg]; exact w778331 L h1 (w621548 L h2)

theorem w620740 {P : w877358 k K} {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.v121985 (f / g) = P.v121985 f - P.v121985 g := by
  rw [div_eq_mul_inv, L.w633397 k K P f g⁻¹ hf (inv_ne_zero hg), w926864 L hg]; ring

theorem v182947 {P : w877358 k K} {f : K} (hf : f ≠ 0) (m : ℕ) : P.v121985 (f ^ m) = m * P.v121985 f := by
  induction m with
  | zero =>
    have := L.w041664 k K P 1 one_ne_zero
    rw [map_one] at this; simp [this]
  | succ m ih =>
    rw [pow_succ, L.w633397 k K P _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem w262462 {P : w877358 k K} {a : ℤ} {f : K} (hf : f ≠ 0) : P.v494659 a f ↔ a ≤ P.v121985 f := by
  constructor
  · rintro (h | h)
    · exact absurd h hf
    · exact h
  · exact Or.inr

theorem w481346 {P : w877358 k K} {z : K} (hz : P.v121985 z = 1) : z ≠ 0 := by
  rintro rfl; rw [v511322] at hz; exact absurd hz (by norm_num)

theorem w682435 {P : w877358 k K} {z : K} (hz : P.v121985 z = 1) :
    ∀ c : k, z ≠ algebraMap k K c := by
  rintro c rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, v511322] at hz; exact absurd hz (by norm_num)
  · rw [L.w041664 k K P c hc] at hz; exact absurd hz (by norm_num)

theorem w088531 {P : w877358 k K} {z : K} (hz : P.v121985 z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : P.v494659 0 f) : P.v494659 0 (D f) := by
  let a : Derivation ℤ K K := D.restrictScalars ℤ
  have hc : ∀ c : k, a (algebraMap k K c) = algebraMap k K ((0 : Derivation ℤ k k) c) := by
    intro c; simp [a]
  have h := (L.w078483 k K P z a 0 hz hc).1
  have w922698 : a z ∈ P.R := by
    show D z ∈ P.R
    rw [hD]; exact P.R.one_mem
  have := h.mpr w922698 f ((L.w130204 k K P f).mpr hf)
  exact (L.w130204 k K P _).mp this

theorem w141374 {P : w877358 k K} {z : K} (hz : P.v121985 z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : f ≠ 0) : P.v494659 (P.v121985 f - 1) (D f) := by
  have w333658 := w481346 L hz
  rcases le_or_gt 0 (P.v121985 f) with hn | hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.v121985 f = m := ⟨(P.v121985 f).toNat, by omega⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exact w826404 L (w088531 L hz D hD (Or.inr (by omega))) (by omega)
    have hu : P.v494659 0 (f / z ^ m) := by
      right; rw [w620740 L hf (pow_ne_zero _ w333658), v182947 L w333658, hz, hm]; simp
    have hfu : f = f / z ^ m * z ^ m := by field_simp
    have hDf : D f = f / z ^ m * (m * z ^ (m - 1)) + z ^ m * D (f / z ^ m) := by
      conv_lhs => rw [hfu]
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one]
    rw [hDf]
    apply w778331 L
    · have h1 := w058150 L hu (w058150 L (w372545 L P m) (Or.inr (by
        rw [v182947 L w333658, hz, mul_one]) : P.v494659 ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact w826404 L h1 (by omega)
    · have h2 := w058150 L (Or.inr (by rw [v182947 L w333658, hz, mul_one]) : P.v494659 (m : ℤ) (z ^ m))
        (w088531 L hz D hD hu)
      exact w826404 L h2 (by omega)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.v121985 f = -m := ⟨(-P.v121985 f).toNat, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hu : P.v494659 0 (f * z ^ m) := by
      right; rw [L.w633397 k K P _ _ hf (pow_ne_zero _ w333658), v182947 L w333658, hz, hm]; simp
    have hlb := D.leibniz f (z ^ m)
    rw [Derivation.leibniz_pow] at hlb
    simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one] at hlb
    have w201816 : z ^ m * D f = D (f * z ^ m) - f * (m * z ^ (m - 1)) := by rw [hlb]; ring
    have h1 : P.v494659 (-1) (z ^ m * D f) := by
      rw [w201816]
      apply w305260 L (w826404 L (w088531 L hz D hD hu) (by norm_num))
      have := w058150 L (Or.inr (le_of_eq hm.symm) : P.v494659 (-(m : ℤ)) f)
        (w058150 L (w372545 L P m) (Or.inr (by
        rw [v182947 L w333658, hz, mul_one]) : P.v494659 ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact w826404 L this (by omega)
    have h2 : P.v494659 (-(m : ℤ)) (z ^ m)⁻¹ := by
      right; rw [w926864 L (pow_ne_zero _ w333658), v182947 L w333658, hz]; simp
    have := w058150 L h1 h2
    rw [mul_comm (z ^ m) (D f), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ w333658), mul_one] at this
    exact w826404 L this (by omega)

end w439130.w618655.w584360
