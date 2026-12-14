import Mathlib
import P.M98368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P.w171634

open Filter Topology Polynomial

noncomputable section

theorem w847654 (f : v129527) (g : ℂ → ℂ) (h : ((g : ℂ → ℂ) : w400965) = (f : w400965)) :
    v688623 f =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (by rw [w559492, h])

theorem w559176 (f g : v129527) : v688623 (f + g) =ᶠ[𝓝 0] v688623 f + v688623 g :=
  w847654 _ _ (by rw [Germ.coe_add, w559492, w559492]; rfl)

theorem w396657 (f g : v129527) : v688623 (f * g) =ᶠ[𝓝 0] v688623 f * v688623 g :=
  w847654 _ _ (by rw [Germ.coe_mul, w559492, w559492]; rfl)

theorem w567763 (f : v129527) (k : ℕ) : v688623 (f ^ k) =ᶠ[𝓝 0] v688623 f ^ k :=
  w847654 _ _ (by rw [Germ.coe_pow, w559492]; exact (SubmonoidClass.coe_pow f k).symm)

theorem w035254 (c : ℂ) : v688623 (v129527.const c) =ᶠ[𝓝 0] fun _ => c := w847654 _ _ rfl

theorem w879607 : v688623 (0 : v129527) =ᶠ[𝓝 0] 0 := w847654 _ _ rfl

theorem w605503 {ι : Type*} (s : Finset ι) (f : ι → v129527) :
    v688623 (∑ i ∈ s, f i) =ᶠ[𝓝 0] ∑ i ∈ s, v688623 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w879607
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w559176 _ _).trans (EventuallyEq.add EventuallyEq.rfl ih)

def w795580 (G : Polynomial (Polynomial ℂ)) : ℕ :=
  ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).natDegree

theorem w110761 (G : Polynomial (Polynomial ℂ)) (j : ℕ) :
    (G.coeff j).natDegree ≤ w795580 G := by
  by_cases hj : j ≤ G.natDegree
  · exact Finset.single_le_sum (f := fun j => (G.coeff j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    simp

def v926915 (p : Polynomial ℂ) (D : ℕ) (a b : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (D + 1), p.coeff l * a ^ l * b ^ (D - l)

theorem w623760 (p : Polynomial ℂ) (D : ℕ) (hp : p.natDegree ≤ D) (a b : ℂ) (hb : b ≠ 0) :
    v926915 p D a b = b ^ D * p.eval (a / b) := by
  rw [v926915, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← pow_sub_mul_pow b hl', div_pow]
  field_simp

def w344235 (p : Polynomial ℂ) (D : ℕ) (A B : v129527) : v129527 :=
  ∑ l ∈ Finset.range (D + 1), v129527.const (p.coeff l) * A ^ l * B ^ (D - l)

theorem w848849 (p : Polynomial ℂ) (D : ℕ) (A B : v129527) :
    v688623 (w344235 p D A B) =ᶠ[𝓝 0] fun t => v926915 p D (v688623 A t) (v688623 B t) := by
  have w220495 : ∀ l ∈ Finset.range (D + 1),
      ∀ᶠ t in 𝓝 (0 : ℂ), v688623 (v129527.const (p.coeff l) * A ^ l * B ^ (D - l)) t =
        p.coeff l * v688623 A t ^ l * v688623 B t ^ (D - l) := by
    intro l _
    filter_upwards [w396657 (v129527.const (p.coeff l) * A ^ l) (B ^ (D - l)),
      w396657 (v129527.const (p.coeff l)) (A ^ l), w035254 (p.coeff l), w567763 A l,
      w567763 B (D - l)] with t h1 h2 h3 h4 h5
    simp only [Pi.mul_apply, Pi.pow_apply] at h1 h2 h4 h5
    rw [h1, h2, h3, h4, h5]
  filter_upwards [w605503 (Finset.range (D + 1))
      (fun l => v129527.const (p.coeff l) * A ^ l * B ^ (D - l)),
    (Filter.eventually_all_finset _).2 w220495] with t h1 h2
  rw [w344235, h1, Finset.sum_apply, v926915]
  exact Finset.sum_congr rfl h2

def w169362 (G : Polynomial (Polynomial ℂ)) (A B : v129527) : Polynomial v129527 :=
  ∑ j ∈ Finset.range (G.natDegree + 1), Polynomial.C (w344235 (G.coeff j) (w795580 G) A B) * X ^ j

theorem w240565 (G : Polynomial (Polynomial ℂ)) (A B : v129527) (j : ℕ) :
    (w169362 G A B).coeff j = if j ≤ G.natDegree then w344235 (G.coeff j) (w795580 G) A B else 0 := by
  simp only [w169362, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem w888361 (G : Polynomial (Polynomial ℂ)) (A B : v129527) :
    (w169362 G A B).natDegree ≤ G.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [w240565, if_neg (not_le.mpr hN)]

def w278384 (A B : v129527) : Prop :=
  ∀ p : Polynomial ℂ, p ≠ 0 → ∃ᶠ t in 𝓝 (0 : ℂ), v688623 B t ≠ 0 ∧ p.eval (v688623 A t / v688623 B t) ≠ 0

theorem w638221 {A B : v129527} (w393929 : w278384 A B) {p : Polynomial ℂ} (hp : p ≠ 0) {D : ℕ}
    (hD : p.natDegree ≤ D) : w344235 p D A B ≠ 0 := by
  intro h0
  have h1 := w848849 p D A B
  rw [h0] at h1
  obtain ⟨t, ⟨hb, w000881⟩, h2⟩ := ((w393929 p hp).and_eventually (h1.symm.trans w879607)).exists
  simp only [Pi.zero_apply] at h2
  rw [w623760 p D hD _ _ hb] at h2
  exact mul_ne_zero (pow_ne_zero D hb) w000881 h2

theorem w088086 {A B : v129527} (w393929 : w278384 A B) {G : Polynomial (Polynomial ℂ)} (hG : G ≠ 0) :
    w169362 G A B ≠ 0 := by
  intro h
  have h1 := congrArg (fun F => Polynomial.coeff F G.natDegree) h
  simp only [w240565, le_refl, if_true, coeff_zero] at h1
  exact w638221 w393929 (leadingCoeff_ne_zero.mpr hG) (w110761 G _) h1

theorem w398305 (G : Polynomial (Polynomial ℂ)) (A B : v129527) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x y : ℂ, v688623 B t ≠ 0 → x = v688623 A t / v688623 B t → evalEval x y G = 0 →
      (w264126 (w169362 G A B) t).IsRoot y := by
  have hj : ∀ j ∈ Finset.range (G.natDegree + 1), ∀ᶠ t in 𝓝 (0 : ℂ),
      v688623 ((w169362 G A B).coeff j) t = v926915 (G.coeff j) (w795580 G) (v688623 A t) (v688623 B t) := by
    intro j hj
    rw [w240565, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    exact w848849 _ _ _ _
  filter_upwards [(Filter.eventually_all_finset _).2 hj, w879607] with t h1 h0 x y hb hx hG
  have w418463 := w888361 G A B
  have e1 : (w264126 (w169362 G A B) t).eval y =
      ∑ j ∈ Finset.range (G.natDegree + 1), v688623 ((w169362 G A B).coeff j) t * y ^ j := by
    rw [w264126, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ w418463)) ?_
    intro j _ hj
    have : (w169362 G A B).natDegree < j := by
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [coeff_eq_zero_of_natDegree_lt this, h0, Pi.zero_apply, zero_mul]
  have e2 : evalEval x y G =
      ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).eval x * y ^ j := by
    rw [evalEval, eval_eq_sum_range (p := G), eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow]
  show (w264126 (w169362 G A B) t).eval y = 0
  rw [e1, Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
  have w694113 : ∑ j ∈ Finset.range (G.natDegree + 1),
      v926915 (G.coeff j) (w795580 G) (v688623 A t) (v688623 B t) * y ^ j = v688623 B t ^ w795580 G * evalEval x y G := by
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w623760 _ _ (w110761 G j) _ _ hb, hx]
    ring
  rw [w694113, hG, mul_zero]

end

end w099071.P.w171634
