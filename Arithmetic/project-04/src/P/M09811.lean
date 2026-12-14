import Mathlib
import P.M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w123888

open w733392.w556726 w733392.w556726.Z

noncomputable section

theorem w832023 {l : ℂ} (Λ : v885827 l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.v034202 z (Fin.castAdd 4 i) = Λ.v617636 i (z i) := by
  rw [v885827.v034202, Fin.addCases_left]

theorem w125841 {l : ℂ} (Λ : v885827 l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.v034202 z (Fin.natAdd 4 i) = Λ.v325544 i (z i) := by
  rw [v885827.v034202, Fin.addCases_right]

theorem w239129 (L : PeriodPair) (c w : ℂ) (hw : w ∉ L.lattice) :
    (w069397 L c).eval (PeriodPair.weierstrassP L w - c / 3) =
      (PeriodPair.derivWeierstrassP L w / 2) ^ 2 := by
  simp only [w069397, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  rw [div_pow, PeriodPair.derivWeierstrassP_sq L w hw]
  ring

theorem w979807 (L : PeriodPair) (c : ℂ) : (w069397 L c).Monic := by
  unfold w069397
  monicity!

theorem w930836 (L : PeriodPair) (c : ℂ) : (w069397 L c).natDegree ≤ 3 := by
  unfold w069397
  compute_degree

theorem w717539 (P : Polynomial ℂ) (hm : P.Monic) (hd : P.natDegree ≤ 3) (r1 r2 w080042 : ℂ)
    (h1 : P.eval r1 = 0) (h2 : P.eval r2 = 0) (h3 : P.eval w080042 = 0) (h12 : r1 ≠ r2)
    (h13 : r1 ≠ w080042) (h23 : r2 ≠ w080042) : P.Separable := by
  have w713276 : P ≠ 0 := hm.ne_zero
  have hnd : (r1 ::ₘ r2 ::ₘ {w080042} : Multiset ℂ).Nodup := by simp [h12, h13, h23]
  have hle : (r1 ::ₘ r2 ::ₘ {w080042} : Multiset ℂ) ≤ P.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rw [Polynomial.mem_roots w713276]
    rcases hx with rfl | rfl | rfl <;> assumption
  have heq : (r1 ::ₘ r2 ::ₘ {w080042} : Multiset ℂ) = P.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using (P.card_roots').trans hd)
  rw [← Polynomial.nodup_roots_iff_of_splits w713276 (IsAlgClosed.splits P), ← heq]
  exact hnd

def w755921 (L : PeriodPair) (a b : ℚ) : ℂ := (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂

theorem w325004 (L : PeriodPair) (a b : ℚ) :
    w755921 L a b ∈ L.lattice ↔ a.den = 1 ∧ b.den = 1 :=
  PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice

theorem v804805 (L : PeriodPair) (a b a' b' : ℚ) :
    w755921 L a b - w755921 L a' b' = w755921 L (a - a') (b - b') := by
  simp only [w755921]
  push_cast
  ring

theorem w258142 (L : PeriodPair) (a b : ℚ) (ha : (2 * a).den = 1) (hb : (2 * b).den = 1) :
    PeriodPair.derivWeierstrassP L (w755921 L a b) = 0 := by
  have h2 : w755921 L (2 * a) (2 * b) ∈ L.lattice := (w325004 L _ _).2 ⟨ha, hb⟩
  have hneg := PeriodPair.derivWeierstrassP_neg L (w755921 L a b)
  have hsub := PeriodPair.derivWeierstrassP_sub_coe L (w755921 L a b) ⟨_, h2⟩
  have e : w755921 L a b - w755921 L (2 * a) (2 * b) = -w755921 L a b := by
    simp only [w755921]
    push_cast
    ring
  simp only at hsub
  rw [e, hneg] at hsub
  have : (2 : ℂ) * PeriodPair.derivWeierstrassP L (w755921 L a b) = 0 := by
    linear_combination -hsub
  simpa using this

theorem w558394 (hinj : w364085) (L : PeriodPair) (c : ℂ) : (w069397 L c).Separable := by
  have hr : ∀ a b : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (w069397 L c).eval (PeriodPair.weierstrassP L (w755921 L a b) - c / 3) = 0 := by
    intro a b ha hb hn
    rw [w239129 L c _ (fun h => hn ((w325004 L a b).1 h)), w258142 L a b ha hb]
    simp
  have hd : ∀ a b a' b' : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (2 * a').den = 1 → (2 * b').den = 1 → ¬ (a'.den = 1 ∧ b'.den = 1) →
      ¬ ((a - a').den = 1 ∧ (b - b').den = 1) →
      PeriodPair.weierstrassP L (w755921 L a b) - c / 3 ≠
        PeriodPair.weierstrassP L (w755921 L a' b') - c / 3 := by
    intro a b a' b' ha hb hn ha' hb' hn' hd heq
    have h := hinj L (w755921 L a b) (w755921 L a' b') (fun h => hn ((w325004 L a b).1 h))
      (fun h => hn' ((w325004 L a' b').1 h)) (by linear_combination heq)
      (by rw [w258142 L a b ha hb, w258142 L a' b' ha' hb'])
    rw [v804805, w325004] at h
    exact hd h
  exact w717539 _ (w979807 L c) (w930836 L c) _ _ _
    (hr (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num))
    (hr 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hr (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

theorem w813909 {l : ℂ} (Λ : v885827 l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.w269440 v (w139685 i) = v i • (2 * w491099 i) := by
  simp only [v885827.w269440, v885827.w175369, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, w139685,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

theorem w853439 {l : ℂ} (Λ : v885827 l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.w269440 v (w491099 i) = v i • Polynomial.aeval (w139685 i) (Polynomial.derivative (Λ.w249014 i)) := by
  simp only [v885827.w269440, v885827.w175369, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, w491099,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

end

end w733392.w556726.w123888

namespace w733392.w556726

open w733392.w556726.w123888 w733392.w556726.Z

theorem w802271 : w733392.w556726.Z.w736391 := by
  intro l Λ z hz b hb
  have hle : w177493 Λ ≤ RingHom.ker (MvPolynomial.aeval (Λ.v034202 z)).toRingHom := by
    rw [w177493, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hzi : z i ∉ (Λ.w683382 i).lattice := hz i
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp only [w139685, w491099, MvPolynomial.aeval_X, w832023, w125841, Polynomial.coe_aeval_eq_eval,
      v885827.w249014, v885827.v617636, v885827.v325544]
    rw [w239129 _ _ _ hzi]
    ring
  exact hle hb

theorem w668147 : w733392.w556726.Z.w516325 := by
  intro hinj l Λ i
  exact w558394 hinj _ _

theorem w092262 : w733392.w556726.Z.w105331 := by
  intro hinj l Λ p hp w312436 i c hxc v w573381
  by_contra w731994
  have := hp
  let π := Ideal.Quotient.mkₐ ℂ p
  have hπ : ∀ b, b ∈ p ↔ π b = 0 := fun b => (Ideal.Quotient.eq_zero_iff_mem).symm
  have w998236 : Function.Injective (algebraMap ℂ (w704041 ⧸ p)) := (algebraMap ℂ (w704041 ⧸ p)).injective
  have hx : π (w139685 i) = algebraMap ℂ _ c := by
    have := (hπ _).1 hxc
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    simp [π]
  have hdx : Λ.w269440 v (w139685 i) ∈ p := by
    have := w573381 _ hxc
    simpa using this
  have hy : w491099 i ∈ p := by
    rw [w813909] at hdx
    rw [hπ] at hdx ⊢
    rw [map_smul, map_mul, Algebra.smul_def, map_ofNat] at hdx
    have h2 : (2 : w704041 ⧸ p) = algebraMap ℂ _ 2 := (map_ofNat _ 2).symm
    rw [h2, ← mul_assoc, ← map_mul] at hdx
    rcases mul_eq_zero.1 hdx with h | h
    · exact absurd (w998236 (h.trans (map_zero _).symm)) (mul_ne_zero w731994 two_ne_zero)
    · exact h
  have w000881 : ∀ P : Polynomial ℂ, π (Polynomial.aeval (w139685 i) P) = algebraMap ℂ _ (P.eval c) := by
    intro P
    rw [← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
  have hf : (Λ.w249014 i).eval c = 0 := by
    have hc : w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i) ∈ p := w312436 (Ideal.subset_span ⟨i, rfl⟩)
    rw [hπ, map_sub, map_pow, (hπ _).1 hy, w000881] at hc
    apply w998236
    simpa using hc
  have hf' : (Polynomial.derivative (Λ.w249014 i)).eval c = 0 := by
    have hd := w573381 _ hy
    rw [w853439, hπ, map_smul, w000881, Algebra.smul_def, ← map_mul] at hd
    have := w998236 (hd.trans (map_zero _).symm)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h w731994
    · exact h
  have hs := (w668147 hinj l Λ i).aeval_derivative_ne_zero (x := c)
    (by rw [Polynomial.coe_aeval_eq_eval]; exact hf)
  rw [Polynomial.coe_aeval_eq_eval] at hs
  exact hs hf'

end w733392.w556726
