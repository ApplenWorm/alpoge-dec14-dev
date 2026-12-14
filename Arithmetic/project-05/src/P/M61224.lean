module
public import P.M77372
public import P.M95985
public import P.M00253

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height MvPolynomial w351061 w439130.V IsDedekindDomain Module

namespace w393598

theorem w479527 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (R : ℕ) :
    w (R : F) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one (K := F) (v := w.maximalIdeal) (n := R)

open Classical in
theorem w219979 {F : Type} [Field F] [NumberField F] (R : ℕ) (hR : 0 < R) :
    ∃ K₁ : ℝ, ∀ {B κ η : Type} [Finite B] [Finite κ] [Finite η] (y : η → F) (i₀ : η), y i₀ ≠ 0 →
      ∀ (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
        (∀ v, j (a v) ≠ 0) → (∀ w, j (b w) ≠ 0) → (∀ w t, u (b w) t ≠ 0) →
        (∀ (v : InfinitePlace F) i, v (y i) ≤ R * v (j (a v))) →
        (∀ (w : FinitePlace F) i, w (R * y i) ≤ w (j (b w))) →
        (∀ w : FinitePlace F, w (R : F) = 1 → ∀ t, w (u (b w) t) = 1) →
        logHeight y ≤ w449595 j u a b + K₁ := by
  have w845738 : (R : F) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (R : F)).Finite :=
    FinitePlace.hasFiniteMulSupport w845738
  refine ⟨∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log R + ∑ᶠ w : FinitePlace F, Real.log (w (R : F))⁻¹ +
    ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal), ?_⟩
  intro B κ η _ _ _ y i₀ hy j u a b w110581 w246939 hu0 hinf w539228 hunit
  have w447218 : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 w845738
  have hle := w782690.w714941 y i₀ hy j u a b w110581 w246939 hu0 (fun _ => (R : ℝ))
    (fun _ => by exact_mod_cast hR) (fun v i => hinf v i) (fun w => (w (R : F))⁻¹)
    (fun w => (one_le_inv₀ (w447218 w)).2 (w479527 w R))
    (hfin.subset fun w hw h => hw (by simp [h])) (fun w i => by
      have h := w539228 w i
      rw [map_mul] at h
      rw [inv_mul_eq_div, le_div_iff₀ (w447218 w), mul_comm]
      exact h)
  beta_reduce at hle
  have hc : (∑ᶠ w : FinitePlace F,
      if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (fun w hw => by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_mulSupport]
      intro h
      exact hw (by simp [hunit w h]))]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  linarith

def v249888 (P : Pair) (U : Finset P.K) : Type :=
  {t : Fin P.n → U // (∀ i, (t i : P.K) ≠ 0) ∧ P.w965591 (fun i => (t i : P.K)) ≠ 0}

noncomputable instance (P : Pair) (U : Finset P.K) : Fintype (v249888 P U) := by
  classical
  unfold v249888
  infer_instance

theorem w676426 (P : Pair) {u : Fin P.n → P.K} (h : P.w965591 u ≠ 0) (i : Fin P.n) :
    u i ≠ 0 := by
  intro hi
  apply h
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  simp [hi]

end w393598

open w393598 in
theorem w642494 : w393598 := by
  intro w653367 P f hn hind U R hR F _ _
  classical
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with w782590
  set j₀ : Fin P.n := ⟨0, hn⟩
  have w029106 : f 0 ≠ 0 := fun h => by
    have := hind.transcendental j₀
    rw [show ρ j₀ = 0 by simp [w782590, h]] at this
    exact this isAlgebraic_zero
  obtain ⟨G₀, E, C₃, hE, w721131⟩ := w216135 P hind F
  obtain ⟨K₁, hK₁⟩ := w219979 (F := F) R hR
  set w918499 : v249888 P U → Fin P.n → P.K := fun β i => (β.1 i : P.K)
  set ε : ℝ := 1 / (2 * (E + 1)) with w262948
  have hε : 0 < ε := by positivity
  have w458937 : ε * E ≤ 1 / 2 := by
    rw [w262948, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₁, hG₁⟩ := w653367 (finrank ℚ F) P (v249888 P U) w918499 (fun β => β.2.1) (fun β => β.2.2) ε hε
  obtain ⟨C₁, hC₁⟩ := hG₁ (finrank ℚ F) (Set.mem_singleton _)
  set H₀ : ℝ := 2 * (K₁ + C₁ * (1 + Real.log |(discr F : ℝ)|) + ε * C₃) with w191372
  have hS := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  set w876792 : MvPolynomial (Fin P.n) ℚ := ∏ a ∈ hS.toFinset, Polynomial.aeval (X j₀) (minpoly ℚ a)
  have hqv : ∀ (L : Type) [Field L] [Algebra ℚ L] (x : Fin P.n → L),
      aeval x w876792 = ∏ a ∈ hS.toFinset, Polynomial.aeval (x j₀) (minpoly ℚ a) := fun L _ _ x => by
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  have hq : aeval ρ w876792 ≠ 0 := by
    rw [hqv]
    exact Finset.prod_ne_zero_iff.2 fun a _ h => hind.transcendental j₀
      ⟨minpoly ℚ a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) a), h⟩
  refine ⟨G₀ ∪ G₁ ∪ Finset.univ.image f ∪ Finset.univ.image ρ ∪ U ∪ U.image (·⁻¹) ∪
    {(f 0)⁻¹, (aeval ρ w876792)⁻¹}, fun z w382856 w500641 hinf w264725 => ?_⟩
  have hfA : ∀ i, f i ∈ z.A := fun i => w382856 _ (by simp)
  have w574023 : ∀ i, ρ i ∈ z.A := fun i => w382856 _ (by simp)
  have w319232 : (f 0)⁻¹ ∈ z.A := w382856 _ (by simp)
  have w767853 : ∀ c ∈ U, c ∈ z.A := fun c hc => w382856 _ (by simp [hc])
  have w506899 : ∀ c ∈ U, c⁻¹ ∈ z.A := fun c hc => w382856 _ (by simp [hc])
  have w350533 : z.val (f 0) ≠ 0 := (v122144 z (hfA 0) w319232 w029106).1
  have hcons : (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      (z.val (f 0))⁻¹ • fun i => z.val (f i) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [w350533]
    | succ k =>
      simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      show z.val (f k.succ / f 0) = (z.val (f 0))⁻¹ * z.val (f k.succ)
      rw [div_eq_mul_inv, z.v939105 (hfA _) w319232, (v122144 z (hfA 0) w319232 w029106).2, mul_comm]
  have w754605 : logHeight (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      logHeight fun i => z.val (f i) := by
    rw [hcons, logHeight_smul_eq_logHeight _ (inv_ne_zero w350533)]
  choose ta w630299 using hinf
  choose tb w802162 using w264725
  have hframe : ∀ u : Fin P.n → P.K, z.val (P.w965591 u) ≠ 0 →
      (∀ i, u i ≠ 0) ∧ P.w965591 u ≠ 0 := fun u hu => by
    have w513829 : P.w965591 u ≠ 0 := fun h => hu (by rw [h, z.v767216])
    exact ⟨w676426 P w513829, w513829⟩
  have hva : ∀ v, z.val (P.w965591 (ta v)) ≠ 0 := fun v h => by
    have h' := (w630299 v).2 0
    rw [h, map_zero, mul_zero] at h'
    exact (not_le.2 ((InfinitePlace.pos_iff (w := v)).2 w350533)) h'
  have hwb : ∀ w, z.val (P.w965591 (tb w)) ≠ 0 := fun w h => by
    have h' := (w802162 w).2.1 0
    rw [h, map_zero] at h'
    exact (not_le.2 ((FinitePlace.pos_iff (w := w)).2
      (mul_ne_zero (Nat.cast_ne_zero.2 hR.ne') w350533))) h'
  let a : InfinitePlace F → v249888 P U := fun v => ⟨fun i => ⟨ta v i, (w630299 v).1 i⟩, hframe _ (hva v)⟩
  let b : FinitePlace F → v249888 P U := fun w => ⟨fun i => ⟨tb w i, (w802162 w).1 i⟩, hframe _ (hwb w)⟩
  have hu0 : ∀ w t, z.val (w918499 (b w) t) ≠ 0 := fun w t =>
    (v122144 z (w767853 _ ((w802162 w).1 t)) (w506899 _ ((w802162 w).1 t)) ((hframe _ (hwb w)).1 t)).1
  have w800715 := hK₁ (fun i => z.val (f i)) 0 w350533 (fun β => z.val (P.w965591 (w918499 β)))
    (fun β t => z.val (w918499 β t)) a b hva hwb hu0 (fun v i => (w630299 v).2 i) (fun w i => (w802162 w).2.1 i)
    (fun w h t => (w802162 w).2.2 h t)
  have w974735 := hC₁ F rfl z (fun g hg => w382856 g (by simp [hg])) w500641 a b
  beta_reduce at w974735
  have hx := w721131 z (fun g hg => w382856 g (by simp [hg])) w500641 w574023
  rw [w754605] at hx
  have w767044 := logHeight_nonneg fun i => z.val (f i)
  have w470214 := mul_le_mul_of_nonneg_left hx hε.le
  have w582127 : ε * E * logHeight (fun i => z.val (f i)) ≤ 1 / 2 * logHeight (fun i => z.val (f i)) :=
    mul_le_mul_of_nonneg_right w458937 w767044
  have hH : logHeight (fun i => z.val (f i)) ≤ H₀ := by
    rw [w191372]
    nlinarith
  have hmem : z.val (ρ j₀) ∈ hS.toFinset := by
    rw [Set.Finite.mem_toFinset]
    have h := w159965.w244254 (fun i => z.val (ρ i)) j₀
    rw [w754605] at h
    exact h.trans hH
  have w004919 := w171694 z w500641 ρ w574023 w876792
  refine (v122144 z w004919.1 (w382856 _ (by simp)) hq).1 ?_
  rw [w004919.2, hqv]
  exact Finset.prod_eq_zero hmem (minpoly.aeval ℚ _)

end w387988.w430892
