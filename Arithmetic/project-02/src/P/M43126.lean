module

public import P.M29647
public import P.M66885

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace w357961.w080701.w631581
open w903466 v767560 v287062 w778370
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}

section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → v287062 a) (e : ι → H)
inductive v208099 : v287062 a → H → Prop
  | gen (i) : v208099 (E i) (e i)
  | sum {A B C f g} : w499469 A B C → v208099 A f → v208099 B g → v208099 C (f + g)
  | diff {A B C f g} : w499469 A B C → v208099 A f → v208099 C g → v208099 B (g - f)
  | smul {A f} (c : ℝ≥0) : v208099 A f → v208099 (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → v287062 a} {f : ℕ → H} {B g} : (∀ k, v208099 (A k) (f k)) → w977758 A B →
      (∀ W, (∀ k, v874542 (A k) W) → v874542 B W) → Tendsto f atTop (𝓝 g) → v208099 B g
variable {E e} {A B W : v287062 a} {f g w : H}
theorem v208099.v670676 (h : v208099 E e A f) (hW : ∀ i, v874542 (E i) W) : v874542 A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.v670676 h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.w748853 h₁ h₂
  | smul c _ h₁ => exact w915175 h₁ c
  | lim _ _ hc _ h₁ => exact hc W h₁
theorem v208099.w045255 (h : v208099 E e A f) (hW : ∀ i, v874542 (E i) W) (hw : ∀ i, w087324 (E i) W = ⟪e i, w⟫_ℝ) :
    w087324 A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs r₁ r₂ h₁ h₂ => rw [hs.w087324 (r₁.v670676 hW) (r₂.v670676 hW), h₁, h₂, inner_add_left]
  | diff hs r₁ r₂ h₁ h₂ =>
    have := hs.w087324 (r₁.v670676 hW) (hs.w748853 (r₁.v670676 hW) (r₂.v670676 hW))
    rw [inner_sub_left]
    linarith
  | smul c _ h₁ => rw [w286814, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.w087324 W) (by simpa only [h₁] using hf.inner tendsto_const_nhds)
variable (hc : ∀ i j, v874542 (E i) (E j)) (he : ∀ i j, w087324 (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem v208099.v908891 (h : v208099 E e A f) (h' : v208099 E e B g) : v874542 A B ∧ w087324 A B = ⟪f, g⟫_ℝ := by
  have h₁ : ∀ i, v874542 (E i) B := fun i => (h'.v670676 fun j => hc j i).symm
  refine ⟨h.v670676 h₁, h.w045255 h₁ fun i => ?_⟩
  rw [w902473, h'.w045255 (fun j => hc j i) fun j => he j i, real_inner_comm]
theorem v208099.v930172 (h : v208099 E e A f) (h' : v208099 E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w915120, (h.v908891 hc he h).2, (h'.v908891 hc he h').2,
    (h.v908891 hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
theorem w843511 : IsClosed {f | ∃ A, v208099 E e A f} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  choose A hA using hf
  have w680367 : CauchySeq fun k => (A k).f 0 := by
    have := hg.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [(hA _).v930172 hc he (hA _)] using this
  obtain ⟨B, h₁, h₂, h₃⟩ := w645728 A (fun m k => ((hA m).v908891 hc he (hA k)).1) w680367
  exact ⟨B, .lim hA ⟨h₁, h₂⟩ h₃ hg⟩
end Rep

variable {n : Measure ℝ}
structure Integral (a : w696799 (w921064 p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → v287062 a
  compat : ∀ {φ ψ}, w668408 n φ → w668408 n ψ → v874542 (I φ) (I ψ)
  w530770 : ∀ {φ ψ}, w668408 n φ → w668408 n ψ → w087324 (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n

theorem v150161 {φ ψ : ℝ → ℝ} (hφ : MemLp φ 2 n) (hψ : MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  simp [h₁, h₂, mul_comm]

theorem w474459 [IsFiniteMeasure n] (E : ℝ → v287062 a) (hc : ∀ s t, v874542 (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → w087324 (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, v874542 (E t) W) → ∀ φ, w668408 n φ → v874542 (J.I φ) W := by
  let e : ℝ → Lp ℝ 2 n := fun t => v777704 n (measurableSet_Iic (a := t))
  have w681963 : ∀ s t, s ≤ t → ⟪e s, e t⟫_ℝ = n.real (Iic s) := fun s t hst => by
    simp only [e, v777704]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_eq_left.2 (Iic_subset_Iic.2 hst)]
  have he : ∀ s t, w087324 (E s) (E t) = ⟪e s, e t⟫_ℝ := fun s t => by
    rcases le_total s t with h | h
    · rw [hip s t h, w681963 s t h]
    · rw [w902473, hip t s h, real_inner_comm, w681963 t s h]
  have hex : ∀ f : Lp ℝ 2 n, 0 ≤ᵐ[n] f → ∃ A, v208099 E e A f := fun f hf => by
    refine w790038 (w843511 hc he) ?_ ?_ ?_ hf
    · rintro f ⟨A, hA⟩ g ⟨B, hB⟩
      exact ⟨_, .sum (w467018 (hA.v908891 hc he hB).1) hA hB⟩
    · rintro c f ⟨A, hA⟩
      exact ⟨_, hA.smul c⟩
    · intro s t hst
      obtain ⟨V, hV⟩ := hle s t hst
      refine ⟨V, ?_⟩
      convert v208099.diff hV (.gen s) (.gen t) using 1
      rw [eq_sub_iff_add_eq, add_comm]
      simp only [e, v777704]
      rw [← indicatorConstLp_disjoint_union _ _ _ _ (Iic_disjoint_Ioc le_rfl)]
      congr 1
      exact Iic_union_Ioc_eq_Iic hst
  have hex' : ∀ φ, ∃ A, ∀ h : w668408 n φ, v208099 E e A (h.1.toLp φ) := fun φ => by
    by_cases h : w668408 n φ
    · obtain ⟨A, hA⟩ := hex (h.1.toLp φ) (by filter_upwards [h.1.coeFn_toLp, h.2] with x h₁ h₂ using h₁ ▸ h₂)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨E 0, fun h' => absurd h' h⟩
  choose I hI using hex'
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).v908891 hc he (hI _ hψ)).1,
    fun hφ hψ => ((hI _ hφ).v908891 hc he (hI _ hψ)).2.trans (v150161 _ _)⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).v670676 hW⟩
  have hφ : w668408 n ((Iic t).indicator 1) := (w668408.const zero_le_one).v371112 measurableSet_Iic
  have r₁ : v208099 E e (I _) (e t) := hI _ hφ
  have r₂ : v208099 E e (E t) (e t) := .gen t
  refine w972591 (r₁.v908891 hc he r₂).1 ?_
  rw [(r₁.v908891 hc he r₁).2, (r₂.v908891 hc he r₂).2, (r₁.v908891 hc he r₂).2]
  linarith

namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem w918263 (hφ : w668408 n φ) (hψ : w668408 n ψ) (hχ : w668408 n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    w499469 (J.I φ) (J.I ψ) (J.I χ) := by
  have key : ∀ {ω}, w668408 n ω → w087324 (J.I χ) (J.I ω) = w087324 (J.I φ) (J.I ω) + w087324 (J.I ψ) (J.I ω) := fun hω => by
    rw [J.w530770 hχ hω, J.w530770 hφ hω, J.w530770 hψ hω, ← integral_add (hφ.v154376 hω) (hψ.v154376 hω)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, add_mul]
  exact w616445 (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ) (key hφ) (key hψ) (key hχ)
theorem w315389 (c : ℝ≥0) (hφ : w668408 n φ) (hψ : w668408 n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have key : ∀ {ω}, w668408 n ω → w087324 (J.I ψ) (J.I ω) = c * w087324 (J.I φ) (J.I ω) := fun hω => by
    rw [J.w530770 hψ hω, J.w530770 hφ hω, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, mul_assoc]
  refine w972591 (w017564 (J.compat hψ hφ) c) ?_
  rw [w286814, w659325, w659325, key hψ, w902473 (J.I φ) (J.I ψ), key hφ]
  linarith
theorem v048702 (hφ : w668408 n φ) (hψ : w668408 n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [v287062.v660773] using J.w315389 1 hφ hψ (h.mono fun x hx => by simpa using hx)
end Integral

end w357961.w080701.w631581
