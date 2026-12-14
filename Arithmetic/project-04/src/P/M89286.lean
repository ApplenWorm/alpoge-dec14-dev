import P.M17190

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace w439130.w705092.v262492
open w772194 (w142498)

private lemma w584610 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma w306832 {Y : Type} {m : ℕ} (R : w166840 Y m) (g g' : Y → ℝ≥0∞) (K : ℝ≥0∞)
    (hK : K ≠ ⊤) (h : ∀ x ∈ R.Ω, g x ≤ K * g' x) : R.v296260 g ≤ K * R.v296260 g' := by
  unfold w166840.v296260
  rw [← lintegral_const_mul' K _ hK]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => h x x.2.1

private lemma w726668 (k : ℕ) (hk : 0 < k) (m : ℕ) (s A t u v : ℝ) (w573381 : v = t + m * u)
    (hs0 : 0 ≤ s) (hA : 0 < A) (hs : s ≤ A * Real.exp (k * t)) :
    ENNReal.ofReal (Real.exp (-v)) ≤
      ENNReal.ofReal (A ^ (k : ℝ)⁻¹) * (ENNReal.ofReal s ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal (Real.exp u ^ m)⁻¹) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hneg : -(k : ℝ)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hk')
  rcases hs0.eq_or_lt with hs' | hs'
  · rw [← hs', ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hneg, ENNReal.top_mul, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hA _)).ne'
    · exact (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos (Real.exp_pos u) m))).ne'
  · rw [ENNReal.ofReal_rpow_of_pos hs', ← ENNReal.ofReal_mul (Real.rpow_nonneg hs'.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have w463900 : Real.log s ≤ Real.log A + k * t := by
      have := Real.log_le_log hs' hs
      rwa [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have w157548 := mul_le_mul_of_nonneg_right w463900 (inv_nonneg.2 hk'.le)
    rw [add_mul, mul_comm (k : ℝ) t, mul_assoc, mul_inv_cancel₀ hk'.ne', mul_one] at w157548
    rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hs', ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add, w573381]
    exact Real.exp_le_exp.2 (by linarith)

private lemma w649570 {Y : Type} [TopologicalSpace Y] {m : ℕ} (R : w166840 Y m) (w : Y → ℝ)
    (hS : (Submodule.span ℂ (R.v832321 w) : Set (Y → ℂ)) = R.v832321 w)
    [Module.Finite ℂ (Submodule.span ℂ (R.v832321 w))] :
    ∃ W : Fin (dim (R.v832321 w)) → Y → ℂ, (∀ i, W i ∈ R.v832321 w) ∧ LinearIndependent ℂ W := by
  let b := Module.finBasis ℂ (Submodule.span ℂ (R.v832321 w))
  refine ⟨fun i => (b i : Y → ℂ), fun i => ?_, ?_⟩
  · have h := (b i).2
    rw [← SetLike.mem_coe, hS] at h
    exact h
  · exact b.linearIndependent.map' (Submodule.span ℂ (R.v832321 w)).subtype (Submodule.ker_subtype _)

private lemma w846871 {Y : Type} [TopologicalSpace Y] {m r : ℕ} (R : w166840 Y m) (w : Y → ℝ) (W : Fin r → Y → ℂ)
    (hW : ∀ i, W i ∈ R.v832321 w) : ∃ A : ℝ, 0 < A ∧ ∀ x ∈ R.Ω, v728589 W x ≤ A * Real.exp (w x) := by
  choose C hC using fun i => (hW i).2.2
  refine ⟨∑ i, |C i| + 1, by positivity, fun x hx => ?_⟩
  calc v728589 W x = ∑ i, ‖W i x‖ ^ 2 := rfl
    _ ≤ ∑ i, |C i| * Real.exp (w x) := Finset.sum_le_sum fun i _ =>
        (hC i x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    _ ≤ (∑ i, |C i| + 1) * Real.exp (w x) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma w909984 {n r k : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (U : w166840 X (n + 1)) (π : X' → X) (W : Fin r → X → ℂ) (φ ψ : X → ℝ) (A : ℝ) (hk : 0 < k) (hA : 0 < A)
    (hφ : ∀ x, φ x = ψ x + (2 * n + 4) * U.α x)
    (hW : ∀ x ∈ U.Ω, v728589 W x ≤ A * Real.exp (k * (ψ x + U.α x))) (F : X' → ℂ)
    (hF : F ∈ (U.pull π).v124024 ((U.pull π).v434556 (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * (n + 1) + 1))) :
    F ∈ (U.pull π).v179057 (φ ∘ π) := by
  obtain ⟨w023467, hF0, w115941⟩ := hF
  refine ⟨w023467, hF0, lt_of_le_of_lt (w306832 _ _ _ (ENNReal.ofReal (A ^ (k : ℝ)⁻¹))
    ENNReal.ofReal_ne_top ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top w115941)⟩
  intro x hx
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le)
  show ENNReal.ofReal (Real.exp (-φ (π x))) ≤ _
  have w845758 : 1 + w142498 (U.p (π x)) = Real.exp (U.α (π x)) :=
    (Real.exp_log (add_pos_of_pos_of_nonneg one_pos (w584610 _))).symm
  have h := w726668 k hk (2 * (n + 1) + 1) (v728589 W (π x)) A (ψ (π x) + U.α (π x)) (U.α (π x))
    (φ (π x)) (by rw [hφ]; push_cast; ring) (w584610 _) hA (hW _ hx)
  rw [← w845758] at h
  exact h

theorem w925738 : w437526 := by
  intro l w668541 diamond n d X X' _ _ U π φ hU hπ hφ
  have w997227 : U.w021741 U.α := Submodule.subset_span (l.w998366 (n + 1) X U hU).2.2.2.2.2.2.1
  obtain ⟨ψ, w333448, hψφ⟩ : ∃ ψ : X → ℝ, ψ = φ - (2 * n + 4 : ℝ) • U.α ∧
      ∀ x, φ x = ψ x + (2 * n + 4) * U.α x :=
    ⟨_, rfl, fun x => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  rw [← w333448]
  have hψ : U.w021741 ψ := w333448 ▸ Submodule.sub_mem _ hφ (Submodule.smul_mem _ _ w997227)
  obtain ⟨w275348, -, -, -, -, w414116, -⟩ := l.cover (n + 1) X X' U π d hU hπ
  have : Module.Finite ℂ (Submodule.span ℂ ((U.pull π).v179057 (φ ∘ π))) :=
    ((l.w329465 (n + 1) X' (U.pull π) w275348).2 _ (w414116 φ hφ)).1
  have key : ∀ c, c < U.w907786 ψ → (d : ℝ) * c ≤ (n + 1).factorial * dim ((U.pull π).v179057 (φ ∘ π)) := by
    intro c hc
    obtain ⟨k, w860707, w578897⟩ :=
      (((w668541 n X U ψ c hU hψ).2 hc 1 one_pos).and_eventually (eventually_ge_atTop 1)).exists
    have hk : 0 < k := w578897
    have w256465 : U.w021741 ((k : ℝ) • (ψ + (1 : ℝ) • U.α)) :=
      Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ w997227))
    have : Module.Finite ℂ (Submodule.span ℂ (U.v832321 ((k : ℝ) • (ψ + (1 : ℝ) • U.α)))) :=
      ((l.w329465 (n + 1) X U hU).2 _ w256465).2.1
    obtain ⟨W, w012153, w806756⟩ := w649570 U ((k : ℝ) • (ψ + (1 : ℝ) • U.α))
      ((l.mass (n + 1) X U hU).2.2.1 _)
    have w789933 : LinearIndependent ℂ fun i => U.Ω.indicator (W i) := by
      have h : (fun i => U.Ω.indicator (W i)) = W := by
        funext i x
        by_cases hx : x ∈ U.Ω
        · exact Set.indicator_of_mem hx _
        · rw [Set.indicator_of_notMem hx, (w012153 i).2.1 x hx]
      rw [h]
      exact w806756
    obtain ⟨s, F, hds, w080521, w637631⟩ :=
      diamond (n + 1) k _ d X X' U π W hU hπ hk (fun i => (w012153 i).1) w789933
    obtain ⟨A, hA, w571209⟩ := w846871 U ((k : ℝ) • (ψ + (1 : ℝ) • U.α)) W w012153
    have w804557 : ∀ x ∈ U.Ω, v728589 W x ≤ A * Real.exp (k * (ψ x + U.α x)) := fun x hx => by
      have h := w571209 x hx
      simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul] using h
    have w252643 : ∀ j, F j ∈ (U.pull π).v179057 (φ ∘ π) := fun j =>
      w909984 U π W φ ψ A hk hA hψφ w804557 (F j) (w637631 j)
    have w599326 : s ≤ dim ((U.pull π).v179057 (φ ∘ π)) := by
      have h1 := finrank_span_eq_card w080521
      rw [Fintype.card_fin] at h1
      rw [← h1]
      exact Submodule.finrank_mono (Submodule.span_mono (range_subset_iff.2 w252643))
    have w306636 : (0 : ℝ) < (k : ℝ) ^ (n + 1) := by positivity
    have h1 : (d : ℝ) * dim (U.v832321 ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) ≤ (k : ℝ) ^ (n + 1) * s := by
      exact_mod_cast hds
    have h2 : (s : ℝ) ≤ dim ((U.pull π).v179057 (φ ∘ π)) := by exact_mod_cast w599326
    have h3 : c * (k : ℝ) ^ (n + 1) ≤
        (n + 1).factorial * (dim (U.v832321 ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) : ℝ) := by exact_mod_cast w860707
    have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have w029106 : (0 : ℝ) ≤ (n + 1).factorial := Nat.cast_nonneg _
    refine le_of_mul_le_mul_right ?_ w306636
    calc (d : ℝ) * c * (k : ℝ) ^ (n + 1) = d * (c * (k : ℝ) ^ (n + 1)) := by ring
      _ ≤ d * ((n + 1).factorial * (dim (U.v832321 ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 w579870
      _ = (n + 1).factorial * (d * dim (U.v832321 ((k : ℝ) • (ψ + (1 : ℝ) • U.α)))) := by ring
      _ ≤ (n + 1).factorial * ((k : ℝ) ^ (n + 1) * s) := mul_le_mul_of_nonneg_left h1 w029106
      _ ≤ (n + 1).factorial * ((k : ℝ) ^ (n + 1) * dim ((U.pull π).v179057 (φ ∘ π))) := by gcongr
      _ = (n + 1).factorial * dim ((U.pull π).v179057 (φ ∘ π)) * (k : ℝ) ^ (n + 1) := by ring
  by_contra hlt
  push Not at hlt
  have hd : (0 : ℝ) < d := by
    rcases (Nat.cast_nonneg (α := ℝ) d).eq_or_lt with h | h
    · rw [← h, zero_mul] at hlt
      exact absurd hlt (not_lt.2 (by positivity))
    · exact h
  have hq : ((n + 1).factorial * (dim ((U.pull π).v179057 (φ ∘ π)) : ℝ)) / d < U.w907786 ψ :=
    (div_lt_iff₀ hd).2 (by linarith)
  obtain ⟨c, hc1, w009678⟩ := exists_between hq
  have h1 := (div_lt_iff₀ hd).1 hc1
  have h2 := key c w009678
  linarith

end w439130.w705092.v262492
