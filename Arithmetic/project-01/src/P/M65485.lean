import Mathlib
set_option autoImplicit false

noncomputable section
open Filter Topology UniformSpace
open scoped InnerProductSpace
namespace w675311.w776185.w643057
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

omit [InnerProductSpace ℂ S] in
theorem w247127 (φ : ℕ → Completion S → ℂ) (C : ℝ) (h : ∀ k x y, ‖φ k x - φ k y‖ ≤ C * ‖x - y‖) (h0 : ∀ s : S, Tendsto (fun k => φ k s) atTop (𝓝 0))
    (u : Completion S) : Tendsto (fun k => φ k u) atTop (𝓝 0) := by
  have e : Equicontinuous φ := (LipschitzWith.uniformEquicontinuous φ (Real.toNNReal C) fun k =>
    LipschitzWith.of_dist_le' fun x y => by rw [dist_eq_norm, dist_eq_norm]; exact h k x y).equicontinuous
  induction u using Completion.induction_on with
  | hp => exact e.isClosed_setOfPred_tendsto (f := fun _ => 0) continuous_const
  | ih s => exact h0 s

theorem o097893 (A : S →L[ℂ] S) (C : ℝ) (h : ∀ s, ‖A s‖ ≤ C * ‖s‖) (u : Completion S) : ‖A.completion u‖ ≤ C * ‖u‖ := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih s => rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]; exact h s

theorem v925712 (A : ℕ → S →L[ℂ] S) (C : ℝ) (h : ∀ k s, ‖A k s‖ ≤ C * ‖s‖) (h0 : ∀ s t : S, Tendsto (fun k => ⟪t, A k s⟫_ℂ) atTop (𝓝 0))
    (u b : Completion S) : Tendsto (fun k => ⟪b, (A k).completion u⟫_ℂ) atTop (𝓝 0) := by
  refine w247127 (fun k b => ⟪b, (A k).completion u⟫_ℂ) (C * ‖u‖) (fun k x y => ?_) (fun t => ?_) b
  · rw [← inner_sub_left, mul_comm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (o097893 _ C (h k) u) (norm_nonneg _))
  refine w247127 (fun k u => ⟪(t : Completion S), (A k).completion u⟫_ℂ) (‖(t : Completion S)‖ * C) (fun k x y => ?_) (fun s => ?_) u
  · rw [← inner_sub_right, ← map_sub, mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (o097893 _ C (h k) _) (norm_nonneg _))
  · simpa only [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe] using h0 s t

theorem v076777 (X : Module.End ℂ S) (u : Completion S) (h : ∀ a b : Completion S,
    (∀ s : S, ⟪a, (s : Completion S)⟫_ℂ + ⟪b, ((X s : S) : Completion S)⟫_ℂ = 0) → ⟪a, u⟫_ℂ = 0) : ∃ s : ℕ → S,
    Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧ Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 0) := by
  let ι : S →ₗ[ℂ] Completion S := Completion.toComplₗᵢ.toLinearMap
  let g : S →ₗ[ℂ] WithLp 2 (Completion S × Completion S) := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ ι.prod (ι ∘ₗ X)
  have m : WithLp.toLp 2 (u, (0 : Completion S)) ∈ (LinearMap.range g)ᗮᗮ := fun p hp => by
    rw [WithLp.prod_inner_apply]
    exact (congrArg₂ (· + ·) (h p.fst p.snd fun s => (Submodule.mem_orthogonal' _ _).1 hp _ ⟨s, rfl⟩) (inner_zero_right _)).trans (add_zero _)
  rw [Submodule.orthogonal_orthogonal_eq_closure] at m
  obtain ⟨x, h1, h2⟩ := mem_closure_iff_seq_limit.1 m
  choose s hs using h1
  rw [← funext hs] at h2
  have h3 := ((WithLp.prodContinuousLinearEquiv 2 ℂ (Completion S) (Completion S)).continuous.tendsto _).comp h2
  exact ⟨s, (continuous_fst.tendsto _).comp h3, (continuous_snd.tendsto _).comp h3⟩

theorem w230258 (X : Module.End ℂ S) (J J' : ℕ → S →L[ℂ] S) (hX : ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, X v⟫_ℂ) (w513829 : ∀ k u v, ⟪J k u, v⟫_ℂ = ⟪u, J' k v⟫_ℂ)
    {C C' : ℝ} (w747348 : ∀ k, ‖J k‖ ≤ C) (t : ∀ s s', Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ)) (w583709 : ∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖)
    (w462446 : ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C' * ‖u‖) (u : Completion S) (p : ∀ s : S, ⟪((X s : S) : Completion S), u⟫_ℂ = 0) (a b : Completion S)
    (h : ∀ s : S, ⟪a, (s : Completion S)⟫_ℂ + ⟪b, ((X s : S) : Completion S)⟫_ℂ = 0) : ⟪a, u⟫_ℂ = 0 := by
  let K : ℕ → S →L[ℂ] S := fun k => (X ∘ₗ (J k).toLinearMap - (J k).toLinearMap ∘ₗ X).mkContinuous C' (w462446 k)
  let Y : ℕ → S →L[ℂ] S := fun k => (X ∘ₗ (J k).toLinearMap).mkContinuousOfExistsBound (w583709 k)
  have w456038 : ∀ k s, K k s = X (J k s) - J k (X s) := fun _ _ => rfl
  have w223984 : ∀ k s, Y k s = X (J k s) := fun _ _ => rfl
  have e1 : ∀ k (v : Completion S), ⟪a, (J k - 1).completion v⟫_ℂ + ⟪b, (Y k).completion v⟫_ℂ = -⟪a, v⟫_ℂ := fun k v => by
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih s =>
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe, w223984, show (J k - 1) s = J k s - s from rfl,
        Completion.coe_sub, inner_sub_right]
      linear_combination h (J k s)
  have e2 : ∀ k (t : S) (v : Completion S), ⟪(t : Completion S), (Y k).completion v⟫_ℂ =
      ⟪(t : Completion S), (K k).completion v⟫_ℂ + ⟪((X (J' k t) : S) : Completion S), v⟫_ℂ := fun k t v => by
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih s =>
      simp only [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]
      rw [w223984, w456038, inner_sub_right, hX, ← inner_conj_symm (J' k t), ← w513829, inner_conj_symm, sub_add_cancel]
  have w694113 : ∀ k (c : Completion S), ⟪c, (Y k).completion u⟫_ℂ = ⟪c, (K k).completion u⟫_ℂ := fun k c => by
    induction c using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih t => rw [e2, p, add_zero]
  have l1 := v925712 (fun k => J k - 1) (C + 1) (fun k s => (norm_sub_le (J k s) s).trans (by
    have := (J k).le_of_opNorm_le (w747348 k) s
    linarith)) (fun s s' => by
      have := (t s s').sub_const ⟪s', s⟫_ℂ
      rw [sub_self] at this
      exact this.congr fun k => (inner_sub_right _ _ _).symm) u a
  have w079641 := v925712 K C' w462446 (fun s s' => by
    have := (t s (X s')).sub (t (X s) s')
    rw [hX, sub_self] at this
    exact this.congr fun k => by rw [w456038, inner_sub_right, hX]) u b
  have w166225 := l1.add w079641
  simp only [← w694113, e1, add_zero] at w166225
  exact neg_eq_zero.1 (tendsto_const_nhds_iff.1 w166225)

theorem w865629 {a b : ℝ} (h : 0 ≤ b) (k : a ^ 2 ≤ b ^ 2) : a ≤ b := (abs_le_of_sq_le_sq' k h).2

theorem w596958 {d d' : Module.End ℂ S} (ad : ∀ u v, ⟪d u, v⟫_ℂ = ⟪u, d' v⟫_ℂ) {A R : S →L[ℂ] S} (hA : ‖A‖ ≤ 1 / 4) (hR : ‖R‖ ≤ 1 / 4) {u j : S} {f D : ℝ}
    (e : j - u = d (A u) + A (d u) + R u) (hj : ‖j‖ ≤ 1 / 4 * ‖u‖ + f) (hD : D ^ 2 = ‖d u‖ ^ 2 + ‖d' u‖ ^ 2) (w085608 : 0 ≤ f) (w109557 : 0 ≤ D) :
    ‖u‖ ≤ 2 * f + D := by
  have a1 : ‖d u‖ ≤ D := w865629 w109557 (by rw [hD]; exact le_add_of_nonneg_right (sq_nonneg _))
  have a2 : ‖d' u‖ ≤ D := w865629 w109557 (by rw [hD]; exact le_add_of_nonneg_left (sq_nonneg _))
  have q : ⟪u, u⟫_ℂ = ⟪j - A (d u) - R u, u⟫_ℂ - ⟪A u, d' u⟫_ℂ := by
    rw [← ad, ← inner_sub_left, eq_add_of_sub_eq e]
    congr 1
    abel
  have w747348 := A.le_of_opNorm_le hA u
  have w583709 := A.le_of_opNorm_le hA (d u)
  have w462446 := R.le_of_opNorm_le hR u
  have w810668 : ‖j - A (d u) - R u‖ ≤ 1 / 2 * ‖u‖ + f + D / 4 := by
    have := norm_sub_le (j - A (d u)) (R u)
    have := norm_sub_le j (A (d u))
    linarith
  have w623347 : ‖u‖ * ‖u‖ ≤ (1 / 2 * ‖u‖ + f + D / 4) * ‖u‖ + 1 / 4 * ‖u‖ * D := by
    rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ), inner_self_re_eq_norm, q]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right w810668 (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul w747348 a2 (norm_nonneg _) (by positivity))))
  rcases (norm_nonneg u).eq_or_lt with z | z
  · rw [← z]; positivity
  · exact le_of_mul_le_mul_right (by linarith) z

theorem w859023 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ι : S →ₗᵢ[ℂ] H)
    (D : Module.End ℂ S) (hD : ∀ u v, ⟪D u, v⟫_ℂ = ⟪u, D v⟫_ℂ) (K : Submodule ℂ H)
    (hK : ∀ u, u ∈ K ↔ ∀ s : S, ⟪ι (D s), u⟫_ℂ = 0)
    (st : ∀ u ∈ K, ∃ s : ℕ → S, Tendsto (fun j => ι (s j)) atTop (𝓝 u) ∧ Tendsto (fun j => D (s j)) atTop (𝓝 0))
    {m : ℕ} (G : H →L[ℂ] (Fin m → ℂ)) (h : ∀ s, ‖s‖ ≤ 2 * ‖G (ι s)‖ + ‖D s‖) : FiniteDimensional ℂ K ∧
      (∃ b : Fin (Module.finrank ℂ K) → H, Orthonormal ℂ b ∧ Submodule.span ℂ (Set.range b) = K) ∧
      ∃ C, ∀ s : S, ∃ k ∈ K, ‖ι s - k‖ ≤ C * ‖D s‖ := by
  have e : ∀ (s : S), ∀ k ∈ K, ‖ι s - k‖ ≤ 2 * ‖G (ι s - k)‖ + ‖D s‖ := fun s k hk => by
    obtain ⟨t, t1, t2⟩ := st k hk
    have w823203 := t1.const_sub (ι s)
    have w748634 := (t2.const_sub (D s)).norm
    rw [sub_zero] at w748634
    refine le_of_tendsto_of_tendsto' w823203.norm ((((G.continuous.tendsto _).comp w823203).norm.const_mul 2).add w748634) fun j => ?_
    rw [Function.comp_apply, ← map_sub ι, ← map_sub D, ι.norm_map]
    exact h _
  have fd : FiniteDimensional ℂ K := Module.Finite.of_injective (G.toLinearMap ∘ₗ K.subtype) ((injective_iff_map_eq_zero _).2 fun k hk => by
    have := e 0 (-k) (neg_mem k.2)
    rw [map_zero ι, zero_sub, neg_neg, show G k = 0 from hk, map_zero, norm_zero, norm_zero, mul_zero, add_zero] at this
    exact Subtype.ext (norm_le_zero_iff.1 this))
  refine ⟨fd, ⟨K.subtypeₗᵢ ∘ stdOrthonormalBasis ℂ K, (stdOrthonormalBasis ℂ K).orthonormal.comp_linearIsometry _, ?_⟩, ?_⟩
  · rw [Set.range_comp]
    refine (Submodule.span_image K.subtype).trans ?_
    rw [← OrthonormalBasis.coe_toBasis, Module.Basis.span_eq, Submodule.map_subtype_top]
  obtain ⟨w, w247127, w187560⟩ : ∃ w : S →ₗ[ℂ] H, (∀ s, w s ∈ Kᗮ) ∧ ∀ s : S, ∃ k ∈ K, w s = ι s - k :=
    ⟨(LinearMap.id - K.starProjection.toLinearMap) ∘ₗ ι.toLinearMap, fun s => K.sub_starProjection_mem_orthogonal (ι s),
      fun s => ⟨_, K.starProjection_apply_mem (ι s), rfl⟩⟩
  by_contra hn
  have ex : ∀ j : ℕ, ∃ t : S, ‖w t‖ = 1 ∧ ‖D t‖ ≤ 1 / ((j : ℝ) + 1) := fun j => by
    obtain ⟨s, hs⟩ := not_forall.1 fun h => hn ⟨(j : ℝ) + 1, h⟩
    obtain ⟨k, hk, q⟩ := w187560 s
    have l : ((j : ℝ) + 1) * ‖D s‖ < ‖w s‖ := not_le.1 fun l => hs ⟨k, hk, by rwa [q] at l⟩
    have p : 0 < ‖w s‖ := lt_of_le_of_lt (by positivity) l
    refine ⟨((‖w s‖⁻¹ : ℝ) : ℂ) • s, ?_, ?_⟩ <;> rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm]
    · exact inv_mul_cancel₀ p.ne'
    · rw [inv_mul_eq_div, div_le_div_iff₀ p (by positivity)]
      linarith
  choose t t1 t2 using ex
  have w823203 : Tendsto (fun j => D (t j)) atTop (𝓝 0) := squeeze_zero_norm t2 tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨y, -, φ, hφ, w748634⟩ := (isCompact_closedBall (0 : Fin m → ℂ) ‖G‖).tendsto_subseq (x := fun j => G (w (t j))) fun j =>
    mem_closedBall_zero_iff.2 (G.unit_le_opNorm _ (t1 j).le)
  have w874698 := w823203.comp hφ.tendsto_atTop
  have c : CauchySeq fun j => w (t (φ j)) := by
    have l := ((cauchySeq_iff_tendsto_dist_atTop_0.1 w748634.cauchySeq).const_mul 2).add (cauchySeq_iff_tendsto_dist_atTop_0.1 w874698.cauchySeq)
    rw [mul_zero, add_zero] at l
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) l)
    obtain ⟨k, hk, q⟩ := w187560 (t (φ p.1) - t (φ p.2))
    simp only [Function.comp_apply, dist_eq_norm, ← map_sub, q]
    exact e _ k hk
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete c
  have u1 : ‖u‖ = 1 := tendsto_nhds_unique hu.norm (by simp only [t1]; exact tendsto_const_nhds)
  have w780697 : u ∈ Kᗮ := K.isClosed_orthogonal.mem_of_tendsto hu (Eventually.of_forall fun j => w247127 _)
  have w991243 : u ∈ K := (hK u).2 fun s => by
    have l := (tendsto_const_nhds (x := s)).inner (𝕜 := ℂ) w874698
    rw [inner_zero_right] at l
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := ι (D s))).inner (𝕜 := ℂ) hu) (l.congr fun j => ?_)
    obtain ⟨k, hk, q⟩ := w187560 (t (φ j))
    rw [q, inner_sub_right, (hK k).1 hk, sub_zero, ι.inner_map_map, hD]
    rfl
  rw [inner_self_eq_zero.1 (w780697 u w991243), norm_zero] at u1
  exact zero_ne_one u1

theorem w938749 (D : Module.End ℂ S) (hD : ∀ u v, ⟪D u, v⟫_ℂ = ⟪u, D v⟫_ℂ) (K : Submodule ℂ (Completion S))
    (hK : ∀ u, u ∈ K ↔ ∀ s : S, ⟪((D s : S) : Completion S), u⟫_ℂ = 0)
    (st : ∀ u ∈ K, ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧ Tendsto (fun j => D (s j)) atTop (𝓝 0))
    {m : ℕ} (F : S →L[ℂ] (Fin m → ℂ)) (h : ∀ s, ‖s‖ ≤ 2 * ‖F s‖ + ‖D s‖) : FiniteDimensional ℂ K ∧
      (∃ b : Fin (Module.finrank ℂ K) → Completion S, Orthonormal ℂ b ∧ Submodule.span ℂ (Set.range b) = K) ∧
      ∃ C, ∀ s : S, ∃ k ∈ K, ‖(s : Completion S) - k‖ ≤ C * ‖D s‖ :=
  w859023 Completion.toComplₗᵢ D hD K hK st F.fromCompletion fun s => by
    rw [Completion.coe_toComplₗᵢ, F.fromCompletion_apply_coe]; exact h s

end w675311.w776185.w643057
