import Mathlib

set_option autoImplicit false
namespace w581521.w355979.w669762
open Matrix Submodule
variable {k K ι Y : Type} [Field k] [Field K] [Fintype ι] [DecidableEq ι] (j : k →+* K) {W : Submodule k (ι → k)}

omit [DecidableEq ι] in
theorem w110705 {u : Matrix ι ι k} (h : ∀ w ∈ W, u *ᵥ w ∈ W) : ∀ x ∈ span K ((j ∘ ·) '' W), u.map j *ᵥ x ∈ span K ((j ∘ ·) '' W) :=
  (span_le (p := (span K _).comap (u.map j).mulVecLin)).2 (by
    rintro _ ⟨w, m, rfl⟩; exact subset_span ⟨_, h w m, funext (j.map_mulVec u w)⟩)
theorem v467982 {W' : Submodule K (ι → K)} (c : IsCompl (span K ((j ∘ ·) '' W)) W') : ∃ q : Matrix ι ι k, (∀ x, q *ᵥ x ∈ W) ∧
    (∀ w ∈ W, q *ᵥ w = w) ∧ ∀ u : Matrix ι ι k, (∀ w ∈ W, u *ᵥ w ∈ W) → (∀ w ∈ W', u.map j *ᵥ w ∈ W') → q * u = u * q := by
  let _ := j.toAlgebra
  obtain ⟨φ, f⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j.injective)
  have f1 : ∀ a b, φ (j a * b) = a * φ b := fun a b => φ.map_smul a b
  obtain ⟨q, e⟩ : ∃ q : Matrix ι ι k, ∀ x, q *ᵥ x = φ ∘ (span K _).projection W' c (j ∘ x) := ⟨LinearMap.toMatrix' (φ.compLeft ι ∘ₗ
    ((span K _).projection W' c).restrictScalars k ∘ₗ (Algebra.linearMap k K).compLeft ι), fun x => LinearMap.toMatrix'_mulVec _ x⟩
  refine ⟨q, fun x => ?_, fun w m => ?_, fun u a b => mulVec_injective (funext fun x => ?_)⟩
  · rw [e, ← one_smul K (projection _ W' c _)]
    refine span_induction (p := fun y _ => ∀ s : K, φ ∘ (s • y) ∈ W) ?_ (fun s => ?_) (fun y z _ _ a b s => ?_) (fun t y _ a s => ?_)
      (projection_apply_mem c _) 1
    · rintro _ ⟨w, m, rfl⟩ s
      exact Set.mem_of_eq_of_mem (funext fun i => (congrArg φ (mul_comm _ _)).trans ((f1 _ _).trans (mul_comm _ _))) (W.smul_mem (φ s) m)
    · exact Set.mem_of_eq_of_mem (funext fun i => by simp) W.zero_mem
    · exact Set.mem_of_eq_of_mem (funext fun i => by simp) (W.add_mem (a s) (b s))
    · rw [smul_smul]; exact a _
  · rw [e, projection_apply_left c ⟨_, subset_span ⟨w, m, rfl⟩⟩]
    exact funext fun i => LinearMap.congr_fun f (w i)
  · rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, show j ∘ (u *ᵥ x) = u.map j *ᵥ (j ∘ x) from funext (j.map_mulVec u x)]
    obtain ⟨y, m, z, m', s⟩ := mem_sup.1 (c.sup_eq_top.ge (mem_top (x := j ∘ x)))
    rw [← s, mulVec_add, map_add, map_add, projection_apply_left c ⟨y, m⟩, projection_apply_left c ⟨_, w110705 j a y m⟩,
      projection_apply_right c ⟨z, m'⟩, projection_apply_right c ⟨_, b z m'⟩, add_zero, add_zero]
    exact funext fun i => (map_sum φ _ _).trans (Finset.sum_congr rfl fun l _ => f1 _ _)

theorem v463997 [CharZero k] [Finite Y] {H : Submonoid (Matrix ι ι k)} (i : ∀ g ∈ H, ∃ g' ∈ H, g' * g = 1) (st : ∀ g ∈ H, ∀ w ∈ W, g *ᵥ w ∈ W)
    {q : Matrix ι ι k} (w087246 : ∀ x, q *ᵥ x ∈ W) (w105579 : ∀ w ∈ W, q *ᵥ w = w) (c : H → Y)
    (cl : ∀ g h : H, c g = c h → q * (g.1 * h.1⁻¹) = g.1 * h.1⁻¹ * q) : ∃ W', IsCompl W W' ∧ ∀ g ∈ H, ∀ w ∈ W', g *ᵥ w ∈ W' := by
  classical
  have i : ∀ g ∈ H, g⁻¹ ∈ H ∧ g⁻¹ * g = 1 ∧ g * g⁻¹ = 1 := fun g m => (i g m).elim fun _ e =>
    (inv_eq_left_inv e.2).symm ▸ ⟨e.1, e.2, mul_eq_one_comm.1 e.2⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset (Matrix ι ι k), ∀ p, p ∈ s ↔ ∃ g ∈ H, g⁻¹ * q * g = p := by
    refine Set.Finite.exists_finset (s := {p | ∃ g ∈ H, g⁻¹ * q * g = p}) ((Set.finite_range fun y => (Set.rangeSplitting c y).1⁻¹ * q * (Set.rangeSplitting c y).1).subset ?_)
    rintro _ ⟨g, m, rfl⟩
    refine ⟨⟨_, ⟨g, m⟩, rfl⟩, ?_⟩
    have := cl _ _ (Set.apply_rangeSplitting c ⟨_, ⟨g, m⟩, rfl⟩)
    beta_reduce
    generalize Set.rangeSplitting c _ = h at this ⊢
    linear_combination (norm := noncomm_ring) h.1⁻¹ * this * g - h.1⁻¹ * q * h.1 * (i g m).2.1 + (i _ h.2).2.1 * g⁻¹ * q * g
  have w391106 : ∀ g ∈ H, ∀ p ∈ s, g⁻¹ * p * g ∈ s := fun g m p o => by
    obtain ⟨h, t, rfl⟩ := (hs p).1 o
    exact (hs _).2 ⟨_, H.mul_mem t m, by simp only [Matrix.mul_inv_rev, mul_assoc]⟩
  have s0 : (s.card : k) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨_, (hs _).2 ⟨1, H.one_mem, rfl⟩⟩)
  refine ⟨_, LinearMap.IsProj.isCompl (f := (s.card : k)⁻¹ • (∑ p ∈ s, p).mulVecLin) ⟨fun x => W.smul_mem _ ?_, fun x m => ?_⟩, fun g m w o => ?_⟩
  · rw [mulVecLin_apply, sum_mulVec]
    refine W.sum_mem fun p o => ?_
    obtain ⟨g, t, rfl⟩ := (hs p).1 o
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact st _ (i g t).1 _ (w087246 _)
  · rw [LinearMap.smul_apply, mulVecLin_apply, sum_mulVec, Finset.sum_congr rfl (g := fun _ => x) fun p o => by
      obtain ⟨g, t, rfl⟩ := (hs p).1 o
      rw [← mulVec_mulVec, ← mulVec_mulVec, w105579 _ (st g t x m), mulVec_mulVec, (i g t).2.1, one_mulVec], Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ s0]
  · have inj : Function.Injective fun p => g⁻¹ * p * g := fun p p' e => by
      beta_reduce at e
      linear_combination (norm := noncomm_ring) g * e * g⁻¹ - (i g m).2.2 * (p - p') * g * g⁻¹ - (p - p') * (i g m).2.2
    have e : ∑ p ∈ s, p = g⁻¹ * (∑ p ∈ s, p) * g := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_image (f := fun p => p) inj.injOn, Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.2 (w391106 g m)) (Finset.card_image_of_injective s inj).ge]
    rw [LinearMap.mem_ker, LinearMap.smul_apply, mulVecLin_apply] at o ⊢
    rw [mulVec_mulVec, ← one_mul (_ * g), ← (i g m).2.2, mul_assoc, ← mul_assoc g⁻¹, ← e, ← mulVec_mulVec, ← mulVec_smul, o, mulVec_zero]

end w581521.w355979.w669762
