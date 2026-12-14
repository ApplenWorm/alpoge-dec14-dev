import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.LT.M
open Matrix Module Complex

structure w032377 (F : IntermediateField ℚ ℂ) where
  d : ℕ
  s : Fin d → ℂ ≃+* ℂ
  a : Fin d → ℂ
  b : Fin d → ℂ
  mem : ∀ k, a k ∈ F ∧ b k ∈ F
  w511153 : ∀ σ : ℂ ≃+* ℂ, ∃ t, ∀ x ∈ F, σ x = s t x
  rat : ∀ x ∈ F, ∃ q : ℚ, ∑ t, s t x = q
  du : ∀ k l, ∑ t, s t (b k) * s t (a l) = if k = l then 1 else 0
variable {F : IntermediateField ℚ ℂ}
theorem w537204 [FiniteDimensional ℚ F] (ex : ∀ φ : F →ₐ[ℚ] ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ x : F, σ x = φ x) : Nonempty (w032377 F) := by
  choose s hs using ex
  let o := Fintype.equivFinOfCardEq (AlgHom.card ℚ F ℂ)
  let β := finBasis ℚ F
  have tr : ∀ x : F, ∑ t, s (o.symm t) x = (Algebra.trace ℚ F x : ℚ) := fun x => by
    simp only [hs]
    exact (o.symm.sum_comp fun φ => φ x).trans (trace_eq_sum_embeddings ℂ).symm
  refine ⟨⟨_, fun t => s (o.symm t), fun k => β k, fun k => β.traceDual k, fun k => ⟨(β k).2, (β.traceDual k).2⟩, fun σ =>
    ⟨o (σ.toRingHom.toRatAlgHom.comp F.val), fun x m => ?_⟩, fun x m => ⟨_, tr ⟨x, m⟩⟩, fun k l => ?_⟩⟩
  · rw [o.symm_apply_apply]; exact (hs (σ.toRingHom.toRatAlgHom.comp F.val) ⟨x, m⟩).symm
  · simp only [← map_mul]
    refine (tr (β.traceDual k * β l)).trans ?_
    rw [β.trace_traceDual_mul]
    simp [apply_ite, eq_comm]
namespace w032377
variable (K : w032377 F)
def symm : w032377 F := { K with
  a := K.b, b := K.a, mem := fun k => (K.mem k).symm, du := fun k l => by simpa only [mul_comm, eq_comm] using K.du l k }
theorem w141970 (t u : Fin K.d) : ∑ k, K.s t (K.a k) * K.s u (K.b k) = if t = u then 1 else 0 :=
  congrFun₂ ((mul_eq_one_comm (a := of fun k t => K.s t (K.b k)) (b := of fun t k => K.s t (K.a k))).1 (Matrix.ext K.du)) t u
open Classical in
theorem v011996 (σ : ℂ ≃+* ℂ) : ∑ k, σ (K.a k) * K.b k = if ∀ x ∈ F, σ x = x then 1 else 0 := by
  obtain ⟨t, p⟩ := K.w511153 σ
  obtain ⟨u, q⟩ := K.w511153 (RingEquiv.refl ℂ)
  replace q : ∀ x ∈ F, K.s u x = x := fun x m => (q x m).symm
  split_ifs with c
  · simpa [q _ (K.mem _).1, q _ (K.mem _).2, c _ (K.mem _).1] using K.w141970 u u
  · have := K.w141970 t u
    rw [if_neg fun e => c fun x m => by rw [p x m, e, q x m]] at this
    simpa [q _ (K.mem _).2, p _ (K.mem _).1] using this
theorem v957874 (w : Fin K.d → ℂ) (t : Fin K.d) : ∑ k, (∑ u, K.s u (K.b k) * w u) * K.s t (K.a k) = w t := by
  have : ∀ k, (∑ u, K.s u (K.b k) * w u) * K.s t (K.a k) = ∑ u, K.s t (K.a k) * K.s u (K.b k) * w u := fun k => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, K.w141970]
theorem exp {x : ℂ} (m : x ∈ F) : ∃ q : Fin K.d → ℚ, (∀ k, ∑ t, K.s t (K.b k) * K.s t x = q k) ∧ ∑ k, q k * K.a k = x := by
  choose q h using fun k => K.rat _ (mul_mem (K.mem k).2 m)
  simp only [map_mul] at h
  obtain ⟨u, -⟩ := K.w511153 (RingEquiv.refl ℂ)
  exact ⟨q, h, (K.s u).injective (by simpa [h] using K.v957874 (fun t => K.s t x) u)⟩
theorem inj {κ κ' : Type} [Fintype κ] {B : κ → κ' → ℂ} (m : ∀ k p, B k p ∈ F) (li : ∀ c : κ → ℚ, (∀ p, ∑ k, c k * B k p = 0) → c = 0)
    {x : κ → ℂ} (z : ∀ t p, ∑ k, x k * K.s t (B k p) = 0) : x = 0 := by
  choose q h e using fun k p => K.exp (m k p)
  have y : ∀ p l, ∑ k, q k p l • x k = 0 := fun p l => by
    simp only [Rat.smul_def, ← h, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, mul_comm _ (x _), z, mul_zero, Finset.sum_const_zero]
  refine funext fun k => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (li (fun k => φ (x k)) fun p => ?_) k
  have w : ∀ l, ∑ k, (φ (x k) : ℂ) * q k p l = 0 := fun l => by
    have := congrArg φ (y p l)
    simp only [map_sum, map_smul, map_zero, smul_eq_mul, mul_comm (q _ _ _)] at this
    exact_mod_cast this
  simp only [← e, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, w, zero_mul, Finset.sum_const_zero]
variable (re : ∀ t, ∀ x ∈ F, (K.s t x).im = 0)
include re
theorem w326403 (w : Fin K.d → ℝ) : ∃ c : Fin K.d → ℝ, ∀ t, ∑ k, c k * K.s t (K.a k) = w t :=
  ⟨fun k => (∑ u, K.s u (K.b k) * w u).re, fun t => (Finset.sum_congr rfl fun k _ => by
    rw [(conj_eq_iff_re.1 (conj_eq_iff_im.2 (by simp [re _ _ (K.mem k).2])))]).trans (K.v957874 _ t)⟩
theorem w524161 (w : Fin K.d → ℝ) (n : ∀ t, w t ≠ 0) : ∃ x ∈ F, ∀ t, 0 < w t * (K.s t x).re := by
  obtain ⟨c, h⟩ := K.w326403 re w
  obtain ⟨q, p⟩ := (DenseRange.piMap fun _ : Fin K.d => Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    (s := ⋂ t, {c | 0 < w t * (∑ k, c k * K.s t (K.a k)).re}) (isOpen_iInter_of_finite fun t => isOpen_lt continuous_const
    (by fun_prop)) ⟨c, Set.mem_iInter.2 fun t => by rw [Set.mem_setOf, h]; exact mul_self_pos.2 (n t)⟩
  exact ⟨∑ k, q k * K.a k, sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem F _) (K.mem k).1, fun t => by
    simpa using Set.mem_iInter.1 p t⟩
end w032377
end w581521.LT.M
