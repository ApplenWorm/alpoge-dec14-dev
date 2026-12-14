import P.M26840
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w157254
open Matrix Finset w581521.L w421579 w820644
section
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : w295602 n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
omit [CharZero K]
end
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : w872068 n l} (d : w449706 L l c a β B δ w t)
  {y : w295602 n ℚ_[l]}
theorem w305704 [w399838.T.Sc] (w454723 : w581521.w608183.T.w681509) (c : ℕ) : w399838.T.w213904 (w399838.T.w943200 c) (w399838.T.v836415 1) w399838.T.w943200 fun C : ℕ => ∀ {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : w872068 n l}
    (d : w449706 L l c a β B δ w t), ∃ π : ℤ → w427199 n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, w779333 (w972854 l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, w454723⟩ := w454723 c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.w084346.2.1
  choose π p1 p2 w042049 using fun k => w454723 _ L _ _ _ d.ok.1 d.x (w767015 z (by have := d.ok.1.1; omega)) (d.w236842.1 _ (by simp)) {k}
  refine ⟨π, v989340 z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨w800385 z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (w379932 d)).eq, ← mulVec_mulVec, m],
    fun i => w311310 (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← w343292, w839319.1 d.ty.1.w084346.2.2.1, Int.cast_zero, zero_smul, w611040]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (w042049 k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (w042049 i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(w042049 k j y q).1 o, ← o]
    · rw [(w042049 k j y q).2 o]; exact zero_mem _
theorem w848386 [w399838.T.Sc] (w217802 : w581521.w608183.T.w643235) (c : ℕ) : w399838.T.w213904 (w399838.T.w943200 c) (w399838.T.v836415 1) w399838.T.w943200 fun C : ℕ => ∀ {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {β : ℕ}, v364617 L (w972854 l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], w213904 L y g → w213904 L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), w213904 L y g → v080436 (w972854 l) (l ^ (C * β + j))⁻¹ y → g ∈ w943703 L (w972854 l) (l ^ j)⁻¹ := by
  obtain ⟨C, w217802⟩ := w217802 c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (w217802 _ L _ _ _ o).2.1 y g k⁻¹ e (w306240.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, w213904 L y g → v080436 (w972854 l) (l ^ (C * β + j))⁻¹ y → w213904 L (-y) g⁻¹ ∧ w779333 (w972854 l) (l ^ j)⁻¹ (g.1 - 1) ∧ w779333 (w972854 l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (w217802 _ L _ _ _ o).2.2 y e.1
      obtain rfl := w623490 e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (v023688 _)).trans (v023688 β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (v023688 _)).ne'] at this
      exact ⟨a, this, by simpa using (w867180 this (inv_le_one_of_one_le₀ (v023688 j))).add w770000⟩
  exact (w492113 (by positivity)).2 ⟨w144116 e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (w795944 p)).2.2⟩, (k y g e p).2.1⟩
end w581521.w608183.w157254
