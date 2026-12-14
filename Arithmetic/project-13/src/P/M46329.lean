module

public import P.M18843
import P.M64608
import P.M19577

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace w357961.w877358.w706244
open v556251 v556251.w286355
variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) {z z' : w560912 𝔏}

theorem w479518 (S : 𝔏) : v.w199037 S ∈ v.T.C Unit := (v.pure S).1

theorem w347604 (S : 𝔏) : v.w199037 S ≤ v.T.o := w972527 v.T.o ▸ (v.pure S).2.1

theorem w662393 (z : w560912 𝔏) : (v.w893878 z).pt.1 ∈ v.T.C Unit := v.T.w455080 _ (v.w893878 z).pt.2

theorem w047785 (hz : (range z.step).Finite) (c : ℝ) : v.w199037 (z.step c) ≤ v.T.w857491 c (v.w893878 z).pt.1 := by
  have le := (w369498 c (v.T.w647272 _ _ (w479518 v _)) (w662393 v z)).2 ((v.w255624 z hz).1 (mem_range_self c))
  rwa [← w571527 _ _ (w479518 v _), add_neg_cancel, w033000 (w479518 v _)] at le

theorem w148507 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.w893878 z).pt.1 ≤ v.T.w857491 (-M) (v.w199037 (z.step c)) ⊔ v.T.w857491 (-c) v.T.o := by
  have hs := w560912.w408578 hz
  obtain ⟨R, -, -, top⟩ := hs.w447613
  refine ⟨max M₀ R, le_max_left _ _, (v.w255624 z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((w369498 _ (w479518 v _) w323218).2 (w347604 v _)).trans
      (w884251 (neg_le_neg h₁) w323218)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((w369498 _ (w479518 v _) (w479518 v _)).2 (v.w199037.monotone (hs.anti h₁))).trans
      (w884251 (neg_le_neg (h₂.trans (le_max_right _ _))) (w479518 v _))).trans le_sup_left
  · rw [top β h₂, v.w422231, w831405]
    exact bot_le

theorem w107467 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.w857491 c (v.w893878 z).pt.1 ≤ v.T.w247121 φ (v.w199037 (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := w148507 v hz (c - φ) c
  set S := v.w199037 (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := w479518 v _
  have ho : v.T.o ∈ v.T.C Unit := w323218
  have w043798 := (w369498 c (w662393 v z) ((v.T.C Unit).sup_mem (v.T.w647272 _ _ hS) (v.T.w647272 _ _ ho))).2 le
  rw [w268126 _ (v.T.w647272 _ _ hS) (v.T.w647272 _ _ ho), ← w571527 _ _ hS, ← w571527 _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at w043798
  have pure := w116615 (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, w033000 ho, w033000 hS] at pure
  refine (inf_le_inf_left _ w043798).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.w181628 φ hφ _ ho), inf_comm, pure, w247121, w972527]

theorem w879141 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.w199037 (z.step c)) (v.T.w247121 φ (v.w199037 (z'.step (c - φ))))).toReal ≤ dist (v.w893878 z) (v.w893878 z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.tow738040.w306537 (v.w893878 z).pt (v.w893878 z').pt) ?_) (w075919 _ _)
  calc v.T.rel (v.w199037 (z.step c)) (v.T.w247121 φ (v.w199037 (z'.step (c - φ))))
      ≤ v.T.rel (v.w199037 (z.step c)) (v.w199037 (z.step c) ⊓ v.T.w857491 c (v.w893878 z').pt.1) :=
        v.T.w895721 _ ((inf_le_inf_right _ (w347604 v _)).trans (w107467 v hz' c hφ))
    _ = v.T.rel (v.w199037 (z.step c)) (v.T.w857491 c (v.w893878 z').pt.1) := v.T.w961613 _ _
    _ ≤ v.T.rel (v.T.w857491 c (v.w893878 z).pt.1) (v.T.w857491 c (v.w893878 z').pt.1) := v.T.w473026 (w047785 v hz c) _
    _ = v.T.rel (v.w893878 z).pt.1 (v.w893878 z').pt.1 := w530617 c (w662393 v z) (w662393 v z')

end w357961.w877358.w706244
