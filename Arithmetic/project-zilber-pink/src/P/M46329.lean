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

theorem w347604 (S : 𝔏) : v.w199037 S ≤ v.T.o := by simpa only [v556251.w972527] using (v.pure S).2.1

theorem w662393 (z : w560912 𝔏) : (v.w893878 z).pt.1 ∈ v.T.C Unit := v.T.w455080 Unit (v.w893878 z).pt.2

theorem w047785 (hz : (range z.step).Finite) (c : ℝ) :
    v.w199037 (z.step c) ≤ v.T.w857491 c (v.w893878 z).pt.1 := by
  have hB := w706244.w479518 v (z.step c)
  rw [← w033000 hB, ← add_neg_cancel c, w571527 c (-c) hB]
  exact (w369498 c (v.T.w647272 _ _ hB) (w662393 v z)).2 ((v.w255624 z hz).1 ⟨c, rfl⟩)

theorem w148507 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.w893878 z).pt.1 ≤ v.T.w857491 (-M) (v.w199037 (z.step c)) ⊔ v.T.w857491 (-c) v.T.o := by
  obtain ⟨R, -, -, hR⟩ := (w560912.w408578 hz).w447613
  refine ⟨max M₀ R, le_max_left _ _, (v.w255624 z hz).2 ?_⟩
  rintro _ ⟨β, rfl⟩
  have hB := w706244.w479518 v
  rcases le_or_gt c β with hc | hc
  · rcases le_or_gt R β with hβ | hβ
    · simp only [hR β hβ, w877358.w422231, w831405, bot_le]
    refine le_sup_of_le_left (((w369498 _ (hB _) (hB _)).2 (v.w199037.monotone (z.anti hc))).trans ?_)
    exact w884251 (by linarith [le_max_right M₀ R]) (hB _)
  · exact le_sup_of_le_right (((w369498 _ (hB _) w323218).2 (w347604 v _)).trans
      (w884251 (by linarith) w323218))

theorem w107467 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.w857491 c (v.w893878 z).pt.1 ≤ v.T.w247121 φ (v.w199037 (z.step (c - φ))) := by
  obtain ⟨M, hM, hle⟩ := w148507 v hz (c - φ) c
  have hB := w706244.w479518 v (z.step (c - φ))
  have hs := (v.T.C Unit).sup_mem (v.T.w647272 (-M) _ hB) (v.T.w647272 (-(c - φ)) _ w323218)
  have h1 := (w369498 c (w662393 v z) hs).2 hle
  rw [w268126 c (v.T.w647272 _ _ hB) (v.T.w647272 _ _ w323218), ← w571527 _ _ hB,
    ← w571527 _ _ w323218, show c + -(c - φ) = φ by ring] at h1
  have h2 := w116615 (φ := 0) (M := M - c) (v.pure (z.step (c - φ))) (by linarith)
  rw [neg_zero, w033000 w323218, w033000 hB, neg_sub, ← neg_add_eq_sub, inf_comm] at h2
  rw [v556251.w247121, v556251.w972527, ← h2, inf_sup_assoc_of_le _ (v.T.w181628 φ hφ _ w323218)]
  exact inf_le_inf_left _ (by rwa [add_comm])

theorem w879141 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ)
    {φ : ℝ} (hφ : 0 ≤ φ) : (v.T.rel (v.w199037 (z.step c)) (v.T.w247121 φ (v.w199037 (z'.step (c - φ))))).toReal
      ≤ dist (v.w893878 z) (v.w893878 z') := by
  have h1 := le_inf (w047785 v hz c) (w347604 v (z.step c))
  have h2 := inf_comm (v.T.w857491 c (v.w893878 z').pt.1) v.T.o ▸ w107467 v hz' c hφ
  refine (ENNReal.toReal_mono (w738040.w306537 _ _) ?_).trans (v556251.w075919 _ _)
  exact ((w924590.w473026 _ h1 _).trans (w924590.w895721 _ _ h2)).trans
    ((w924590.w800780 _ _ _ _).trans (w530617 c (w662393 v z) (w662393 v z')).le)

end w357961.w877358.w706244
