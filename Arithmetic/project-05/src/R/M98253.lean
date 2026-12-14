import Mathlib
import R.M92452
import R.M09175
import R.M94334
import R.M25534
import R.M98547
import R.M64701
import R.M86477
import R.M41509
import R.M19847
import R.M20159
import R.M05136
import R.M31313
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]

namespace w534533

theorem w840856 (S : w534533 k Y w864074) (s a b : ℕ)
    (hsa : s < a) (hab : a + 1 ≤ b) :
    S.w478268 s a hsa ≫ S.w768930 a ≫ S.w480309 hab =
      S.w478268 s b (lt_of_lt_of_le hsa (le_trans (Nat.le_succ a) hab)) := by
  rw [← Category.assoc, ← S.w832621 s a hsa, S.w304156]

theorem w072043 (S : w534533 k Y w864074) (a b : ℕ) (hab : a + 1 ≤ b) :
    S.w391911 a ≫ S.w480309 hab =
      S.w478268 a b (lt_of_lt_of_le (Nat.lt_succ_self a) hab) := by
  rw [← S.w833599 a, S.w304156]

def w544304 (S : w534533 k Y w864074) (h : S.w336351) (i : ℕ) :
    S.w150375 i ⟶ Y :=
  (coprod.inr : S.w150375 i ⟶ S.w755321 i) ≫ (S.w344573 h).w011900 i

theorem w443618 (S : w534533 k Y w864074) (h : S.w336351) (s i : ℕ)
    (hs : s < i) :
    S.w478268 s i hs ≫ S.w544304 h i = S.w715223 s ≫ S.w606796 s :=
  w291868 S h s i hs

theorem w605980 (S : w534533 k Y w864074) (h : S.w336351) (i : ℕ) :
    coprod.desc (S.w606796 i) (S.w544304 h i) = (S.w344573 h).w011900 i := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc]
    exact (w209150 S h i).symm
  · rw [coprod.inr_desc]
    rfl

end w534533

namespace w367756

variable {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {w453090 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType w453090]
  {S : w534533 k Y w864074} {S' : w534533 k' Y' w453090}

theorem w888889 (F : w367756 S S') : AlgebraicGeometry.Flat F.w099340 := by
  have hg : AlgebraicGeometry.Flat F.w664440 := F.w581895
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback F.w925206.flip hg

theorem w996444 (F : w367756 S S') (j : ℕ) (hj : j < S'.v725453) :
    F.reindex j + 1 ≤ F.reindex (j + 1) :=
  F.w605512 j hj

theorem w487469 (F : w367756 S S') {s j : ℕ} (hsj : s < j)
    (hj : j ≤ S'.v725453) : F.reindex s < F.reindex j :=
  F.w213310 hsj hj

private theorem w482135 (F : w367756 S S') (j : ℕ) (hj : j + 1 ≤ S'.v725453) :
    F.reindex j ≤ F.reindex (j + 1) :=
  (F.w605512 j (by omega)).le

private theorem w220693 (F : w367756 S S') (j : ℕ) (hj : j + 1 ≤ S'.v725453) :
    F.reindex j < F.reindex (j + 1) :=
  F.w605512 j (by omega)

theorem w764225 (F : w367756 S S') (j : ℕ) (hj : j ≤ S'.v725453) :
    F.w012863 j hj ≫ S.w606796 (F.reindex j) = S'.w606796 j ≫ F.w099340 := by
  have : CategoryTheory.Mono S.emb := inferInstance
  have key : (F.w012863 j hj ≫ S.w606796 (F.reindex j)) ≫ S.emb
      = (S'.w606796 j ≫ F.w099340) ≫ S.emb := by
    calc (F.w012863 j hj ≫ S.w606796 (F.reindex j)) ≫ S.emb
        = F.w012863 j hj ≫ (S.w606796 (F.reindex j) ≫ S.emb) := Category.assoc _ _ _
      _ = F.w012863 j hj ≫
            (S.w440371 (F.reindex j) ≫ S.w481659.w011900 (F.reindex j)) := by
            rw [S.w310671 (F.reindex j)]
      _ = (F.w012863 j hj ≫ S.w440371 (F.reindex j)) ≫
            S.w481659.w011900 (F.reindex j) := (Category.assoc _ _ _).symm
      _ = (S'.w440371 j ≫ F.w679184 j hj) ≫ S.w481659.w011900 (F.reindex j) := by
            rw [F.w369690 j hj]
      _ = S'.w440371 j ≫ (F.w679184 j hj ≫ S.w481659.w011900 (F.reindex j)) :=
            Category.assoc _ _ _
      _ = S'.w440371 j ≫ (S'.w481659.w011900 j ≫ F.w664440) := by
            rw [(F.w097497 j hj).w]
      _ = (S'.w440371 j ≫ S'.w481659.w011900 j) ≫ F.w664440 :=
            (Category.assoc _ _ _).symm
      _ = (S'.w606796 j ≫ S'.emb) ≫ F.w664440 := by rw [S'.w310671 j]
      _ = S'.w606796 j ≫ (S'.emb ≫ F.w664440) := Category.assoc _ _ _
      _ = S'.w606796 j ≫ (F.w099340 ≫ S.emb) := by rw [F.w925206.w]
      _ = (S'.w606796 j ≫ F.w099340) ≫ S.emb := (Category.assoc _ _ _).symm
  exact (cancel_mono S.emb).mp key

theorem w518000 (F : w367756 S S') (j : ℕ) (hj : j ≤ S'.v725453) :
    IsPullback (F.w012863 j hj) (S'.w606796 j) (S.w606796 (F.reindex j))
      F.w099340 := by
  have h1 := (F.w698086 j hj).paste_vert (F.w097497 j hj)
  have h2 : IsPullback (F.w012863 j hj) (S'.w606796 j ≫ S'.emb)
      (S.w606796 (F.reindex j) ≫ S.emb) F.w664440 := by
    rw [S'.w310671 j, S.w310671 (F.reindex j)]
    exact h1
  exact h2.of_bot (F.w764225 j hj) F.w925206

theorem w302954 (F : w367756 S S') (s : ℕ) (hs : s < S.v725453)
    (w585681 : ∀ j, j < S'.v725453 → F.reindex j ≠ s) (Q : Scheme.{u}) (q : Q ⟶ S.w461403 s)
    (p : Q ⟶ Y') (hcomm : q ≫ S.w715223 s ≫ S.w606796 s = p ≫ F.w099340) :
    IsEmpty ↥Q := by
  refine F.w087404 s hs w585681 Q q (p ≫ S'.emb) ?_
  calc q ≫ S.w715223 s ≫ S.w440371 s ≫ S.w481659.w011900 s
      = q ≫ S.w715223 s ≫ S.w606796 s ≫ S.emb := by rw [S.w310671 s]
    _ = (q ≫ S.w715223 s ≫ S.w606796 s) ≫ S.emb := by simp only [Category.assoc]
    _ = (p ≫ F.w099340) ≫ S.emb := by rw [hcomm]
    _ = p ≫ (F.w099340 ≫ S.emb) := Category.assoc _ _ _
    _ = p ≫ (S'.emb ≫ F.w664440) := by rw [F.w925206.w]
    _ = (p ≫ S'.emb) ≫ F.w664440 := (Category.assoc _ _ _).symm

private theorem w827555 {P : Scheme.{u}}
    (f : P ⟶ ⊥_ Scheme.{u}) : IsEmpty ↥P :=
  Function.isEmpty f.base

private theorem w485695 (T : w534533 k Y w864074)
    (hT : T.w336351) (i : ℕ) :
    T.w544304 hT (i + 1) =
      coprod.desc (T.w544304 hT i) (T.w715223 i ≫ T.w606796 i) := by
  have hl : T.w768930 i ≫ T.w544304 hT (i + 1) = T.w544304 hT i := by
    refine T.w322912 i ?_
    intro s hs
    calc T.w478268 s i hs ≫ T.w768930 i ≫ T.w544304 hT (i + 1)
        = (T.w478268 s i hs ≫ T.w768930 i) ≫ T.w544304 hT (i + 1) :=
          (Category.assoc _ _ _).symm
      _ = T.w478268 s (i + 1) (Nat.lt_succ_of_lt hs) ≫ T.w544304 hT (i + 1) := by
          rw [T.w832621 s i hs]
      _ = T.w715223 s ≫ T.w606796 s :=
          T.w443618 hT s (i + 1) (Nat.lt_succ_of_lt hs)
      _ = T.w478268 s i hs ≫ T.w544304 hT i :=
          (T.w443618 hT s i hs).symm
  have hr : T.w391911 i ≫ T.w544304 hT (i + 1) = T.w715223 i ≫ T.w606796 i := by
    calc T.w391911 i ≫ T.w544304 hT (i + 1)
        = T.w478268 i (i + 1) (Nat.lt_succ_self i) ≫ T.w544304 hT (i + 1) := by
          rw [T.w833599 i]
      _ = T.w715223 i ≫ T.w606796 i :=
          T.w443618 hT i (i + 1) (Nat.lt_succ_self i)
  refine T.w873324 i ?_ ?_
  · exact hl.trans (coprod.inl_desc _ _).symm
  · exact hr.trans (coprod.inr_desc _ _).symm

private theorem w044431 (F : w367756 S S')
    (h : S.w336351) :
    ∀ (i : ℕ), (∀ s, s < i → s < S.v725453) →
      (∀ s, s < i → ∀ j, j < S'.v725453 → F.reindex j ≠ s) →
      ∀ (P : Scheme.{u}) (q : P ⟶ S.w150375 i) (p : P ⟶ Y'),
        q ≫ S.w544304 h i = p ≫ F.w099340 → IsEmpty ↥P := by
  intro i
  induction i with
  | zero =>
      intro _ _ P q _ _
      exact w827555 q
  | succ n ih =>
      intro hlt w585681 P q p hcomm
      have h1 : IsPullback (initial.to (S.w150375 n)) (initial.to Y')
          (S.w544304 h n) F.w099340 :=
        w138358 (S.w544304 h n) F.w099340
          (fun Q a b hab =>
            ih (fun s hs => hlt s (Nat.lt_succ_of_lt hs))
              (fun s hs => w585681 s (Nat.lt_succ_of_lt hs)) Q a b hab)
      have h2 : IsPullback (initial.to (S.w461403 n)) (initial.to Y')
          (S.w715223 n ≫ S.w606796 n) F.w099340 :=
        w138358 (S.w715223 n ≫ S.w606796 n) F.w099340
          (fun Q c d hcd =>
            F.w302954 n (hlt n (Nat.lt_succ_self n))
              (w585681 n (Nat.lt_succ_self n)) Q c d hcd)
      have h3 := w025286 (initial.to (S.w150375 n))
        (initial.to (S.w461403 n)) (initial.to Y') (initial.to Y')
        (S.w544304 h n) (S.w715223 n ≫ S.w606796 n) F.w099340 h1 h2
      have hcomm' : q ≫ coprod.desc (S.w544304 h n) (S.w715223 n ≫ S.w606796 n)
          = p ≫ F.w099340 :=
        (congrArg (fun t : S.w150375 (n + 1) ⟶ Y => q ≫ t)
          (w485695 S h n)).symm.trans hcomm
      exact w827555
        (h3.lift q p hcomm' ≫ coprod.desc (𝟙 (⊥_ Scheme.{u})) (𝟙 (⊥_ Scheme.{u})))

theorem w271557 (F : w367756 S S') (h : S.w336351)
    (i : ℕ) (hlt : ∀ s, s < i → s < S.v725453)
    (w585681 : ∀ s, s < i → ∀ j, j < S'.v725453 → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.w150375 i) (p : P ⟶ Y')
    (hcomm : q ≫ S.w544304 h i = p ≫ F.w099340) : IsEmpty ↥P :=
  w044431 F h i hlt w585681 P q p hcomm

theorem w747499 (F : w367756 S S') (h : S.w336351)
    {a b : ℕ} (hab : a ≤ b) (hlt : ∀ s, a ≤ s → s < b → s < S.v725453)
    (w585681 : ∀ s, a ≤ s → s < b → ∀ j, j < S'.v725453 → F.reindex j ≠ s) {P : Scheme.{u}}
    (q : P ⟶ S.w150375 a) (p : P ⟶ Y')
    (hsq : IsPullback q p (S.w544304 h a) F.w099340) :
    IsPullback (q ≫ S.w480309 hab) p (S.w544304 h b) F.w099340 := by
  have main : ∀ (c : ℕ) (hac : a ≤ c),
      (∀ s, a ≤ s → s < c → s < S.v725453) →
      (∀ s, a ≤ s → s < c → ∀ j, j < S'.v725453 → F.reindex j ≠ s) →
      IsPullback (q ≫ S.w480309 hac) p (S.w544304 h c) F.w099340 := by
    intro c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ _
        have w547274 : S.w480309 (Nat.le_refl a) = 𝟙 (S.w150375 a) := S.w741074 a
        have w125787 : IsPullback (q ≫ S.w480309 (Nat.le_refl a)) p
            (S.w544304 h a) F.w099340 := by
          rw [w547274, Category.comp_id]
          exact hsq
        exact w125787
    | succ c hac ih =>
        intro w242314 w255411
        have ih' := ih (fun s h1 h2 => w242314 s h1 (Nat.lt_succ_of_lt h2))
          (fun s h1 h2 => w255411 s h1 (Nat.lt_succ_of_lt h2))
        have hc : c < S.v725453 := w242314 c hac (Nat.lt_succ_self c)
        have hsk : ∀ j, j < S'.v725453 → F.reindex j ≠ c := w255411 c hac (Nat.lt_succ_self c)
        have hF : ∀ (Q : Scheme.{u}) (cc : Q ⟶ S.w461403 c) (d : Q ⟶ Y'),
            cc ≫ S.w715223 c ≫ S.w606796 c = d ≫ F.w099340 → IsEmpty Q :=
          fun Q cc d hcomm => F.w302954 c hc hsk Q cc d hcomm
        have hinl : S.w768930 c ≫ S.w544304 h (c + 1) = S.w544304 h c := by
          show S.w768930 c ≫ (coprod.inr : S.w150375 (c + 1) ⟶ S.w755321 (c + 1)) ≫
              (S.w344573 h).w011900 (c + 1) = S.w544304 h c
          rw [w129261.w877406, w542214]
          exact S.w894464 c ((S.w344573 h).w011900 c)
        have hinr : S.w391911 c ≫ S.w544304 h (c + 1) =
            S.w715223 c ≫ S.w606796 c := by
          have w036682 := S.w443618 h c (c + 1) (Nat.lt_succ_self c)
          rw [S.w833599 c] at w036682
          exact w036682
        have hdesc : (coprod.desc (S.w544304 h c) (S.w715223 c ≫ S.w606796 c) :
            S.w150375 c ⨿ S.w461403 c ⟶ Y) = S.w544304 h (c + 1) := by
          apply coprod.hom_ext
          · rw [coprod.inl_desc]
            exact hinl.symm
          · rw [coprod.inr_desc]
            exact hinr.symm
        have w593734 : IsPullback ((q ≫ S.w480309 hac) ≫ S.w768930 c) p
            (S.w544304 h (c + 1)) F.w099340 := by
          have w446696 := w604259 (q ≫ S.w480309 hac) p
            (S.w544304 h c) F.w099340 (S.w715223 c ≫ S.w606796 c) ih' hF
          rw [hdesc] at w446696
          exact w446696
        have w974735 : S.w480309 (Nat.le_succ_of_le hac) = S.w480309 hac ≫ S.w768930 c :=
          S.w465338 hac
        have final : IsPullback (q ≫ S.w480309 (Nat.le_succ_of_le hac)) p
            (S.w544304 h (c + 1)) F.w099340 := by
          rw [w974735, ← Category.assoc]
          exact w593734
        exact final
  exact main b hab hlt w585681

theorem w928940 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.v725453) :
    IsPullback (F.w279631 j hj) (S'.w715223 j ≫ S'.w606796 j)
      (S.w715223 (F.reindex j) ≫ S.w606796 (F.reindex j)) F.w099340 :=
  (F.w560132 j hj).paste_vert (F.w518000 j hj.le)

def w890011 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ), j ≤ S'.v725453 → (S'.w150375 j ⟶ S.w150375 (F.reindex j))
  | 0, _ => eqToHom S'.w936201 ≫ initial.to (S.w150375 (F.reindex 0))
  | (j + 1), hj =>
      eqToHom (S'.w942475 j) ≫
        coprod.desc
          (w890011 F j (Nat.le_of_succ_le hj) ≫ S.w480309 (F.w482135 j hj))
          (F.w279631 j (by omega) ≫
            S.w478268 (F.reindex j) (F.reindex (j + 1)) (F.w220693 j hj))

private theorem w005628 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.v725453) :
    F.w890011 (n + 1) hj =
      coprod.desc
        (F.w890011 n (Nat.le_of_succ_le hj) ≫ S.w480309 (F.w482135 n hj))
        (F.w279631 n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
          S.w478268 (F.reindex n) (F.reindex (n + 1)) (F.w220693 n hj)) := by
  have h0 : F.w890011 (n + 1) hj =
      eqToHom (S'.w942475 n) ≫
        coprod.desc
          (F.w890011 n (Nat.le_of_succ_le hj) ≫ S.w480309 (F.w482135 n hj))
          (F.w279631 n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
            S.w478268 (F.reindex n) (F.reindex (n + 1)) (F.w220693 n hj)) := rfl
  have w759487 : eqToHom (S'.w942475 n) = 𝟙 (S'.w150375 (n + 1)) := eqToHom_refl _ _
  rw [h0, w759487]
  exact Category.id_comp _

private theorem w649521 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.v725453) :
    S'.w768930 n ≫ F.w890011 (n + 1) hj =
      F.w890011 n (Nat.le_of_succ_le hj) ≫ S.w480309 (F.w482135 n hj) := by
  rw [w005628 F n hj]
  exact coprod.inl_desc _ _

private theorem w913163 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.v725453) :
    S'.w391911 n ≫ F.w890011 (n + 1) hj =
      F.w279631 n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
        S.w478268 (F.reindex n) (F.reindex (n + 1)) (F.w220693 n hj) := by
  rw [w005628 F n hj]
  exact coprod.inr_desc _ _

private theorem w485578 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ) (hj : j ≤ S'.v725453) (s : ℕ) (hs : s < j),
      S'.w478268 s j hs ≫ F.w890011 j hj =
        F.w279631 s (lt_of_lt_of_le hs hj) ≫
          S.w478268 (F.reindex s) (F.reindex j) (F.w487469 hs hj) := by
  intro j
  induction j with
  | zero =>
      intro hj s hs
      exact absurd hs (Nat.not_lt_zero s)
  | succ n ih =>
      intro hj s hs
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · rw [S'.w832621 s n hlt, Category.assoc,
          w649521 F n hj, ← Category.assoc,
          ih (Nat.le_of_succ_le hj) s hlt, Category.assoc, S.w304156]
      · subst heq
        rw [S'.w833599 s, w913163 F s hj]

theorem w058754 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.v725453)
    (s : ℕ) (hs : s < j) :
    S'.w478268 s j hs ≫ F.w890011 j hj =
      F.w279631 s (lt_of_lt_of_le hs hj) ≫
        S.w478268 (F.reindex s) (F.reindex j) (F.w487469 hs hj) :=
  w485578 F j hj s hs

private theorem w645216 (T : w534533 k Y w864074) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inl : T.w150375 c ⟶ T.w150375 c ⨿ T.w461403 c) ≫ T.w480309 hcb =
      T.w480309 (Nat.le_of_succ_le hcb) := by
  refine T.w322912 c (fun s hs => ?_)
  have h1 := T.w840856 s c b hs hcb
  have h2 := T.w304156 hs (Nat.le_of_succ_le hcb)
  exact h1.trans h2.symm

private theorem w415651 (T : w534533 k Y w864074) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inr : T.w461403 c ⟶ T.w150375 c ⨿ T.w461403 c) ≫ T.w480309 hcb =
      T.w478268 c b hcb :=
  T.w072043 c b hcb

private theorem w154013 {P X Z W : Scheme.{u}} {f f' : P ⟶ X} {g : P ⟶ Z}
    {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hp : IsPullback f' g q u) : IsPullback f g q u := by
  subst hf
  exact hp

private theorem w288657 {P X Z W : Scheme.{u}} {f f' : P ⟶ X}
    {g g' : P ⟶ Z} {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hg : g = g')
    (hp : IsPullback f' g' q u) : IsPullback f g q u := by
  subst hf
  subst hg
  exact hp

private theorem w071691 {P X Z W : Scheme.{u}} {f : P ⟶ X} {g g' : P ⟶ Z}
    {q q' : X ⟶ W} {u : Z ⟶ W} (hg : g = g') (hq : q = q')
    (hp : IsPullback f g' q' u) : IsPullback f g q u := by
  subst hg
  subst hq
  exact hp

theorem w984009 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.w336351) (h' : S'.w336351) (j : ℕ) (hj : j ≤ S'.v725453) :
    IsPullback (F.w890011 j hj) (S'.w544304 h' j)
      (S.w544304 h (F.reindex j)) F.w099340 := by
  have main : ∀ (m : ℕ) (hm : m ≤ S'.v725453),
      IsPullback (F.w890011 m hm) (S'.w544304 h' m)
        (S.w544304 h (F.reindex m)) F.w099340 := by
    intro m
    induction m with
    | zero =>
        intro hm
        have hI : IsInitial (S'.w150375 0) := initialIsInitial
        have hlen : F.reindex 0 ≤ S.v725453 := F.w187265 (Nat.zero_le S'.v725453)
        have hempty : ∀ (P : Scheme.{u}) (a : P ⟶ S.w150375 (F.reindex 0)) (b : P ⟶ Y'),
            a ≫ S.w544304 h (F.reindex 0) = b ≫ F.w099340 → IsEmpty ↥P := by
          intro P a b hcomm
          exact F.w271557 h (F.reindex 0)
            (fun s hs => lt_of_lt_of_le hs hlen)
            (fun s hs j' hj' => F.w937593 s hs j' hj') P a b hcomm
        have hpb :=
          w138358 (S.w544304 h (F.reindex 0)) F.w099340 hempty
        have e1 : F.w890011 0 hm = initial.to (S.w150375 (F.reindex 0)) :=
          hI.hom_ext _ _
        have e2 : S'.w544304 h' 0 = initial.to Y' := hI.hom_ext _ _
        exact w288657 e1 e2 hpb
    | succ n ih =>
        intro hm
        have hn : n ≤ S'.v725453 := Nat.le_of_succ_le hm
        have hnlt : n < S'.v725453 := hm
        have hab : F.reindex n + 1 ≤ F.reindex (n + 1) := F.w605512 n hnlt
        have hlen : F.reindex (n + 1) ≤ S.v725453 := F.w187265 hm
        have hcop := w025286 (F.w890011 n hn)
          (F.w279631 n hnlt) (S'.w544304 h' n) (S'.w715223 n ≫ S'.w606796 n)
          (S.w544304 h (F.reindex n))
          (S.w715223 (F.reindex n) ≫ S.w606796 (F.reindex n)) F.w099340 (ih hn)
          (F.w928940 n hnlt)
        have w947363 : IsPullback
            (coprod.map (F.w890011 n hn) (F.w279631 n hnlt))
            (S'.w544304 h' (n + 1)) (S.w544304 h (F.reindex n + 1)) F.w099340 :=
          w071691 (w485695 S' h' n)
            (w485695 S h (F.reindex n)) hcop
        have w424931 := F.w747499 h hab
          (fun s _ w344415 => lt_of_lt_of_le w344415 hlen)
          (fun s hs1 w344415 j' hj' => F.w107766 n hnlt s (by omega) w344415 j' hj')
          (coprod.map (F.w890011 n hn) (F.w279631 n hnlt))
          (S'.w544304 h' (n + 1)) w947363
        have hE : F.w890011 (n + 1) hm =
            coprod.map (F.w890011 n hn) (F.w279631 n hnlt) ≫
              S.w480309 hab := by
          refine S'.w873324 n ?_ ?_
          · exact (w649521 F n hm).trans
              ((coprod.inl_map_assoc (F.w890011 n hn)
                  (F.w279631 n hnlt) (S.w480309 hab)).trans
                (congrArg
                  (fun t : (S.w150375 (F.reindex n) ⟶ S.w150375 (F.reindex (n + 1))) =>
                    F.w890011 n hn ≫ t)
                  (w645216 S hab))).symm
          · exact (w913163 F n hm).trans
              ((coprod.inr_map_assoc (F.w890011 n hn)
                  (F.w279631 n hnlt) (S.w480309 hab)).trans
                (congrArg
                  (fun t : (S.w461403 (F.reindex n) ⟶ S.w150375 (F.reindex (n + 1))) =>
                    F.w279631 n hnlt ≫ t)
                  (w415651 S hab))).symm
        exact w154013 hE w424931
  exact main j hj

def w361944 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.v725453) :
    S'.w755321 j ⟶ S.w755321 (F.reindex j) :=
  coprod.map (F.w012863 j hj) (F.w890011 j hj)

theorem w910515 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.v725453) :
    F.w361944 j hj = coprod.map (F.w012863 j hj) (F.w890011 j hj) := rfl

theorem w575846 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.v725453) :
    (coprod.inl : S'.w917469 j ⟶ S'.w755321 j) ≫ F.w361944 j hj =
      F.w012863 j hj ≫
        (coprod.inl : S.w917469 (F.reindex j) ⟶ S.w755321 (F.reindex j)) := by
  simp [w367756.w361944]

theorem w369097 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.v725453)
    (s : ℕ) (hs : s < j) :
    S'.w478268 s j hs ≫ (coprod.inr : S'.w150375 j ⟶ S'.w755321 j) ≫
        F.w361944 j hj =
      F.w279631 s (lt_of_lt_of_le hs hj) ≫
        S.w478268 (F.reindex s) (F.reindex j) (F.w487469 hs hj) ≫
          (coprod.inr : S.w150375 (F.reindex j) ⟶ S.w755321 (F.reindex j)) := by
  rw [F.w910515 j hj, coprod.inr_map, ← Category.assoc,
    F.w058754 j hj s hs, Category.assoc]

theorem w830301 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.w336351) (h' : S'.w336351)
    (j : ℕ) (hj : j ≤ S'.v725453) : AlgebraicGeometry.Flat (F.w361944 j hj) := by
  have hsq := w025286 (F.w012863 j hj) (F.w890011 j hj)
    (S'.w606796 j) (S'.w544304 h' j) (S.w606796 (F.reindex j))
    (S.w544304 h (F.reindex j)) F.w099340 (F.w518000 j hj)
    (F.w984009 h h' j hj)
  have w947021 : AlgebraicGeometry.Flat F.w099340 := F.w888889
  rw [F.w910515 j hj]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip w947021

theorem w410723 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.w336351) (h' : S'.w336351)
    (j : ℕ) (hj : j ≤ S'.v725453) :
    IsPullback (F.w361944 j hj) ((S'.w344573 h').w011900 j)
      ((S.w344573 h).w011900 (F.reindex j)) F.w099340 := by
  have key := w025286 (F.w012863 j hj)
    (F.w890011 j hj) (S'.w606796 j) (S'.w544304 h' j)
    (S.w606796 (F.reindex j)) (S.w544304 h (F.reindex j)) F.w099340
    (F.w518000 j hj) (F.w984009 h h' j hj)
  rw [S'.w605980 h' j, S.w605980 h (F.reindex j)] at key
  rw [F.w910515 j hj]
  exact key

end w367756

end w947660

end
