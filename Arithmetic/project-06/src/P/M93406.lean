module

public import P.M91773
public import P.M19577

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w421636
open v747052 v747052.Sub v556251
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.tov747052.Sub ι} {n : T.tov747052.Sub Unit}

theorem w131284 (X : T.tov747052.Sub ι) : T.v498322 X X = 0 := sub_self _

theorem w969105 (h : X ≤ Y) : T.v498322 X Y = -(T.rel Y X).toReal := by
  rw [v498322, T.w644840 h, ENNReal.toReal_zero, zero_sub]

theorem w012649 (h : Y ≤ X) : T.v498322 X Y = (T.rel X Y).toReal := by
  rw [v498322, T.w644840 h, ENNReal.toReal_zero, sub_zero]

theorem w800380 (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.v498322 X S ≤ T.v498322 Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.w473026 h S)) (ENNReal.toReal_mono hX (T.w895721 S h))

theorem w008576 {Z : T.tov747052.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.w668624 X Y Z)

theorem w306537 (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
  w008576 (w731342 hX) (T.fin Y hY).2

theorem w691356 : T.o ∈ T.L Unit := v747052.Sub.w972527 T.o ▸ T.w217317 Unit

theorem w445682 (S : T.tov747052.Sub ι) : 0 ≤ T.v857391 S := ENNReal.toReal_nonneg

theorem w325898 (hS' : T.v229830 S') (h : S ≤ S') : T.v857391 S ≤ T.v857391 S' :=
  ENNReal.toReal_mono (w306537 hS'.1 (w366062 1 (T.w217317 ι))) (T.w473026 h _)

theorem w722763 (hS : T.v229830 S) : T.v609327 S = S :=
  le_antisymm (w309285 hS.1 hS le_rfl) (w253585 hS.1 hS.2.1).2.1

theorem w116615 (hS : T.v229830 S) {r s : ℝ} (h : r ≤ s) : T.w857491 r S ⊓ T.w857491 s (T.o.pow ι) = T.w857491 s S := by
  have e : s = r + (s - r) := by ring
  rw [e, w571527 _ _ hS.1, w571527 _ _ w909028, ← w328765 r hS.1 (T.w647272 _ _ w909028), hS.2.2 _ (sub_nonneg.2 h)]

theorem w573081 (hS : T.v229830 S) (r s : ℝ) :
    T.rel (T.w857491 r S) (T.w857491 s S) = ENNReal.ofReal ((s - r) * T.v857391 S) := by
  rcases le_total r s with h | h
  · have e : s = r + (s - r) := by ring
    rw [← hS.w530617 (sub_nonneg.2 h), ← w530617 r hS.1 (T.w647272 _ _ hS.1), ← w571527 _ _ hS.1, ← e]
  · rw [T.w644840 (w884251 h hS.1), ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (w445682 S))]

theorem w429051 (hS : T.v229830 S) (r : ℝ) : T.rel (T.w857491 r S) S = ENNReal.ofReal (-r * T.v857391 S) := by
  simpa only [w033000 hS.1, zero_sub] using w573081 hS r 0

theorem w604326 (hS : T.v229830 S) (r : ℝ) : T.rel S (T.w857491 r S) = ENNReal.ofReal (r * T.v857391 S) := by
  simpa only [w033000 hS.1, sub_zero] using w573081 hS 0 r

theorem w909941 (hS : T.v229830 S) (φ : ℝ) : T.v498322 (T.w857491 (-φ) S) S = φ * T.v857391 S := by
  rw [v498322, w429051, w604326, neg_neg, neg_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  · exact max_zero_sub_max_neg_zero_eq_self _
  all_goals exact hS

theorem w776086 {S'' : T.tov747052.Sub ι} (hS : T.v229830 S) (hS' : T.v229830 S') (hS'' : T.v229830 S'') (h : S ⊔ S' ≤ S'') :
    T.v857391 S + T.v857391 S' ≤ T.v857391 S'' + T.v857391 (S ⊓ S') := by
  have e := w679105 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [w722763 hS, w722763 hS', w722763 (hS.v467638 hS')] at e
  linarith [w325898 hS'' (w309285 ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem w137044 (t : Matrix κ ι ℤ) {B : T.tov747052.Sub κ} (hS : T.v229830 S) (hK : T.v229830 (S ⊓ v663963 t ⊥))
    (hB : T.v229830 B) (h : S.map t ≤ B) : T.v857391 S ≤ T.v857391 (S ⊓ v663963 t ⊥) + T.v857391 B := by
  have e := w539922 t hS.1 hS.2.1
  rw [w722763 hS, w722763 hK] at e
  linarith [w325898 hB (w309285 (T.w944867 t S hS.1) hB h)]

theorem w938445 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.w857491 φ S) (n.pow ι) ≠ ∞ :=
  w306537 (T.w647272 φ S hS.1) (w112326 hn)

theorem w247107 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.w857491 φ S) (n.pow ι ⊓ T.w857491 φ S) ≠ ∞ := by
  rw [inf_comm, T.w961613]
  exact w938445 hS hn φ

theorem w528258 (hS : T.v229830 S) {φ : ℝ} (h : X ≤ T.w857491 φ S) : T.rel X S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.w473026 h S).trans (w429051 hS φ).le)

theorem w935052 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel S (n.pow ι ⊓ T.w857491 φ S) ≠ ∞ :=
  w008576 ((w604326 hS φ).trans_ne ENNReal.ofReal_ne_top) (w247107 hS hn φ)

theorem w103901 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.v498322 (n.pow ι ⊓ T.w857491 (-φ) S) S =
    φ * T.v857391 S - (T.rel (T.w857491 (-φ) S) (n.pow ι)).toReal := by
  rw [w927470 (S' := T.w857491 (-φ) S) ((T.w644840 inf_le_right).trans_ne ENNReal.zero_ne_top)
    (w247107 hS hn _) (w528258 hS le_rfl)
    ((w604326 hS _).trans_ne ENNReal.ofReal_ne_top), w909941 hS, w969105 inf_le_right, inf_comm, T.w961613]
  ring

theorem w079056 (hS : T.v229830 S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.v498322 (n.pow ι ⊓ T.w857491 (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (w112326 hn)).1 ?_)
  have e := w116615 hS (neg_nonpos.2 h)
  rw [w033000 w909028, w033000 hS.1] at e
  calc T.rel (n.pow ι ⊓ T.w857491 (-φ) S) S ≤ T.rel (n.pow ι ⊓ T.w857491 (-φ) S) (n.pow ι ⊓ T.w857491 (-φ) S ⊓ T.o.pow ι) :=
        T.w895721 _ ((inf_le_inf_right _ inf_le_right).trans e.le)
    _ ≤ T.rel (n.pow ι) (T.o.pow ι) := (T.w961613 _ _).trans_le (T.w473026 inf_le_left _)

theorem w705388 (hS : T.v229830 S) {φ ψ : ℝ} (h : n ≤ T.w857491 (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.w857491 (-ψ) S = n.pow ι ⊓ T.w857491 (-φ) S := by
  have hn : n.pow ι ≤ T.w857491 (-φ) (T.o.pow ι) := by
    rw [w943659 _ (T.w455080 _ w691356)]
    exact v321964 h
  rw [← w116615 hS (neg_le_neg hψ), ← inf_assoc, inf_right_comm, inf_eq_left.2 hn]

theorem w488782 {φ : ℝ} (h : T.w857491 φ T.o ≤ T.w857491 (-φ) T.o) : 0 ≤ φ := by
  have := (T.tow738040.w391940 Unit).monotone
    (show (⟨_, w366062 φ w691356⟩ : T.L Unit) ≤ ⟨_, w366062 (-φ) w691356⟩ from h)
  simp only [w823448 _ w691356, Fintype.card_unit, Nat.cast_one] at this
  linarith

theorem w947206 (hS : T.v229830 S) (hS' : T.v229830 S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.w857491 φ T.o ≤ n) : T.rel (T.w857491 (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.v857391 S' - T.v857391 S)) + T.rel (T.w857491 (-φ) S) (n.pow ι) := by
  have ho : T.w857491 φ (T.o.pow ι) ≤ n.pow ι := by
    rw [w943659 _ (T.w455080 _ w691356)]
    exact v321964 hn
  refine (T.w668624 _ (T.w857491 (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.w899563 _ _).le)
  have hw := hS'.w980270 hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, w247121, ← w530617 (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.w647272 _ _ w909028)),
    w268126 _ hS.1 (T.w647272 _ _ w909028), ← w571527 _ _ w909028, show -φ + 2 * φ = φ by ring] at hw
  exact (T.w895721 _ (sup_le_sup_left ho _)).trans hw

end w357961.w421636
