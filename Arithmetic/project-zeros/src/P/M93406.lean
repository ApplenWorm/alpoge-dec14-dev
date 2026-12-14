module
public import P.M91773
public import P.M19577

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w421636
open v747052 v747052.Sub v556251
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.tov747052.Sub ι}
    {n : T.tov747052.Sub Unit}

theorem w131284 (X : T.tov747052.Sub ι) : T.v498322 X X = 0 := sub_self _

theorem w969105 (h : X ≤ Y) : T.v498322 X Y = -(T.rel Y X).toReal := by
  simp [v556251.v498322, T.w644840 h]

theorem w012649 (h : Y ≤ X) : T.v498322 X Y = (T.rel X Y).toReal := by
  simp [v556251.v498322, T.w644840 h]

theorem w800380 (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.v498322 X S ≤ T.v498322 Y S := by
  rw [v556251.v498322, v556251.v498322]
  linarith [ENNReal.toReal_mono hY (T.w473026 h S),
    ENNReal.toReal_mono hX (T.w895721 S h)]

theorem w008576 {Z : T.tov747052.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠
    ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.w668624 X Y Z)

theorem w306537 (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
    w008576 (w731342 hX) (T.fin Y hY).2

theorem w691356 : T.o ∈ T.L Unit := by simpa only [v556251.w972527] using T.w217317 Unit

theorem w445682 (S : T.tov747052.Sub ι) : 0 ≤ T.v857391 S := ENNReal.toReal_nonneg

theorem w325898 (hS' : T.v229830 S') (h : S ≤ S') : T.v857391 S ≤ T.v857391 S' :=
    ENNReal.toReal_mono (w306537 hS'.1 (w366062 1 (T.w217317 ι))) (T.w473026 h _)

theorem w722763 (hS : T.v229830 S) : T.v609327 S = S :=
    le_antisymm (w309285 hS.1 hS le_rfl) (w253585 hS.1 hS.2.1).2.1

theorem w116615 (hS : T.v229830 S) {r s : ℝ} (h : r ≤ s) : T.w857491 r S ⊓ T.w857491 s (T.o.pow ι) =
    T.w857491 s S := by
  rw [show s = r + (s - r) by ring, w571527 _ _ w909028, w571527 _ _ hS.1,
    ← hS.2.2 (s - r) (sub_nonneg.2 h), w328765 _ hS.1 (T.w647272 _ _ w909028)]

theorem w573081 (hS : T.v229830 S) (r s : ℝ) :
    T.rel (T.w857491 r S) (T.w857491 s S) = ENNReal.ofReal ((s - r) * T.v857391 S) := by
  rcases le_total r s with h | h
  · have e := v556251.w530617 r hS.1 (T.w647272 (s - r) S hS.1)
    rw [← w571527 _ _ hS.1, show r + (s - r) = s by ring] at e
    rw [e, hS.w530617 (sub_nonneg.2 h)]
  · rw [T.w644840 (w884251 h hS.1), eq_comm, ENNReal.ofReal_eq_zero]
    nlinarith [w445682 S]

theorem w429051 (hS : T.v229830 S) (r : ℝ) : T.rel (T.w857491 r S) S = ENNReal.ofReal (-r * T.v857391 S) :=
    by
  simpa only [w033000 hS.1, zero_sub] using w573081 hS r 0

theorem w604326 (hS : T.v229830 S) (r : ℝ) : T.rel S (T.w857491 r S) = ENNReal.ofReal (r * T.v857391 S) :=
    by
  simpa only [w033000 hS.1, sub_zero] using w573081 hS 0 r

theorem w909941 (hS : T.v229830 S) (φ : ℝ) : T.v498322 (T.w857491 (-φ) S) S = φ * T.v857391 S := by
  rw [v556251.v498322, w429051 hS, w604326 hS, neg_neg, neg_mul, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

theorem w776086 {S'' : T.tov747052.Sub ι} (hS : T.v229830 S) (hS' : T.v229830 S') (hS'' : T.v229830 S'')
    (h : S ⊔ S' ≤ S'') :
    T.v857391 S + T.v857391 S' ≤ T.v857391 S'' + T.v857391 (S ⊓ S') := by
  have e := w679105 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [w722763 hS, w722763 hS', w722763 (hS.v467638 hS')] at e
  linarith [w325898 hS'' (w309285 ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem w137044 (t : Matrix κ ι ℤ) {B : T.tov747052.Sub κ} (hS : T.v229830 S)
    (hK : T.v229830 (S ⊓ v663963 t ⊥))
    (hB : T.v229830 B) (h : S.map t ≤ B) : T.v857391 S ≤ T.v857391 (S ⊓ v663963 t ⊥) + T.v857391 B := by
  have e := w539922 t hS.1 hS.2.1
  rw [w722763 hS, w722763 hK] at e
  linarith [w325898 hB (w309285 (T.w944867 t S hS.1) hB h)]

theorem w938445 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.w857491 φ S) (n.pow ι) ≠
    ∞ := w306537 (T.w647272 φ S hS.1) (v556251.w112326 hn)

theorem w247107 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.w857491 φ S) (n.pow ι ⊓ T.w857491 φ S) ≠ ∞ := by
  rw [inf_comm, T.w961613]
  exact w938445 hS hn φ

theorem w528258 (hS : T.v229830 S) {φ : ℝ} (h : X ≤ T.w857491 φ S) : T.rel X S ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [w429051 hS]) (T.w473026 h S)

theorem w935052 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel S (n.pow ι ⊓ T.w857491 φ S) ≠ ∞ :=
    w008576 (by simp [w604326 hS]) (w247107 hS hn φ)

theorem w103901 (hS : T.v229830 S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.v498322 (n.pow ι ⊓ T.w857491 (-φ) S) S =
    φ * T.v857391 S - (T.rel (T.w857491 (-φ) S) (n.pow ι)).toReal := by
  have hQP : n.pow ι ⊓ T.w857491 (-φ) S ≤ T.w857491 (-φ) S := inf_le_right
  rw [w927470 ((T.w644840 hQP).trans_ne ENNReal.zero_ne_top) (w247107 hS hn _)
      (w528258 hS le_rfl) ((w604326 hS _).trans_ne ENNReal.ofReal_ne_top),
    w969105 hQP, w909941 hS, inf_comm, T.w961613]
  ring

theorem w079056 (hS : T.v229830 S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.v498322 (n.pow ι ⊓ T.w857491 (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  have hP : T.w857491 (-φ) S ⊓ T.o.pow ι = S := by
    simpa only [w033000 w909028, w033000 hS.1] using w116615 hS (neg_nonpos.2 h)
  have e : T.rel (n.pow ι ⊓ T.w857491 (-φ) S) S = T.rel (n.pow ι ⊓ T.w857491 (-φ) S) (T.o.pow ι) :=
    T.v518576 (by rw [inf_assoc, inf_assoc, hP, inf_eq_right.2 (hP.symm.le.trans inf_le_left)])
  rw [v556251.v498322, e]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono (T.fin _ (v556251.w112326 hn)).1 (T.w473026 inf_le_left _))

theorem w705388 (hS : T.v229830 S) {φ ψ : ℝ} (h : n ≤ T.w857491 (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.w857491 (-ψ) S = n.pow ι ⊓ T.w857491 (-φ) S := by
  have hn' : n.pow ι ≤ T.w857491 (-φ) (T.o.pow ι) :=
    (v747052.Sub.v321964 h).trans_eq (w943659 _ (T.w455080 Unit w691356)).symm
  rw [← w116615 hS (neg_le_neg hψ), inf_comm (T.w857491 (-ψ) S), ← inf_assoc, inf_eq_left.2 hn']

theorem w488782 {φ : ℝ} (h : T.w857491 φ T.o ≤ T.w857491 (-φ) T.o) : 0 ≤ φ := by
  obtain ⟨ho, hr⟩ := w891229 (T := T) (ι := Unit)
  rw [v556251.w972527] at ho hr
  have e := w573081 ho φ (-φ)
  rw [T.w644840 h, hr, Fintype.card_unit, Nat.cast_one, mul_one, eq_comm,
    ENNReal.ofReal_eq_zero] at e
  linarith

theorem w947206 (hS : T.v229830 S) (hS' : T.v229830 S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.w857491 φ T.o ≤ n) : T.rel (T.w857491 (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.v857391 S' - T.v857391 S)) + T.rel (T.w857491 (-φ) S) (n.pow ι) := by
  have hn' : T.w857491 φ (T.o.pow ι) ≤ n.pow ι :=
    (w943659 _ (T.w455080 Unit w691356)).trans_le (v747052.Sub.v321964 hn)
  refine (T.w668624 _ (T.w857491 (-φ) S ⊔ n.pow ι) _).trans ?_
  rw [T.w899563]
  refine add_le_add_left ((T.w895721 _ (sup_le_sup_left hn' _)).trans ?_) _
  rw [T.w774946 (-φ) φ S hS.1, show φ - -φ = 2 * φ by ring,
    v556251.w530617 _ hS'.1 (T.w455080 ι (T.w830435 _ S hS.1))]
  simpa only [inf_eq_right.2 h, v556251.w247121] using hS'.w980270 hS (mul_nonneg zero_le_two hφ)

end w357961.w421636
