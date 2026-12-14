module
public import P.M11735

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace w194402
variable {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ} {w382319 : w823327 T ω f} {B : w490216 T ω f}

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w740236 (κ : Type) [Fintype κ] : w382319.J κ ((w382319.w619113 B).pow κ) = B.u κ := w382319.w568007 B κ

theorem w858180 (t : Matrix κ ι ℤ) (A : w382319.Q.tov747052.Sub ι) :
    w382319.J κ (A.map t) = (w382319.J ι A).map (v675756 ω (tov129527 t)) := w382319.w551462 t A

theorem w922445 (t : Matrix κ ι ℤ) (A : w382319.Q.tov747052.Sub κ) :
    w382319.J ι (A.v663963 t) = (w382319.J κ A).v663963 (v675756 ω (tov129527 t)) := w382319.w906941 t A

theorem w252371 {A : w382319.Q.tov747052.Sub κ} (hA : w382319.J κ A ∈ T.C (κ × D)) (r : ℝ) :
    w382319.J κ (w144581 w382319 r A) = T.w857491 r (w382319.J κ A) := by
  classical
  exact w382319.w112363 (w509531 hA (w382319.w899903 A) r)

theorem w335772 (t : Matrix κ ι ℤ) : B.u ι ≤ (B.u κ).v663963 (v675756 ω (tov129527 t)) :=
  v747052.Sub.w122697.1 (B.op (tov129527 t))

theorem w074544 : (⊥ : w382319.Q.tov747052.Sub κ) ∈ w176785 w382319 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [w382319.w002269]
  exacts [T.bot_mem' _, w490216.w962654 B]

theorem w870619 (t : Matrix κ ι ℤ) : ∀ S ∈ w176785 w382319 B ι, S.map t ∈ w176785 w382319 B κ := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [w858180]
  exacts [T.w944867 _ _ hS.1, w490216.w231743.v847465 B hS.2 (tov129527 t)]

theorem w603825 (t : Matrix κ ι ℤ) : ∀ S ∈ w176785 w382319 B ι, ∀ S' ∈ w176785 w382319 B κ, S ⊓ S'.v663963 t ∈ w176785 w382319 B ι := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [w382319.w654963, w922445]
  exacts [T.w088030 _ _ hS.1 _ hS'.1, w490216.w231743.mono B hS.2 inf_le_left]

theorem w864596 (hf : 0 < f) : ∀ A ∈ w164282 w382319 B κ,
    w382319.Q.rel A ((w382319.w619113 B).pow κ) ≠ ∞ ∧ w382319.Q.rel ((w382319.w619113 B).pow κ) A ≠ ∞ := by
  intro A hA
  rw [w382319.w142723 hf, w382319.w142723 hf, w740236]
  exact ⟨B.w270936 hA.1.2, hA.2⟩

theorem w763774 (t : Matrix κ ι ℤ) : ∀ A ∈ w164282 w382319 B ι, ∀ A' ∈ w164282 w382319 B κ, A ⊓ A'.v663963 t ∈ w164282 w382319 B ι := by
  intro A hA A' hA'
  refine ⟨w603825 t A hA.1 A' hA'.1, ?_⟩
  rw [w382319.w654963, w922445]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, ?_⟩) (w632762 _ _ _)
  exact ne_top_of_le_ne_top hA'.2 ((w610480 (w335772 t) _).trans (w924590.w623030 _ _ _ _))

theorem w991447 (t : Matrix κ ι ℤ) : ∀ A ∈ w164282 w382319 B ι, ∀ A' ∈ w164282 w382319 B κ, A.map t ⊔ A' ∈ w164282 w382319 B κ := by
  intro A hA A' hA'
  refine ⟨(w176785 w382319 B κ).sup_mem (w870619 t A hA.1) hA'.1, ?_⟩
  rw [w382319.w013170]
  exact ne_top_of_le_ne_top hA'.2 (w292405 _ le_sup_right)

theorem w051349 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ w164282 w382319 B ι, A.map t ∈ w164282 w382319 B κ) ∧ ∀ A ∈ w164282 w382319 B ι, A.v663963 s ∈ w164282 w382319 B κ := by
  refine ⟨fun A hA => ⟨w870619 t A hA.1, ?_⟩, fun A hA => ⟨?_, ?_⟩⟩
  · have hle : (w382319.w619113 B).pow κ ≤ ((w382319.w619113 B).pow ι).map t := by
      calc (w382319.w619113 B).pow κ = ((w382319.w619113 B).pow κ).map (t * s) := by rw [h, v747052.Sub.v117787]
        _ = (((w382319.w619113 B).pow κ).map s).map t := (v747052.Sub.v708928 _ _ _).symm
        _ ≤ ((w382319.w619113 B).pow ι).map t := v747052.Sub.v146988 _ (by
          rw [← (w382319.J ι).le_iff_le, w858180, w740236, w740236]
          exact B.op (tov129527 s))
    have h1 := w610480 ((w382319.J κ).monotone hle) (w382319.J κ (A.map t))
    rw [w740236, w858180, w858180, w740236] at h1
    rw [w858180]
    exact ne_top_of_le_ne_top hA.2 (h1.trans (w924590.w112482 _ _ _ _))
  · rw [w567967 h]
    exact w870619 t _ (w603825 _ A hA.1 ⊥ w074544)
  · rw [w922445]
    exact ne_top_of_le_ne_top hA.2 ((w610480 (w335772 s) _).trans (w924590.w623030 _ _ _ _))

theorem w149078 (κ : Type) [Fintype κ] : w164282 w382319 B κ ≤ w176785 w382319 B κ := fun _ hA => hA.1

theorem w882382 (t : ℝ) (ht : 0 ≤ t) : ∀ S ∈ w176785 w382319 B κ, w144581 w382319 t S ≤ S := by
  intro S hS
  rw [← (w382319.J κ).le_iff_le, w596045 hS]
  exact T.w181628 t ht _ hS.1

theorem w424426 (t φ : ℝ) : ∀ S ∈ w176785 w382319 B κ, w144581 w382319 t S ⊔ w144581 w382319 φ ((w382319.w619113 B).pow κ) =
    w144581 w382319 t (S ⊔ w144581 w382319 (φ - t) ((w382319.w619113 B).pow κ)) := by
  intro S hS
  have ho := w138793 (w382319 := w382319) (B := B) κ
  have hs : S ⊔ w144581 w382319 (φ - t) ((w382319.w619113 B).pow κ) ∈ w176785 w382319 B κ := (w176785 w382319 B κ).sup_mem hS (w808050 ho _)
  apply (w382319.J κ).injective
  rw [w382319.w013170, w596045 hS, w596045 ho, w596045 hs, w382319.w013170, w596045 ho, w740236,
    v556251.w268126 _ hS.1 (T.w647272 _ _ B.w206807), ← v556251.w571527 _ _ B.w206807, add_sub_cancel]

theorem w170497 (φ : ℝ) : ∀ S ∈ w176785 w382319 B κ, S ⊔ w144581 w382319 φ ((w382319.w619113 B).pow κ) ∈ w164282 w382319 B κ := by
  intro S hS
  refine ⟨(w176785 w382319 B κ).sup_mem hS (w808050 (w138793 κ) _), ?_⟩
  rw [w382319.w013170, w838581]
  exact ne_top_of_le_ne_top (w894706 φ) (w292405 _ le_sup_right)

theorem w386994 (r : ℝ) {A A' : w382319.Q.tov747052.Sub κ} (hA : A ∈ w176785 w382319 B κ) (hA' : A' ∈ w176785 w382319 B κ) :
    w144581 w382319 r (A ⊔ A') = w144581 w382319 r A ⊔ w144581 w382319 r A' := by
  apply (w382319.J κ).injective
  rw [w596045 ((w176785 w382319 B κ).sup_mem hA hA'), w382319.w013170, w382319.w013170, w596045 hA, w596045 hA', v556251.w268126 _ hA.1 hA'.1]

theorem w533873 (r : ℝ) (t : Matrix κ ι ℤ) {A : w382319.Q.tov747052.Sub ι} (hA : A ∈ w176785 w382319 B ι) :
    w144581 w382319 r (A.map t) = (w144581 w382319 r A).map t := by
  apply (w382319.J κ).injective
  rw [w596045 (w870619 t A hA), w858180, w858180, w596045 hA, v556251.w956639 _ _ hA.1]

theorem w553331 (r : ℝ) (t : Matrix κ ι ℤ) {A : w382319.Q.tov747052.Sub ι} (hA : A ∈ w176785 w382319 B ι)
    {A' : w382319.Q.tov747052.Sub κ} (hA' : A' ∈ w176785 w382319 B κ) :
    w144581 w382319 r (A ⊓ A'.v663963 t) = w144581 w382319 r A ⊓ (w144581 w382319 r A').v663963 t := by
  apply (w382319.J ι).injective
  rw [w596045 (w603825 t A hA A' hA'), w382319.w654963, w382319.w654963, w922445, w922445, w596045 hA, w596045 hA',
    v556251.w333525 _ _ hA.1 hA'.1]

theorem w745177 (r : ℝ) : w144581 w382319 r (⊥ : w382319.Q.tov747052.Sub κ) = ⊥ := by
  apply (w382319.J κ).injective
  rw [w252371 (by rw [w382319.w002269]; exact T.bot_mem' _), w382319.w002269, v556251.w831405]

theorem w777125 [DecidableEq ι] [DecidableEq κ] (r : ℝ) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : t * s = 1) {A : w382319.Q.tov747052.Sub ι} (hA : A ∈ w176785 w382319 B ι) :
    w144581 w382319 r (A.v663963 s) = (w144581 w382319 r A).v663963 s := by
  rw [w567967 h, w567967 h, w533873 r t (w603825 _ A hA ⊥ w074544),
    w553331 r _ hA w074544, w745177]

theorem w386413 (r : ℝ) {A : w382319.Q.tov747052.Sub ι} (hA : A ∈ w176785 w382319 B ι) {A' : w382319.Q.tov747052.Sub κ}
    (hA' : A' ∈ w176785 w382319 B κ) : w144581 w382319 r (A.w530411 A') = (w144581 w382319 r A).w530411 (w144581 w382319 r A') := by
  classical
  have hC : w382319.J (ι ⊕ κ) (A.w530411 A') ∈ T.C ((ι ⊕ κ) × D) := by
    rw [w382319.w782324]
    exact T.w944867 _ _ (T.w576429 _ hA.1 _ hA'.1)
  apply (w382319.J (ι ⊕ κ)).injective
  rw [w252371 hC, w382319.w782324, w382319.w782324, w596045 hA, w596045 hA',
    v556251.w956639 _ _ (T.w576429 _ hA.1 _ hA'.1), v556251.w309448 _ hA.1 hA'.1]

theorem w608570 (s t : ℝ) (κ : Type) [Fintype κ] (A : w164282 w382319 B κ) :
    w211715 w382319 B (s + t) κ A = w211715 w382319 B s κ (w211715 w382319 B t κ A) := by
  apply Subtype.ext
  rw [w399310, w399310, w399310, neg_add, w335906 _ _ A.2.1]

theorem w896403 (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (A A' : w164282 w382319 B κ) :
    w382319.Q.rel (w211715 w382319 B s κ A).1 (w211715 w382319 B s κ A').1 = w382319.Q.rel A.1 A'.1 := by
  rw [w399310, w399310, w382319.v557380 hf, w382319.v557380 hf, w596045 A.2.1, w596045 A'.2.1,
    v556251.w530617 _ A.2.1.1 A'.2.1.1]

theorem w704433 (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (hs : 0 ≤ s) :
    (w382319.w619113 B).pow κ ≤ (w211715 w382319 B s κ ⟨_, w618873 κ⟩).1 ∧
    w382319.Q.rel (w211715 w382319 B s κ ⟨_, w618873 κ⟩).1 ((w382319.w619113 B).pow κ) = ENNReal.ofReal (s * Fintype.card κ) := by
  rw [w399310]
  have hm : T.w857491 (-s) (B.u κ) ∈ T.C (κ × D) := T.w647272 _ _ B.w206807
  have e : B.u κ = T.w857491 s (T.w857491 (-s) (B.u κ)) := by
    rw [← v556251.w571527 _ _ B.w206807, add_neg_cancel, v556251.w033000 B.w206807]
  refine ⟨?_, ?_⟩
  · rw [← (w382319.J κ).le_iff_le, w838581, w740236]
    calc B.u κ = T.w857491 s (T.w857491 (-s) (B.u κ)) := e
      _ ≤ T.w857491 (-s) (B.u κ) := T.w181628 s hs _ hm
  · rw [w382319.v557380 hf, w838581, w740236]
    have e2 : T.rel (T.w857491 (-s) (B.u κ)) (B.u κ) = T.rel (B.u κ) (T.w857491 s (B.u κ)) := by
      rw [← v556251.w530617 s hm B.w206807, ← e]
    rw [e2, (B.pure κ).w530617 hs, B.rk]
    have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    rw [show s * ((f : ℝ) * (Fintype.card κ : ℝ)) = (f : ℝ) * (s * Fintype.card κ) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

end w194402

end w883580.Field
