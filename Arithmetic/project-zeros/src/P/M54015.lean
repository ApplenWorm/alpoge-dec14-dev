module
public import P.M33264
public import P.M18674
public import P.M79826
import P.M38715
import P.M56139
import P.M80787
import P.M19577

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431.w844355

open w357961 w920300.w196431 w920300.w196431.v556251

section w633124

variable {L : Type*} [Lattice L] [w529494 L]

theorem w997133 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ w529494.shift s a) :
    Monotone fun r : ℝ => w529494.shift r a := by
  intro r r' hr
  show w529494.shift r a ≤ w529494.shift r' a
  have e : w529494.shift r' a = w529494.shift r (w529494.shift (r' - r) a) := by
    rw [← w529494.shift_add, show r + (r' - r) = r' by ring]
  rw [e]
  exact (w529494.shift r).monotone (ha _ (sub_nonneg.2 hr))

theorem w293037 {p b c : L} {E : ℝ} (hb : ∀ s, 0 ≤ s → b ≤ w529494.shift s b)
    (hcb : c ≤ w529494.shift E b)
    (hi : IntegrableOn (fun r => w919496.rel (w529494.shift E p) (w529494.shift r c)) (Set.Ioi 0)) :
    IntegrableOn (fun r => w919496.rel p (w529494.shift r b)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => w919496.rel p (w529494.shift r b) :=
      fun r r' hr => w919496.w895721 p (w997133 hb hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (w919496.w858848 _ _)]
    calc w919496.rel p (w529494.shift r b)
        = w919496.rel (w529494.shift E p) (w529494.shift E (w529494.shift r b)) :=
          (w529494.w413175 E _ _).symm
      _ ≤ w919496.rel (w529494.shift E p) (w529494.shift r c) := by
          refine w919496.w895721 _ ?_
          rw [w529494.w600119]
          exact (w529494.shift r).monotone hcb

theorem w513954 {p b c : L} {E : ℝ} (hp : ∀ s, 0 ≤ s → p ≤ w529494.shift s p)
    (hbc : b ≤ w529494.shift E c)
    (hi : IntegrableOn (fun r => w919496.rel c (w529494.shift r (w529494.shift (-E) p))) (Set.Ioi 0)) :
    IntegrableOn (fun r => w919496.rel b (w529494.shift r p)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => w919496.rel b (w529494.shift r p) :=
      fun r r' hr => w919496.w895721 b (w997133 hp hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (w919496.w858848 _ _)]
    calc w919496.rel b (w529494.shift r p) ≤ w919496.rel (w529494.shift E c) (w529494.shift r p) :=
          w919496.w473026 hbc _
      _ = w919496.rel (w529494.shift (-E) (w529494.shift E c)) (w529494.shift (-E) (w529494.shift r p)) :=
          (w529494.w413175 (-E) _ _).symm
      _ = w919496.rel c (w529494.shift r (w529494.shift (-E) p)) := by
          rw [w529494.w581254, w529494.w600119]

end w633124

variable {T : v556251} {Λ : T.Sub Unit}

theorem w909028 : T.o ∈ T.C Unit := by
  have h := T.w455080 Unit (T.w217317 Unit)
  rwa [w357961.v556251.w972527] at h

theorem w610200 (E : ℝ) (A : T.L Unit) : (T.shift E Unit A).1 = T.w857491 (-E) A.1 := by
  rw [T.w056433 (-E) A, neg_neg]

theorem w976766 (h : v696127 T Λ) (a b : T.L Unit) :
    w919496.rel (L := ↥((T.w340776 Λ h).L Unit)) a b = w919496.rel a b := by
  have e1 := w738040.w903916 (N := (T.w340776 Λ h).tow738040) (ι := Unit) a b
  have e2 := w738040.w903916 (N := T.tow738040) (ι := Unit) a b
  exact (ENNReal.ofReal_eq_ofReal_iff (w919496.w858848 _ _) (w919496.w858848 _ _)).mp (e1.symm.trans e2)

theorem w485579 (h : v696127 T Λ) (r : ℝ) (b : T.L Unit) :
    w529494.shift (L := ↥(T.L Unit)) r b = w529494.shift (L := ↥((T.w340776 Λ h).L Unit)) r b :=
  (@id (w529494.shift (L := ↥(T.L Unit)) r b = T.shift r Unit b) rfl).trans
    (@id (w529494.shift (L := ↥((T.w340776 Λ h).L Unit)) r b = T.shift r Unit b) rfl).symm

theorem w103201 (h : v696127 T Λ) (a b : T.L Unit) (r : ℝ) :
    w919496.rel (L := ↥(T.L Unit)) a (w529494.shift (L := ↥(T.L Unit)) r b) =
      w919496.rel (L := ↥((T.w340776 Λ h).L Unit)) a (w529494.shift (L := ↥((T.w340776 Λ h).L Unit)) r b) :=
  (congrArg (w919496.rel (L := ↥(T.L Unit)) a) (w485579 h r b)).trans
    (w976766 h a (w529494.shift (L := ↥((T.w340776 Λ h).L Unit)) r b)).symm

theorem w071048 (h : v696127 T Λ) {E : ℝ} (hb : T.v992012 Λ E) :
    (⟨Λ.pow Unit, w112326 h Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨T.o.pow Unit, T.w217317 Unit⟩ := by
  show Λ.pow Unit ≤ (T.shift E Unit ⟨T.o.pow Unit, T.w217317 Unit⟩).1
  rw [w610200]
  show Λ.pow Unit ≤ T.w857491 (-E) (T.o.pow Unit)
  rw [w357961.v556251.w972527, w357961.v556251.w972527]
  exact hb.2

theorem w991638 (h : v696127 T Λ) {E : ℝ} (hb : T.v992012 Λ E) :
    (⟨T.o.pow Unit, T.w217317 Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨Λ.pow Unit, w112326 h Unit⟩ := by
  show T.o.pow Unit ≤ (T.shift E Unit ⟨Λ.pow Unit, w112326 h Unit⟩).1
  rw [w610200]
  show T.o.pow Unit ≤ T.w857491 (-E) (Λ.pow Unit)
  rw [w357961.v556251.w972527, w357961.v556251.w972527]
  have w189081 : T.o ∈ T.C Unit := w909028
  have w986608 : Λ ∈ T.C Unit := T.w455080 Unit h.1
  have e : T.w857491 (-E) (T.w857491 E T.o) = T.o := by
    rw [← w357961.v556251.w571527 _ _ w189081, neg_add_cancel, w357961.v556251.w033000 w189081]
  calc T.o = T.w857491 (-E) (T.w857491 E T.o) := e.symm
    _ ≤ T.w857491 (-E) Λ := (w357961.v556251.w369498 (-E) (T.w647272 E _ w189081) w986608).mpr hb.1

end w920300.w196431.w844355

namespace w920300.w196431.v556251

open w357961 w920300.w196431.w844355

variable {T : v556251} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

def w236842 (h : v696127 T Λ) : ℝ := max 0 h.2.choose

theorem w069909 (h : v696127 T Λ) : 0 ≤ w236842 h := le_max_left _ _

theorem w113387 (h : v696127 T Λ) : T.v992012 Λ (w236842 h) := by
  have w189081 : T.o ∈ T.C Unit := w909028
  obtain ⟨h1, h2⟩ := h.2.choose_spec
  exact And.intro ((w357961.v556251.w884251 (le_max_right 0 _) w189081).trans h1)
    (h2.trans (w357961.v556251.w884251 (neg_le_neg (le_max_right 0 _)) w189081))

theorem w288434 (h : v696127 T Λ) (x : (T.w340776 Λ h).tow738040.X) :
    IntegrableOn (fun r => w919496.rel (⟨x.pt.1, x.pt.2⟩ : T.L Unit)
      (w529494.shift r (w529494.base : T.L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => w919496.rel (w529494.base : T.L Unit)
      (w529494.shift r (⟨x.pt.1, x.pt.2⟩ : T.L Unit))) (Set.Ioi 0) := by
  have hb := w113387 h
  constructor
  · refine w293037 (E := w236842 h) (c := (w529494.base : (T.w340776 Λ h).L Unit))
      (fun s hs => w529494.w944690 s hs) (w071048 h hb) ?_
    exact (v887503.w842816 (w236842 h) x).1.congr_fun (by intro r _; exact w976766 h _ _) measurableSet_Ioi
  · refine w513954 (E := w236842 h) (c := (w529494.base : (T.w340776 Λ h).L Unit))
      (fun s hs => x.chain s hs) (w991638 h hb) ?_
    exact (v887503.w842816 (-w236842 h) x).2.congr_fun (by intro r _; exact w976766 h _ _) measurableSet_Ioi

theorem w599363 (h : v696127 T Λ) (x : T.tow738040.X) :
    IntegrableOn (fun r => w919496.rel (⟨x.pt.1, x.pt.2⟩ : (T.w340776 Λ h).L Unit)
      (w529494.shift r (w529494.base : (T.w340776 Λ h).L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => w919496.rel (w529494.base : (T.w340776 Λ h).L Unit)
      (w529494.shift r (⟨x.pt.1, x.pt.2⟩ : (T.w340776 Λ h).L Unit))) (Set.Ioi 0) := by
  have hb := w113387 h
  constructor
  · refine w293037 (E := w236842 h) (c := (w529494.base : T.L Unit))
      (fun s hs => w529494.w944690 s hs) (w991638 h hb) ?_
    exact (v887503.w842816 (w236842 h) x).1.congr_fun (by intro r _; exact (w976766 h _ _).symm)
      measurableSet_Ioi
  · refine w513954 (E := w236842 h) (c := (w529494.base : T.L Unit))
      (fun s hs => x.chain s hs) (w071048 h hb) ?_
    exact (v887503.w842816 (-w236842 h) x).2.congr_fun (by intro r _; exact (w976766 h _ _).symm)
      measurableSet_Ioi

def w905984 (h : v696127 T Λ) (x : (T.w340776 Λ h).tow738040.X) : T.tow738040.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (w288434 h x).1, (w288434 h x).2⟩

def w181424 (h : v696127 T Λ) (x : T.tow738040.X) : (T.w340776 Λ h).tow738040.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (w599363 h x).1, (w599363 h x).2⟩

theorem w062387 (h : v696127 T Λ) : Isometry (w905984 h) := by
  refine Isometry.of_dist_eq fun x y => ?_
  have key : ∀ (u v : (T.w340776 Λ h).tow738040.X) (r : ℝ),
      v887503.w282760 (w905984 h u) (w905984 h v) r = v887503.w282760 u v r := fun u v r =>
    calc v887503.w282760 (w905984 h u) (w905984 h v) r
        = w919496.rel (L := ↥(T.L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (w529494.shift (L := ↥(T.L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) := rfl
      _ = w919496.rel (L := ↥((T.w340776 Λ h).L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (w529494.shift (L := ↥((T.w340776 Λ h).L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) :=
          w103201 h _ _ r
      _ = v887503.w282760 u v r := rfl
  rw [v887503.w299754, v887503.w299754]
  simp only [key]

theorem w425483 (h : v696127 T Λ) (x : (T.w340776 Λ h).tow738040.X) : (w905984 h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((w905984 h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

theorem w715589 (h : v696127 T Λ) (x : T.tow738040.X) : (w181424 h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((w181424 h x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.w340776 Λ h).L Unit)) rfl)

theorem w646384 (h : v696127 T Λ) (x : (T.w340776 Λ h).tow738040.X) : w181424 h (w905984 h x) = x :=
  v887503.ext (Subtype.ext ((w715589 h (w905984 h x)).trans (w425483 h x)))

theorem w033979 (h : v696127 T Λ) (x : T.tow738040.X) : w905984 h (w181424 h x) = x :=
  v887503.ext (Subtype.ext ((w425483 h (w181424 h x)).trans (w715589 h x)))

def v159054 (h : v696127 T Λ) : (T.w340776 Λ h).tow738040.X ≃ᵢ T.tow738040.X where
  toFun := w905984 h
  invFun := w181424 h
  left_inv := w646384 h
  right_inv := w033979 h
  isometry_toFun := w062387 h

@[simp] theorem w289516 (h : v696127 T Λ) (x : (T.w340776 Λ h).tow738040.X) : (v159054 h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((v159054 h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

@[simp] theorem w994029 (h : v696127 T Λ) (x : T.tow738040.X) : ((v159054 h).symm x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id (((v159054 h).symm x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.w340776 Λ h).L Unit)) rfl)

theorem w052752 (h : v696127 T Λ) : (v159054 h v887503.o).pt.1 = Λ :=
  (w289516 h v887503.o).trans (w357961.v556251.w972527 Λ)

def w747904 (h : v696127 T Λ) (S : T.Sub ι) : T.Sub ι := Λ.pow ι ⊓ T.w857491 (-w236842 h) S

theorem w856953 (h : v696127 T Λ) {S : T.Sub ι} (hS : T.v229830 S) {E : ℝ} (hE : w236842 h ≤ E) :
    Λ.pow ι ⊓ T.w857491 (-E) S = w747904 h S := by
  have hSC : S ∈ T.C ι := hS.1
  have w189081 : T.o.pow ι ∈ T.C ι := T.w455080 ι (T.w217317 ι)
  have hle : Λ.pow ι ≤ T.w857491 (-w236842 h) (T.o.pow ι) := by
    rw [w357961.v556251.w943659 _ w909028]
    exact w357961.v747052.Sub.w671133 (w113387 h).2
  have key : T.w857491 (-E) S ⊓ T.w857491 (-w236842 h) (T.o.pow ι) = T.w857491 (-w236842 h) S := by
    have e := congrArg (T.w857491 (-E)) (hS.2.2 (E - w236842 h) (sub_nonneg.2 hE))
    rw [w357961.v556251.w328765 _ hSC (T.w647272 _ _ w189081), ← w357961.v556251.w571527 _ _ w189081, ← w357961.v556251.w571527 _ _ hSC,
      show -E + (E - w236842 h) = -w236842 h by ring] at e
    exact e
  unfold w747904
  calc Λ.pow ι ⊓ T.w857491 (-E) S = (Λ.pow ι ⊓ T.w857491 (-w236842 h) (T.o.pow ι)) ⊓ T.w857491 (-E) S := by
        rw [inf_eq_left.2 hle]
    _ = Λ.pow ι ⊓ (T.w857491 (-E) S ⊓ T.w857491 (-w236842 h) (T.o.pow ι)) := by
        rw [inf_assoc, inf_comm (T.w857491 (-w236842 h) (T.o.pow ι))]
    _ = Λ.pow ι ⊓ T.w857491 (-w236842 h) S := by rw [key]

theorem w081530 (h : v696127 T Λ) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (hle : S ≤ S') :
    w747904 h S ≤ w747904 h S' := by
  exact inf_le_inf_left _ ((w357961.v556251.w369498 _ hS hS').mpr hle)

theorem w886220 (h : v696127 T Λ) {S : T.Sub ι} (hS : T.v229830 S) :
    (T.w340776 Λ h).v229830 (w747904 (T := T) h S) ∧ (T.w340776 Λ h).v857391 (w747904 (T := T) h S) = T.v857391 S := by
  exact w291240 h (w069909 h) (w113387 h) hS

theorem w820763 (h : v696127 T Λ) {S : T.Sub ι} (hS : T.v229830 S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.w340776 Λ h).w605439 (w747904 (T := T) h S) n = T.w605439 S n - T.w605439 S Λ := by
  exact w202767 h (w069909 h) (w113387 h) hS hn

theorem w968775 (h : v696127 T Λ) {κ : Type} [Fintype κ] {S : T.Sub ι} {S' : T.Sub κ} (hS : T.v229830 S)
    (hS' : T.v229830 S') : w747904 h (S.w530411 S') = (w747904 h S).w530411 (w747904 h S') := by
  unfold w747904
  rw [w357961.v556251.w309448 _ hS.1 hS'.1, w357961.v747052.Sub.w016701, w357961.v747052.Sub.w353628]

end w920300.w196431.v556251
