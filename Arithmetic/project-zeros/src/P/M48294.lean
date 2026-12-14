module
public import P.M51528
public import P.M54974

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431

open w357961 w357961.w080701 w883580.Field w920300.w196431.v556251

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {n n' : B.T.tow738040.X}

private theorem w909028 (T : w357961.v556251) : T.o ∈ T.C Unit :=
  T.w455080 Unit (by simpa only [w357961.v556251.w972527] using T.w217317 Unit)

private theorem w765803 {T : w357961.v556251} {Λ : T.Sub Unit} (h : v696127 T Λ) (t : ℝ) : v696127 T (T.w857491 t Λ) := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  have ho := w909028 T
  have hΛ := T.w455080 Unit hL
  have hlo : T.w857491 (φ + |t|) T.o ≤ T.w857491 t Λ :=
    calc T.w857491 (φ + |t|) T.o ≤ T.w857491 (t + φ) T.o :=
          w357961.v556251.w884251 (by linarith [le_abs_self t, neg_abs_le t]) ho
      _ = T.w857491 t (T.w857491 φ T.o) := w357961.v556251.w571527 _ _ ho
      _ ≤ T.w857491 t Λ := (w357961.v556251.w369498 t (T.w647272 _ _ ho) hΛ).2 h1
  have w974735 : T.w857491 t Λ ≤ T.w857491 (-(φ + |t|)) T.o :=
    calc T.w857491 t Λ ≤ T.w857491 t (T.w857491 (-φ) T.o) := (w357961.v556251.w369498 t hΛ (T.w647272 _ _ ho)).2 h2
      _ = T.w857491 (t + -φ) T.o := (w357961.v556251.w571527 _ _ ho).symm
      _ ≤ T.w857491 (-(φ + |t|)) T.o := w357961.v556251.w884251 (by linarith [le_abs_self t, neg_abs_le t]) ho
  exact ⟨w357961.v556251.w366062 t hL, φ + |t|, hlo, w974735⟩

private theorem w717245 {T : w357961.v556251} {Λ Λ' : T.Sub Unit} (h : v696127 T Λ) (h' : v696127 T Λ') :
    v696127 T (Λ ⊓ Λ') := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  obtain ⟨hL', φ', w860464, -⟩ := h'
  have ho := w909028 T
  exact ⟨(T.L Unit).inf_mem hL hL', max φ φ',
    le_inf ((w357961.v556251.w884251 (le_max_left φ φ') ho).trans h1)
      ((w357961.v556251.w884251 (le_max_right φ φ') ho).trans w860464),
    inf_le_left.trans (h2.trans (w357961.v556251.w884251 (neg_le_neg (le_max_left φ φ')) ho))⟩

private def w250085 {Λ : B.T.Sub Unit} (h : v696127 B.T Λ) (w : M.F) : B.T.tow738040.X :=
  v159054 h ((B.w340776 Λ h).v485645.w893878 w)

private theorem w645774 {Λ : B.T.Sub Unit} (h : v696127 B.T Λ) (w : M.F) :
    (w250085 h w).pt.1 = ((B.w340776 Λ h).v485645.w893878 w).pt.1 := by
  unfold w250085
  exact w289516 h _

private theorem w800814 {Λ : B.T.Sub Unit} (h : v696127 B.T Λ) {w : M.F}
    (hw : (Set.range w.step).Finite) :
    IsLUB (Set.range fun β : ℝ => B.T.w857491 (-β) (w747904 h (B.w199037 (w.step β))))
      ((B.w340776 Λ h).v485645.w893878 w).pt.1 :=
  (B.w340776 Λ h).v485645.w255624 w hw

private theorem w313273 {Λ : B.T.Sub Unit} (h : v696127 B.T Λ) {w : M.F} (hw : (Set.range w.step).Finite)
    {E : ℝ} (hE : w236842 h ≤ E) :
    IsLUB (Set.range fun β : ℝ => B.T.w857491 (-β) (Λ ⊓ B.T.w857491 (-E) (B.w199037 (w.step β)))) (w250085 h w).pt.1 := by
  have e : ∀ β, w747904 h (B.w199037 (w.step β)) = Λ ⊓ B.T.w857491 (-E) (B.w199037 (w.step β)) := fun β => by
    rw [← w856953 h (B.w087250 _).1 hE, w357961.v556251.w972527]
  rw [w645774]
  simp only [← e]
  exact w800814 h hw

private theorem w884071 {Λ : B.T.Sub Unit} (h : v696127 B.T Λ) (w : M.F) :
    B.T.tow738040.w907786 (w250085 h w).pt.1 = B.T.tow738040.w907786 Λ + w.v463997 := by
  have h1 : (B.T.w340776 Λ h).tow738040.w907786 ((B.w340776 Λ h).v485645.w893878 w).pt.1 = w.v463997 :=
    (B.w340776 Λ h).v485645.w023221 w
  rw [w001135 h ((B.w340776 Λ h).v485645.w893878 w).pt.2] at h1
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  rw [w645774]
  linarith

private theorem w198481 {Λ₁ Λ₂ : B.T.Sub Unit} (h₁ : v696127 B.T Λ₁) (h₂ : v696127 B.T Λ₂) (hle : Λ₁ ≤ Λ₂)
    {w : M.F} (hw : (Set.range w.step).Finite) : (w250085 h₁ w).pt.1 ≤ (w250085 h₂ w).pt.1 := by
  have l₂ := w313273 h₂ hw (le_max_right (w236842 h₁) (w236842 h₂))
  refine (w313273 h₁ hw (le_max_left (w236842 h₁) (w236842 h₂))).2 ?_
  rintro _ ⟨β, rfl⟩
  refine le_trans ?_ (l₂.1 ⟨β, rfl⟩)
  have hX := B.T.w647272 (-max (w236842 h₁) (w236842 h₂)) _ (B.w087250 (w.step β)).1.1
  exact (w357961.v556251.w369498 (-β) ((B.T.C Unit).inf_mem (B.T.w455080 Unit h₁.1) hX)
    ((B.T.C Unit).inf_mem (B.T.w455080 Unit h₂.1) hX)).2 (inf_le_inf_right _ hle)

private theorem w128995 (t β E : ℝ) {Λ S : B.T.Sub Unit} (hΛ : Λ ∈ B.T.C Unit) (hS : S ∈ B.T.C Unit) :
    B.T.w857491 t (B.T.w857491 (-β) (Λ ⊓ B.T.w857491 (-(E + t)) S)) = B.T.w857491 (-β) (B.T.w857491 t Λ ⊓ B.T.w857491 (-E) S) := by
  have hX : Λ ⊓ B.T.w857491 (-(E + t)) S ∈ B.T.C Unit := (B.T.C Unit).inf_mem hΛ (B.T.w647272 _ S hS)
  rw [← w357961.v556251.w571527 _ _ hX, show t + -β = -β + t by ring, w357961.v556251.w571527 _ _ hX,
    w357961.v556251.w328765 _ hΛ (B.T.w647272 _ S hS), ← w357961.v556251.w571527 _ _ hS, show t + -(E + t) = -E by ring]

private theorem w788827 {Λ : B.T.Sub Unit} (h : v696127 B.T Λ) (t : ℝ) (ht : v696127 B.T (B.T.w857491 t Λ))
    {w : M.F} (hw : (Set.range w.step).Finite) : (w250085 ht w).pt.1 = B.T.w857491 t (w250085 h w).pt.1 := by
  obtain ⟨E, hE, w745764⟩ : ∃ E, w236842 ht ≤ E ∧ w236842 h ≤ E + t :=
    ⟨w236842 ht + w236842 h + |t|, by linarith [w069909 h, abs_nonneg t],
      by linarith [w069909 ht, neg_abs_le t]⟩
  have lt := w313273 ht hw hE
  have l := w313273 h hw w745764
  have hΛ := B.T.w455080 Unit h.1
  have hS : ∀ β, B.w199037 (w.step β) ∈ B.T.C Unit := fun β => (B.w087250 _).1.1
  have hf : ∀ β, B.T.w857491 (-β) (Λ ⊓ B.T.w857491 (-(E + t)) (B.w199037 (w.step β))) ∈ B.T.C Unit := fun β =>
    B.T.w647272 _ _ ((B.T.C Unit).inf_mem hΛ (B.T.w647272 _ _ (hS β)))
  have hU := B.T.w455080 Unit (w250085 h w).pt.2
  have hU' := B.T.w455080 Unit (w250085 ht w).pt.2
  apply le_antisymm
  · apply lt.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    rw [← w128995 t β E hΛ (hS β)]
    exact (w357961.v556251.w369498 t (hf β) hU).2 (l.1 ⟨β, rfl⟩)
  · have h1 : (w250085 h w).pt.1 ≤ B.T.w857491 (-t) (w250085 ht w).pt.1 := by
      apply l.2
      rintro _ ⟨β, rfl⟩
      dsimp only
      have hb := lt.1 ⟨β, rfl⟩
      dsimp only at hb
      rw [← w128995 t β E hΛ (hS β)] at hb
      have e : B.T.w857491 (-t) (B.T.w857491 t (B.T.w857491 (-β) (Λ ⊓ B.T.w857491 (-(E + t)) (B.w199037 (w.step β))))) =
          B.T.w857491 (-β) (Λ ⊓ B.T.w857491 (-(E + t)) (B.w199037 (w.step β))) := by
        rw [← w357961.v556251.w571527 _ _ (hf β), neg_add_cancel, w357961.v556251.w033000 (hf β)]
      rw [← e]
      exact (w357961.v556251.w369498 (-t) (B.T.w647272 _ _ (hf β)) hU').2 hb
    calc B.T.w857491 t (w250085 h w).pt.1 ≤ B.T.w857491 t (B.T.w857491 (-t) (w250085 ht w).pt.1) :=
          (w357961.v556251.w369498 t hU (B.T.w647272 _ _ hU')).2 h1
      _ = (w250085 ht w).pt.1 := by
          rw [← w357961.v556251.w571527 _ _ hU', add_neg_cancel, w357961.v556251.w033000 hU']

private theorem w147743 {x x' : B.T.tow738040.X} (hx : v696127 B.T x.pt.1) (hx' : v696127 B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) (r : ℝ) :
    v887503.w282760 (w250085 hx w) (w250085 hx' w) r ≤ v887503.w282760 x x' r := by
  have w800729 : ∀ A : B.T.L Unit, (w529494.shift r A).1 = B.T.w857491 (-r) A.1 := fun A => by
    rw [B.T.w056433, neg_neg]
    rfl
  have h'' := w765803 hx' (-r)
  have h0 := w717245 hx h''
  have hb : w529494.shift r (w250085 hx' w).pt = (w250085 h'' w).pt :=
    Subtype.ext (by rw [w800729, w788827 hx' (-r) h'' hw])
  have hca : (w250085 h0 w).pt ≤ (w250085 hx w).pt := w198481 h0 hx inf_le_left hw
  have hcb : (w250085 h0 w).pt ≤ (w250085 h'' w).pt := w198481 h0 h'' inf_le_right hw
  have w573381 : ∀ A : B.T.L Unit, w919496.val A = B.T.tow738040.w907786 A.1 := fun A => rfl
  unfold v887503.w282760
  rw [hb]
  refine (w919496.w895721 _ hcb).trans (le_of_eq ?_)
  simp only [w919496.rel]
  rw [inf_eq_right.2 hca]
  simp only [w573381, Sublattice.coe_inf, w884071, w800729]
  ring

private theorem w488091 {x x' : B.T.tow738040.X} (hx : v696127 B.T x.pt.1) (hx' : v696127 B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) : dist (w250085 hx w) (w250085 hx' w) ≤ dist x x' := by
  show v887503.w559117 _ _ ≤ v887503.w559117 _ _
  unfold v887503.w559117
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact MeasureTheory.setIntegral_mono_on
    ((v887503.w686134 _ _).add (v887503.w686134 _ _))
    ((v887503.w686134 _ _).add (v887503.w686134 _ _)) measurableSet_Ioi
    fun r _ => add_le_add (w147743 hx hx' hw r) (w147743 hx' hx hw r)

theorem w525905 (h : v696127 B.T n.pt.1) (h' : v696127 B.T n'.pt.1) (hn : B.v485645.w907786 n = 0)
    (hn' : B.v485645.w907786 n' = 0) (z : M.F) : dist (w617739 B n z) (w617739 B n' z) ≤ dist n n' := by
  have w005232 : IsClosed {w : M.F | dist (w250085 h w) (w250085 h' w) ≤ dist n n'} :=
    isClosed_le (((v159054 h).continuous.comp (B.w340776 _ h).v485645.w197083).dist
      ((v159054 h').continuous.comp (B.w340776 _ h').v485645.w197083)) continuous_const
  have w264725 := (w005232.closure_subset_iff (s := {w : M.F | (Set.range w.step).Finite})).2
    fun w hw => w488091 h h' hw
  rw [w560912.w905942.closure_eq] at w264725
  rw [w076727 h, w076727 h']
  exact w264725 (Set.mem_univ z.w219048)

end w920300.w196431
