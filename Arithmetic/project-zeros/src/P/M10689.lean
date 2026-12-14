module

public import P.M91504
public import P.M21962
public import P.M42479
public import P.M26091
public import P.M74183
public import P.M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace w920300.w541013.w184827.w917555
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w662881 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [w541013.v163401, w909024, v690086.w178017.w623945, w577046]

theorem w162601 (E : w541013 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : w131897 → w778835 E.w.D E.top) (H : w131897 → w778835 E.w.D (E.w430760 r)) (h : w369767 (v908891 Y H)) :
    w369767 (v908891 (E.v163401 r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let w988487 : w778835 E.w.D E.top →+ w778835 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have w003901 : Function.Surjective w988487 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : w778835 E.w.D E.top × w778835 E.w.D (E.w430760 r) →+ w778835 E.w.D (E.P ^ r) × w778835 E.w.D (E.w430760 r) :=
    w988487.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := w003901 y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := w369767.comp h (w904530 f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.v163401 r Y o j = ZMod.cast (Y o j)
  rw [w662881, ZMod.cast_eq_val, Int.cast_natCast]

theorem w932677 (E : w541013 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : w131897 → w778835 E.w.D E.top) (H : w131897 → w778835 E.w.D (E.w430760 r)) (h : w369767 (v908891 Y H)) :
    w369767 (E.w815037 r Y H) := by
  have hp := w162601 E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.w430760 r = N →
      w369767 (fun o (j : E.w.D) => ((((E.v163401 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (v476373.w815037 (E.v163401 r Y) H hp).1
  exact key E.top (by simp only [w541013.w430760, w541013.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem w977097 (E : w541013 L) {m r : ℕ} (hs : E.v886155 m r E.top) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hP : 1 < E.P := lt_of_lt_of_le (by norm_num) E.w982104
  have w053036 : 0 < E.Υ ^ 2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2
  have h1 : E.P ^ r ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := le_trans (Nat.le_mul_of_pos_right _ w053036) hs.2.1
  exact (Nat.pow_le_pow_iff_right hP).mp h1

theorem w383359 (E : w541013 L) (r : ℕ) (g : w328301) (X : w131897 → w778835 E.w.D E.top)
    (H : w131897 → w778835 E.w.D (E.w430760 r)) : E.w815037 r (w205776 g X) (w205776 g H) = w205776 g (E.w815037 r X H) := by
  funext o j
  simp only [w541013.w815037, w662881, w205776, Function.comp]

end w920300.w541013.w184827.w917555

namespace w920300.w541013.w184827
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w115609 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (δ : ℝ) (a : w354910 L), E.w323743 m a E.top →
      ∀ (X₀ : w131897 → w778835 E.w.D E.top) (H₀ : w131897 → w778835 E.w.D (E.w430760 r)), w369767 (fun ω => (X₀ ω, H₀ ω)) →
        dist (E.v153280 a E.top X₀) (E.v153280 a E.top (E.w815037 r X₀ H₀)) ≤ δ → E.w267190 m r δ a := by
  refine ⟨0, ?_⟩
  intro E _ m r δ a w604799 X₀ H₀ hU₀ hd hs X H hU
  have hr := w917555.w977097 E hs
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  obtain ⟨g, rfl, rfl⟩ := w369767.w058781 (E₀ := X₀) (w384364 := H₀) (E := X) (E' := H) hU₀ hU
  have w630299 : w733139 E.w E.sc E.w229224 E.B m a := ⟨w604799.1, w604799.2.1, E.g, E.w654594, E.w989337, w604799.2.2.2.1⟩
  have heqv := E.ℛ.eqv w630299 w604799.2.2.2.2
  have w640087 : w369767 X₀ := w369767.v206528 hU₀
  have hR₀ : w369767 (E.w815037 r X₀ H₀) := w917555.w932677 E r hr X₀ H₀ hU₀
  rw [w917555.w383359]
  simp only [w541013.v153280] at hd ⊢
  rw [← heqv g X₀ w640087, ← heqv g _ hR₀, E.S.w136935, E.S.w136935, _root_.dist_smul]
  exact hd

end w920300.w541013.w184827

end
