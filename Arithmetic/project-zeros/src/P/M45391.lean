module
public import P.M58192
public import P.M60251

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w621177

theorem w969508 (E : w541013 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {w388578 w989692 : ι → ℕ}
    [∀ i, NeZero (w388578 i)] (X : ∀ i, w131897 → w778835 E.w.D (w388578 i)) (D : ∀ i, w131897 → w778835 E.w.D (w989692 i))
    (H : ι → w131897 → w778835 E.w.D (E.w430760 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ w388578 i)
    (hD : ∀ i, E.P ^ r ∣ w989692 i) (i : ι) :
    E.v163401 r (w453209 E G (w073079 E G r D H) (fun l => w042137 (X l) (D l)) i) = E.w943211 G r X i :=
  w018645.w068412 E G r X D H hr hX i

theorem w294577 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {w388578 w989692 : ι → ℕ} [∀ i, NeZero (w388578 i)] [∀ i, NeZero (w989692 i)] (X : ∀ i, w131897 → w778835 E.w.D (w388578 i))
    (D : ∀ i, w131897 → w778835 E.w.D (w989692 i)) (H : ι → w131897 → w778835 E.w.D (E.w430760 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ w989692 i) (hG : G.det = 1)
    (h : w369767 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω))))) :
    (∀ i, w369767 (w042137 (X i) (D i))) ∧ E.w295295 (w453209 E G (w073079 E G r D H) (fun l => w042137 (X l) (D l))) ∧
      w369767 (fun ω => ((fun i => w042137 (X i) (D i) ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
      w369767 (fun ω => ((fun i => w042137 (X i) (D i) ω),
        (fun i => w453209 E G (w073079 E G r D H) (fun l => w042137 (X l) (D l)) i ω))) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h1 := w063112.w523873 h
    (w018645.w474462 (D := E.w.D) (w388578 := w388578) (w989692 := w989692) (Y := ι → w778835 E.w.D (E.w430760 r)))
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · have hb : v527728 (((Pi.evalAddMonoidHom (fun l => w778835 E.w.D (w388578 l)) i).comp
        (AddMonoidHom.fst _ ((∀ l, w778835 E.w.D (w989692 l)) × (ι → w778835 E.w.D (E.w430760 r))))) :
        _ → w778835 E.w.D (w388578 i)) := by
      refine w904530 _ fun c => ⟨(Pi.single i c, 0), ?_⟩
      simp
    exact h1.comp hb
  · let Φ := (AddMonoidHom.id (∀ l, w778835 E.w.D (w388578 l))).prodMap
      ((w018645.w422597 E G r hD).prodMap (AddMonoidHom.id (ι → w778835 E.w.D (E.w430760 r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((w018645.w103644 E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (w904530 Φ hΦ)
    have h3 := w063112.w523873 h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (w018645.w889356 E ι hr)))
    have h4 := w063112.w523873 h3 (w018645.w027527 (fun y : ∀ l, w778835 E.w.D (w388578 l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    have h5 := h4.comp (w904530 (AddMonoidHom.snd _ _) Prod.snd_surjective)
    unfold w541013.w295295
    convert h5 using 1
    funext o i j
    simp only [w453209, w073079, w018645.w621032 E G r hD]
    rfl
  · convert h1 using 1
    funext o
    rfl
  · let Φ := (AddMonoidHom.id (∀ l, w778835 E.w.D (w388578 l))).prodMap
      ((w018645.w422597 E G r hD).prodMap (AddMonoidHom.id (ι → w778835 E.w.D (E.w430760 r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((w018645.w103644 E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (w904530 Φ hΦ)
    have h3 := w063112.w523873 h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (w018645.w889356 E ι hr)))
    have h4 := w063112.w523873 h3 (w018645.w027527 (fun y : ∀ l, w778835 E.w.D (w388578 l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    convert h4 using 1
    funext o
    refine Prod.ext rfl ?_
    funext i j
    simp only [w453209, w073079, w018645.w621032 E G r hD]
    rfl

end w621177

end w920300.w541013

end
