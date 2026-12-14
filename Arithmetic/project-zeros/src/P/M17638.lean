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

namespace w401491

theorem w733309 : ∀ E : w541013 L,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (w388578 w989692 : ι → ℕ) [∀ i, NeZero (w388578 i)]
      [∀ i, NeZero (w989692 i)] (X : ∀ i, w131897 → w778835 E.w.D (w388578 i)) (D : ∀ i, w131897 → w778835 E.w.D (w989692 i))
      (H : ι → w131897 → w778835 E.w.D (E.w430760 r)),
      (r : ℝ) ≤ E.Z ^ 3 → G.det = 1 → (∀ i, E.P ^ r ∣ w989692 i) →
      w369767 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      w369767 (v908891 (fun ω i => w621177.w073079 E G r D H i ω) (fun ω i => w621177.w042137 (X i) (D i) ω)) := by
  intro E ι _ _ r G w388578 w989692 _ _ X D H w347094 hG hD h
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hr : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
    have h' : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := w347094.trans ((pow_le_pow_right₀ w081952 (by norm_num)).trans (Nat.le_ceil _))
    exact_mod_cast h'
  have h1 := w063112.w523873 h
    (w621177.w018645.w474462 (D := E.w.D) (w388578 := w388578) (w989692 := w989692) (Y := ι → w778835 E.w.D (E.w430760 r)))
  let Φ := (AddMonoidHom.id (∀ l, w778835 E.w.D (w388578 l))).prodMap
    ((w621177.w018645.w422597 E G r hD).prodMap (AddMonoidHom.id (ι → w778835 E.w.D (E.w430760 r))))
  have hΦ : Function.Surjective Φ := by
    simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
    exact Function.surjective_id.prodMap
      ((w621177.w018645.w103644 E G r hD hG).prodMap Function.surjective_id)
  have h2 := h1.comp (w904530 Φ hΦ)
  have h3 := w063112.w523873 h2
    (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (w621177.w018645.w889356 E ι hr)))
  have h4 := w063112.w523873 h3 (Equiv.prodComm _ _)
  convert h4 using 1
  funext o
  refine Prod.ext ?_ rfl
  funext i j
  simp only [w621177.w073079, w621177.w018645.w621032 E G r hD]
  rfl

end w401491

end w920300.w541013

end
