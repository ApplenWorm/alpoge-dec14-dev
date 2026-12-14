module
public import P.M15920
public import P.M85948

@[expose] public section

noncomputable section
open MeasureTheory
namespace w920300.w541013.w229156
open w357961 w357961.w080701 w357961.w080701.w063112 w883580 w883580.Field

theorem w823588 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (Θ : ι → Type) [∀ z, Fintype (Θ z)] [∀ z, Nonempty (Θ z)]
    (f : ∀ z, w778835 D (q z) → Θ z → w778835 D (q' z))
    (hf : ∀ z (X : w131897 → w778835 D (q z)) (W : w131897 → Θ z) {Γ : Type} [Fintype Γ] (V : w131897 → Γ),
      w369767 (v908891 (v908891 X W) V) → w369767 (v908891 (fun o => f z (X o) (W o)) V))
    (X : ∀ z, w131897 → w778835 D (q z)) (hX : w369767 (fun o z => X z o)) :
    ∃ W : ∀ z, w131897 → Θ z, w369767 (fun o z => (X z o, W z o)) ∧ w369767 (fun o z => f z (X z o) (W z o)) := by
  classical
  obtain ⟨w696482, w716797⟩ := w200861.w009327 (Θ := ∀ z, Θ z) (fun o z => X z o) hX
  let e : (∀ z, w778835 D (q z)) × (∀ z, Θ z) ≃ ∀ z, w778835 D (q z) × Θ z :=
    { toFun := fun p z => (p.1 z, p.2 z)
      invFun := fun p => (fun z => (p z).1, fun z => (p z).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w300802 : w369767 (fun o z => (X z o, w696482 o z)) := w523873 w716797 e
  refine ⟨fun z o => w696482 o z, w300802, ?_⟩
  have hE : ∀ z, w369767 (fun o => (X z o, w696482 o z)) := (w834876.mp w300802).1
  have w766263 : ∀ z, v527728 (fun p : w778835 D (q z) × Θ z => f z p.1 p.2) := by
    intro z c
    have h1 : w369767 (v908891 (v908891 (X z) (fun o => w696482 o z)) (fun _ : w131897 => ())) :=
      w523873 (hE z) (Equiv.prodPUnit _).symm
    have h2 := w812984 (hf z (X z) (fun o => w696482 o z) (fun _ : w131897 => ()) h1)
    have h3 := h2.2 c
    have h4 := w134808 (hE z) (fun p => f z p.1 p.2 = c)
    have h5 : w932335.v780494 (fun p : w778835 D (q z) × Θ z => f z p.1 p.2 = c) =
        1 / Fintype.card (w778835 D (q' z)) := h4.symm.trans h3
    simp only [w932335.v780494] at h5
    have hΓ : (0 : ℝ) < Fintype.card (w778835 D (q z) × Θ z) := by exact_mod_cast Fintype.card_pos
    have hΔ : (0 : ℝ) < Fintype.card (w778835 D (q' z)) := by exact_mod_cast Fintype.card_pos
    rw [div_eq_div_iff hΓ.ne' hΔ.ne', one_mul] at h5
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have w911673 : ((Finset.univ.filter fun p : w778835 D (q z) × Θ z => f z p.1 p.2 = c).card : ℝ) *
        Fintype.card (w778835 D (q' z)) = Fintype.card (w778835 D (q z) × Θ z) := by
      convert h5 using 4
      ext p
      simp only [Finset.mem_filter]
    exact_mod_cast w911673
  have hG : v527728 (fun p : (∀ z, w778835 D (q z) × Θ z) => fun z => f z (p z).1 (p z).2) := by
    intro c
    have e2 : {p : ∀ z, w778835 D (q z) × Θ z // (fun z => f z (p z).1 (p z).2) = c} ≃
        ∀ z, {b : w778835 D (q z) × Θ z // f z b.1 b.2 = c z} :=
      (Equiv.subtypeEquivRight (fun p => funext_iff)).trans
        (Equiv.subtypePiEquivPi (β := fun z => w778835 D (q z) × Θ z) (p := fun z b => f z b.1 b.2 = c z))
    rw [Nat.card_congr e2, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => w766263 z (c z)
  exact w369767.comp w300802 hG

end w920300.w541013.w229156

end
