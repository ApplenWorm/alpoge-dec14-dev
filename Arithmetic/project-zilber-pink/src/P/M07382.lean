module
public import P.M91243
public import P.M52908
public import P.M31066
public import P.M59972
public import P.M12605
public import P.M74183
public import P.M28661
public import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w864223
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w738202 (w : w178017 L) {ν : Type} [Fintype ν] [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (hX : w369767 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : ℤ) :
    ∃ g : w328301, w205776 g (X x) = w.w425505 1 (X x) (fun o => (u : 𝓞 L) * w.w623945 1 (X y) o) ∧
      w205776 g⁻¹ (X x) = w.w425505 1 (X x) (fun o => (-u : 𝓞 L) * w.w623945 1 (X y) o) ∧
      ∀ γ, γ ≠ x → w205776 g (X γ) = X γ ∧ w205776 g⁻¹ (X γ) = X γ := by
  let Z : w131897 → (∀ γ : {γ // γ ≠ x}, w778835 w.D (w340002 γ)) := fun o γ => X γ o
  have hsplit : w369767 (v908891 (X x) Z) := w523873 hX (Equiv.piSplitAt x fun γ => w778835 w.D (w340002 γ))
  obtain ⟨w495200, -, hind⟩ := w250976.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, w778835 w.D (w340002 γ)) → w778835 w.D (w340002 x) ≃ w778835 w.D (w340002 x) := fun z =>
    Equiv.addRight (w909024 (w.v072991 1) (w340002 x) ((u : 𝓞 L) * w136914 (w.v072991 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := w707265 w495200 hind e
  have hinv : ∀ o, (g⁻¹ : w328301).1.symm o = g.1 o := fun o => rfl
  refine ⟨g, by rw [hg1]; rfl, ?_, fun γ hγ => ⟨?_, ?_⟩⟩
  · funext o
    have h1 : X x o = X x (g.1 o) + w909024 (w.v072991 1) (w340002 x) ((u : 𝓞 L) * w136914 (w.v072991 1) (X y (g.1 o))) := by
      have := congrFun hg1 (g.1 o)
      simpa [w205776, Function.comp, e, Z] using this
    have h2 : X y o = X y (g.1 o) := by
      have := congrFun (congrFun hg2 (g.1 o)) ⟨y, hxy.symm⟩
      simpa [w205776, Function.comp, Z] using this
    show X x ((g⁻¹ : w328301).1.symm o) = X x o + w909024 (w.v072991 1) (w340002 x) ((-u : 𝓞 L) * w136914 (w.v072991 1) (X y o))
    rw [hinv, h1, h2, neg_mul, ← w011221, ← w011221, map_neg, add_neg_cancel_right]
  · funext o
    exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩
  · funext o
    have := congrFun (congrFun hg2 (g.1 o)) ⟨γ, hγ⟩
    show X γ ((g⁻¹ : w328301).1.symm o) = X γ o
    rw [hinv]
    simpa [w205776, Function.comp, Z] using this.symm

theorem w827110 {w : w178017 L} {sc : w816080} {ν : Type} [Fintype ν] [DecidableEq ν] {w340002 : ν → ℕ}
    [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} (Λ : w.w889322 sc ν w340002 a w257478)
    (X X' : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (hX : ∀ γ, w369767 (X γ)) (g : w328301) (hg : ∀ γ, w205776 g (X γ) = X' γ) :
    g • Λ.v749107 X = Λ.v749107 X' := by
  show g • w381257 Finset.univ (fun γ => Λ.part γ (X γ)) = w381257 Finset.univ (fun γ => Λ.part γ (X' γ))
  rw [w093033]
  congr 1
  funext γ
  rw [Λ.eqv γ g (X γ) (hX γ), hg γ]

theorem w597915 (w : w178017 L) (p : v921748 L) {κ : Type} [Fintype κ] {w521566 : κ → ℕ} [∀ α, NeZero (w521566 α)]
    (w220291 : ∀ α, w131897 → w778835 w.D (w521566 α)) (hXs : ∀ α, w369767 (w220291 α)) (t : κ → ℝ≥0) (g : w328301) :
    g • w392675 w.W (fun α => w487558 p (w220291 α)) t = w392675 w.W (fun α => w487558 p (w205776 g (w220291 α))) t := by
  unfold w392675
  rw [w093033]
  congr 1
  funext α
  have hloc : Loc (w487558 p (w220291 α)) := by
    obtain ⟨I, hI⟩ := (hXs α).1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (w136914 (w.v072991 1) z)) (hI h)⟩
  rw [smul_comm, w700113 g hloc]
  rfl

theorem w500728 (w : w178017 L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : w131897 → w778835 w.D q}
    {Y : w131897 → w778835 w.D q'} (hXY : w369767 (v908891 X Y)) (u : ℤ) :
    v780494 (fun o => w.w623945 1 (w.w425505 1 X (fun o => (u : 𝓞 L) * w.w623945 1 Y o)) o ≠ w.w623945 1 X o + (u : 𝓞 L) * w.w623945 1 Y o) ≤
      (Fintype.card w.D : ℝ) * u.natAbs * q' / q := by
  have hX : w369767 X := (w250976.1 hXY).1
  have ht : Indep X (fun o => (u : 𝓞 L) * w136914 (w.v072991 1) (Y o)) :=
    (w250976.1 hXY).2.2.mono (w656511 X) (fun a b h => by simp only [h])
  have hB : ∀ o, w154501 (w.v072991 1) ((u : 𝓞 L) * w136914 (w.v072991 1) (Y o)) ≤ u.natAbs * q' := by
    intro o
    refine Finset.sup_le fun j _ => ?_
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, w577046, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ ((Int.natAbs_natCast _).trans_le (ZMod.val_lt (Y o j)).le)
  refine (w155340 (w.v072991 1) hX ht hB).trans (le_of_eq ?_)
  push_cast
  ring

theorem w690524 (w : w178017 L) (p : v921748 L) (f : w131897 → w637941 p.1.P) (hf : ∀ o, f o ∈ Set.range p.1.ι) :
    (Set.range f).ncard ≤ w147085 p ^ Fintype.card w.D := by
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.2.ne_zero⟩
  let F : (w.D → ZMod (p.1.P : ℕ)) → w637941 p.1.P :=
    fun v => ∑ j, ZMod.castHom (dvd_refl _) (w637941 p.1.P) (v j) * p.1.ι (w.ω j)
  have hsub : Set.range f ⊆ Set.range F := by
    rintro _ ⟨o, rfl⟩
    obtain ⟨a, ha⟩ := hf o
    refine ⟨fun j => ((w.ω.repr a j : ℤ) : ZMod (p.1.P : ℕ)), ?_⟩
    rw [← ha]
    conv_rhs => rw [← w.ω.sum_repr a]
    simp [F, map_sum, zsmul_eq_mul]
  calc (Set.range f).ncard ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ (Set.univ : Set (w.D → ZMod (p.1.P : ℕ))).ncard := by
        rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
    _ = w147085 p ^ Fintype.card w.D := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end w883580.Field.v690086.w993584.w864223
