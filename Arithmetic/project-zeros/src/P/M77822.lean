module

public import P.M22798
public import P.M19182
public import P.M90820
public import P.M89008

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w083122
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w200914 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)]
    (w157548 : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (A : κ → w131897 → w778835 w.D q) (hA : w369767 fun o k => A k o)
    (E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun o i => E i o)
    (w129952 : Indep (fun o i => E i o) fun o k => A k o) :
    w369767 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E ((), i.2) o + w.w293067 P n (i.2 • w136914 (w.v072991 1) (A i.1 o))) := by
  have hrd : ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.w293067 P n (τ • a) =
      ((w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) a := by
    intro τ a
    rw [w178017.w293067, dif_pos hP]
    rfl
  rcases w157548 with w157548 | hcard
  ·
    let w528699 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ =>
      (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)
    have hb : Function.Bijective (w099053 (w.v072991 1) w528699) := w.w448164 hP n
    let c : ZMod q →+* ZMod ((P : ℕ) ^ n) := ZMod.castHom w157548 _
    let φ : (κ → w778835 w.D q) →+ (κ → w778835 w.D ((P : ℕ) ^ n)) :=
      { toFun := fun a k j => c (a k j)
        map_zero' := by
          funext k j
          simp
        map_add' := fun a b => by
          funext k j
          simp }
    have hφ : Function.Surjective φ := by
      intro y
      refine ⟨fun k j => (((y k j).val : ℕ) : ZMod q), funext fun k => funext fun j => ?_⟩
      show c _ = _
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hY : w369767 fun o => φ (fun k => A k o) := w369767.comp hA (w904530 φ hφ)
    have hR : w369767 fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.w293067 P n (i.2 • w136914 (w.v072991 1) (A i.1 o)) := by
      have h := w323099 (w.v072991 1) w528699 hb hY
      convert h using 1
      funext o i
      rw [hrd, w108667]
      simp only [w099053]
      refine Finset.sum_congr rfl fun j _ => ?_
      show _ = c (A i.1 o j) * _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hRA : w704569 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.w293067 P n (i.2 • w136914 (w.v072991 1) (A i.1 o)))
        (fun o k => A k o) := by
      intro o o' h
      funext i
      have h1 := congrFun h i.1
      simp only at h1
      simp only [h1]
    have hRE := (Indep.mono w129952 (w357961.w080701.w063112.w656511 _) hRA).symm
    have key := (Indep.w381272 hR hRE fun e =>
      Equiv.addLeft (fun i : κ × (L ≃ₐ[ℚ] L) => e ((), i.2))).1
    convert key using 1
    funext o i
    simp only [Equiv.coe_addLeft, Pi.add_apply]
  · rcases isEmpty_or_nonempty κ with hκ | w713276
    ·
      refine ⟨⟨∅, by intro o o' _; exact funext fun i => isEmptyElim i.1⟩, fun c => ?_⟩
      have hc : Fintype.card (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨c, fun f => funext fun i => isEmptyElim i.1⟩
      have w264725 : ∀ o, (fun i : κ × (L ≃ₐ[ℚ] L) =>
          E ((), i.2) o + w.w293067 P n (i.2 • w136914 (w.v072991 1) (A i.1 o))) = c :=
        fun o => funext fun i => isEmptyElim i.1
      simp only [v780494, w264725, Set.setOf_true, probReal_univ, hc]
      norm_num
    ·
      obtain ⟨w450000⟩ := w713276
      have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard
      let g : (κ → w778835 w.D q) → Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) :=
        fun a i => w.w293067 P n (i.2 • w136914 (w.v072991 1) (a w450000))
      have key := (Indep.w381272 hE w129952 fun a => Equiv.addRight (g a)).1
      let e1 : Unit ≃ κ :=
        { toFun := fun _ => w450000
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun k => Subsingleton.elim _ _ }
      let Φ : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
        Equiv.arrowCongr (Equiv.prodCongr e1 (Equiv.refl _)) (Equiv.refl _)
      have w362322 := w357961.w080701.w063112.w523873 key Φ
      convert w362322 using 1
      funext o i
      obtain ⟨k, τ⟩ := i
      obtain rfl := Subsingleton.elim k w450000
      rfl

end w920300.v476373.w083122
