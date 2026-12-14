module
public import P.M38405
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace w439130.w611278.Dual
namespace w510663
variable {E H : Type} [Field E] [Algebra w687479 E] [AddCommGroup H] (Θ : w510663 E H)

private theorem w065257 {l m : H} (hm : m ∈ Θ.H₀) : Θ.t l (Θ.r m) = Θ.r m := by
  obtain ⟨a, ha⟩ := Θ.const m hm
  rw [← ha, AlgEquiv.commutes]

private theorem w372563 (l m : H) :
    ∃ c : w687479ˣ, l ∈ Θ.H₀ → Θ.t l (Θ.r m) = algebraMap w687479 E c * Θ.r m := by
  by_cases hl : l ∈ Θ.H₀
  · obtain ⟨a, ha⟩ := Θ.const l hl
    obtain ⟨c, hc⟩ := Θ.w771766 m l
    obtain ⟨c', hc'⟩ := Θ.w771766 l m
    have ha0 : a ≠ 0 := by rintro rfl; exact Θ.w316633 l (by simp [← ha])
    have hc0 : c ≠ 0 := by rintro rfl; exact Θ.w316633 (m + l) (by simp [hc])
    have w911698 : c' ≠ 0 := by rintro rfl; exact Θ.w316633 (l + m) (by simp [hc'])
    refine ⟨Units.mk0 (c' / c) (div_ne_zero w911698 hc0), fun _ => ?_⟩
    rw [add_comm, hc', ← ha, AlgEquiv.commutes] at hc
    simp only [Algebra.smul_def] at hc
    have hA : algebraMap w687479 E a ≠ 0 := (map_ne_zero _).2 ha0
    have hC : algebraMap w687479 E c ≠ 0 := (map_ne_zero _).2 hc0
    rw [Units.val_mk0, map_div₀, div_mul_eq_mul_div, eq_div_iff hC]
    apply mul_left_cancel₀ hA
    linear_combination -hc
  · exact ⟨1, fun h => absurd h hl⟩

private def v137121 (l m : H) : w687479ˣ := (Θ.w372563 l m).choose

private theorem w244020 {l : H} (hl : l ∈ Θ.H₀) (m : H) :
    Θ.t l (Θ.r m) = algebraMap w687479 E (Θ.v137121 l m) * Θ.r m :=
  (Θ.w372563 l m).choose_spec hl

private theorem w878565 {l m : H} (hl : l ∈ Θ.H₀) {c : w687479}
    (h : Θ.t l (Θ.r m) = algebraMap w687479 E c * Θ.r m) : (Θ.v137121 l m : w687479) = c := by
  rw [Θ.w244020 hl] at h
  exact (algebraMap w687479 E).injective (mul_right_cancel₀ (Θ.w316633 m) h)

private theorem w926181 {l m : H} (hl : l ∈ Θ.H₀) :
    Θ.v137121 l m = 1 ↔ Θ.t l (Θ.r m) = Θ.r m := by
  constructor
  · intro h; rw [Θ.w244020 hl, h, Units.val_one, map_one, one_mul]
  · intro h; exact Units.val_eq_one.1 (Θ.w878565 hl (by rw [map_one, one_mul, h]))

private theorem w586560 {l l' : H} (hl : l ∈ Θ.H₀) (hl' : l' ∈ Θ.H₀) (m : H) :
    Θ.v137121 (l + l') m = Θ.v137121 l m * Θ.v137121 l' m := by
  refine Units.ext (Θ.w878565 (add_mem hl hl') ?_)
  rw [Θ.w476676, Θ.w244020 hl', map_mul, AlgEquiv.commutes, Θ.w244020 hl]
  simp only [Units.val_mul, map_mul]
  ring

private theorem w827379 {l : H} (hl : l ∈ Θ.H₀) (m m' : H) :
    Θ.v137121 l (m + m') = Θ.v137121 l m * Θ.v137121 l m' := by
  obtain ⟨c, hc⟩ := Θ.w771766 m m'
  refine Units.ext (Θ.w878565 hl ?_)
  have hcomm : Θ.t l (Θ.t m' (Θ.r m)) = Θ.t m' (Θ.t l (Θ.r m)) := by
    rw [← Θ.w476676, ← Θ.w476676, add_comm]
  rw [hc, Algebra.smul_def, map_mul, map_mul, AlgEquiv.commutes, hcomm, Θ.w244020 hl m, Θ.w244020 hl m',
    map_mul, AlgEquiv.commutes]
  simp only [Units.val_mul, map_mul]
  ring

private theorem w257705 {l : H} (hl : l ∈ Θ.H₀) (m : H) (n : ℕ) :
    Θ.v137121 (n • l) m = Θ.v137121 l m ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, Θ.w926181 Θ.H₀.zero_mem]
    have h0 : ∀ x, Θ.t 0 x = x := fun x => (Θ.t 0).injective (by rw [← Θ.w476676, add_zero])
    exact h0 _
  | succ n ih => rw [succ_nsmul, Θ.w586560 (nsmul_mem hl n) hl, ih, pow_succ]

private def v555613 (G : AddSubgroup H) (hG : G ≤ Θ.H₀) : AddSubgroup H where
  carrier := {m | ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m}
  zero_mem' := fun _ _ => Θ.w065257 Θ.H₀.zero_mem
  add_mem' := fun {m m'} hm hm' l hl => by
    have h1 := (Θ.w926181 (hG hl)).2 (hm l hl)
    have h2 := (Θ.w926181 (hG hl)).2 (hm' l hl)
    exact (Θ.w926181 (hG hl)).1 (by rw [Θ.w827379 (hG hl), h1, h2, one_mul])
  neg_mem' := fun {m} hm l hl => by
    have h1 := (Θ.w926181 (hG hl)).2 (hm l hl)
    have h0 : Θ.v137121 l (-m) * Θ.v137121 l m = 1 := by
      rw [← Θ.w827379 (hG hl), neg_add_cancel, Θ.w926181 (hG hl)]
      exact Θ.w065257 Θ.H₀.zero_mem
    exact (Θ.w926181 (hG hl)).1 (by rwa [h1, mul_one] at h0)

private def v908241 (m : H) : Multiplicative Θ.H₀ →* w687479ˣ :=
  MonoidHom.mk' (fun l : Multiplicative Θ.H₀ => Θ.v137121 ((Multiplicative.toAdd l : Θ.H₀) : H) m)
    (fun a b => Θ.w586560 (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2 m)

private def w423554 : H →+ Additive (Multiplicative Θ.H₀ →* w687479ˣ) :=
  AddMonoidHom.mk' (fun m => Additive.ofMul (Θ.v908241 m)) fun m m' =>
    congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      Θ.w827379 (Multiplicative.toAdd l).2 m m')

private def w588791 (l : Θ.H₀) : Multiplicative H →* w687479ˣ :=
  MonoidHom.mk' (fun m => Θ.v137121 l (Multiplicative.toAdd m)) (fun a b => Θ.w827379 l.2 _ _)

private theorem w945244 (m : H) : m ∈ Θ.w423554.ker ↔ m ∈ Θ.H₀ := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    refine Θ.right m fun l hl => (Θ.w926181 hl).1 ?_
    exact congrArg (fun f : Additive (Multiplicative Θ.H₀ →* w687479ˣ) =>
      (Additive.toMul f) (Multiplicative.ofAdd (⟨l, hl⟩ : Θ.H₀))) h
  · intro hm
    exact congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      (Θ.w926181 (Multiplicative.toAdd l).2).2 (Θ.w065257 hm))

private theorem w232091 (A : Type) [CommGroup A] [Finite A] :
    Nat.card (A →* w687479ˣ) = Nat.card A := by
  haveI : NeZero (Monoid.exponent A : w687479) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A w687479

private theorem w277356 [Finite H] :
    Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ ∧ Function.Surjective Θ.w423554 := by
  have hD : Nat.card (Additive (Multiplicative Θ.H₀ →* w687479ˣ)) = Nat.card Θ.H₀ := by
    rw [Nat.card_congr Additive.toMul, w232091, Nat.card_congr Multiplicative.toAdd]
  have w702062 : 0 < Nat.card Θ.H₀ := Nat.card_pos
  haveI : Finite (Additive (Multiplicative Θ.H₀ →* w687479ˣ)) :=
    Nat.finite_of_card_ne_zero (by rw [hD]; exact w702062.ne')
  have w441061 : Θ.w423554.ker = Θ.H₀ := AddSubgroup.ext Θ.w945244
  have hH : Nat.card Θ.H₀ * Θ.H₀.index = Nat.card H := Θ.H₀.card_mul_index
  have w974735 : Θ.H₀.index ≤ Nat.card Θ.H₀ := by
    have hk := AddSubgroup.index_ker Θ.w423554
    rw [w441061] at hk
    rw [hk, ← hD]
    exact Nat.card_le_card_of_injective (fun x => x.1) Subtype.val_injective
  have w800715 : Nat.card Θ.H₀ ≤ Θ.H₀.index := by
    let K : Subgroup (Multiplicative H) := AddSubgroup.toSubgroup Θ.H₀
    haveI : NeZero (Monoid.exponent (Multiplicative H) : w687479) :=
      ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    haveI : Finite (Multiplicative H →* w687479ˣ) := Nat.finite_of_card_ne_zero (by
      rw [w232091]; exact Nat.card_pos.ne')
    have hK : Nat.card (MonoidHom.domRestrictHom K w687479ˣ).ker = Θ.H₀.index := by
      rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    have hmem : ∀ l : Θ.H₀, Θ.w588791 l ∈ (MonoidHom.domRestrictHom K w687479ˣ).ker := fun l =>
      MonoidHom.mem_ker.2 (MonoidHom.ext fun x =>
        (Θ.w926181 l.2).2 (Θ.w065257 x.2))
    have hinj : Function.Injective fun l : Θ.H₀ =>
        (⟨Θ.w588791 l, hmem l⟩ : (MonoidHom.domRestrictHom K w687479ˣ).ker) := by
      intro l l' h
      have h' : ∀ m, Θ.v137121 l m = Θ.v137121 l' m := fun m =>
        DFunLike.congr_fun (congrArg Subtype.val h) (Multiplicative.ofAdd m)
      have hd : (l : H) - l' ∈ Θ.H₀ := sub_mem l.2 l'.2
      refine Subtype.ext (sub_eq_zero.1 (Θ.left _ hd fun m => (Θ.w926181 hd).1 ?_))
      have := Θ.w586560 hd l'.2 m
      rw [sub_add_cancel, h' m] at this
      exact mul_eq_right.1 this.symm
    rw [← hK]
    exact Nat.card_le_card_of_injective _ hinj
  have hidx : Θ.H₀.index = Nat.card Θ.H₀ := le_antisymm w974735 w800715
  have hcard : Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by rw [← hH, hidx]
  refine ⟨hcard, AddMonoidHom.surjective_of_card_ker_le_div _ ?_⟩
  rw [w441061, hcard, hD, Nat.mul_div_cancel _ w702062]

private theorem w546720 {G K : AddSubgroup H} (h : G ≤ K) :
    Nat.card G * G.relIndex K = Nat.card K := by
  rw [← Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]
  exact (G.addSubgroupOf K).card_mul_index

private theorem w945103 [Finite H] {G G' : AddSubgroup H} (h : Θ.w353623 G G') :
    Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G := by
  obtain ⟨hsq, hsurj⟩ := Θ.w277356
  let w234091 : Subgroup (Multiplicative Θ.H₀) := AddSubgroup.toSubgroup (G.addSubgroupOf Θ.H₀)
  haveI : NeZero (Monoid.exponent (Multiplicative Θ.H₀) : w687479) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  haveI : Finite (Multiplicative Θ.H₀ →* w687479ˣ) := Nat.finite_of_card_ne_zero (by
    rw [w232091]; exact Nat.card_pos.ne')
  let S := (MonoidHom.domRestrictHom w234091 w687479ˣ).ker
  have hG' : G' = (Subgroup.toAddSubgroup S).comap Θ.w423554 := by
    ext m
    rw [h.2 m, AddSubgroup.mem_comap, Additive.mem_toAddSubgroup, MonoidHom.mem_ker]
    constructor
    · intro hm
      exact MonoidHom.ext fun x => (Θ.w926181 (Multiplicative.toAdd (x : Multiplicative Θ.H₀)).2).2
        (hm _ x.2)
    · intro hm l hl
      exact (Θ.w926181 (h.1 hl)).1
        (DFunLike.congr_fun hm ⟨Multiplicative.ofAdd ⟨l, h.1 hl⟩, hl⟩)
  have hS : Nat.card S = G.relIndex Θ.H₀ := by
    rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    rfl
  have e₁ : G.relIndex Θ.H₀ * S.index = Nat.card Θ.H₀ := by
    rw [← hS, S.card_mul_index, w232091, Nat.card_congr Multiplicative.toAdd]
  have e₂ : Nat.card G' * S.index = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by
    rw [← hsq, ← G'.card_mul_index, hG', AddSubgroup.index_comap_of_surjective _ hsurj,
      Subgroup.index_toAddSubgroup]
  have e₃ := w546720 h.1
  have hj : 0 < S.index := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at e₁; exact Nat.card_pos.ne' e₁.symm
  apply Nat.eq_of_mul_eq_mul_right hj
  rw [e₂]
  nth_rw 1 [← e₃]
  rw [← e₁]
  ring

public theorem w579262 : w832784 := by
  intro E H _ _ _ _ Θ
  refine ⟨fun G hG => ⟨Θ.v555613 G hG, hG, fun m => Iff.rfl⟩,
    ⟨le_rfl, fun m => ⟨fun hm l _ => Θ.w065257 hm, Θ.right m⟩⟩,
    fun G G' h => ⟨fun m hm => (h.2 m).2 fun l _ => Θ.w065257 hm, Θ.w945103 h⟩, ?_⟩
  intro G₀ G₁ G₀' w315772 l hG₀ hG₁ hle hl hidx
  have hsub : w315772 ≤ G₀' := fun m hm => (hG₀.2 m).2 fun a ha => (hG₁.2 m).1 hm a (hle ha)
  have w059926 : w315772.relIndex G₀' = l := by
    have c₀ := Θ.w945103 hG₀
    have c₁ := Θ.w945103 hG₁
    have e₁ := AddSubgroup.relIndex_mul_relIndex G₀ G₁ Θ.H₀ hle hG₁.1
    have e₂ := w546720 hle
    have e₃ := w546720 hsub
    have hpos : 0 < Nat.card w315772 := Nat.card_pos
    rw [hidx] at e₁ e₂
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [e₃, c₀, c₁, ← e₁, ← e₂]
    ring
  refine ⟨hsub, w059926, ?_⟩
  have hnle : ¬ G₀' ≤ w315772 := fun h' =>
    hl.one_lt.ne' (by rw [← w059926]; exact AddSubgroup.relIndex_eq_one.2 h')
  obtain ⟨b, hb₀, hb₁⟩ := SetLike.not_le_iff_exists.1 hnle
  have w713276 : ¬ ∀ a ∈ G₁, Θ.t a (Θ.r b) = Θ.r b := fun h' => hb₁ ((hG₁.2 b).2 h')
  push_neg at w713276
  obtain ⟨a, ha, hab⟩ := w713276
  have w934672 : a ∈ Θ.H₀ := hG₁.1 ha
  refine ⟨a, ha, b, hb₀, Θ.v137121 a b, ?_, by rw [Algebra.smul_def]; exact Θ.w244020 w934672 b⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
  haveI := Fact.mk hl
  refine orderOf_eq_prime ?_ fun h1 => hab ((Θ.w926181 w934672).1 h1)
  have hmem : l • a ∈ G₀ := by
    have hi : (G₀.addSubgroupOf G₁).index = l := hidx
    have := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf G₁) ⟨a, ha⟩
    rw [hi] at this
    simpa using AddSubgroup.mem_addSubgroupOf.1 this
  rw [← Θ.w257705 w934672]
  exact (Θ.w926181 (nsmul_mem w934672 l)).2 ((hG₀.2 b).1 hb₀ _ hmem)

end w510663
end w439130.w611278.Dual
