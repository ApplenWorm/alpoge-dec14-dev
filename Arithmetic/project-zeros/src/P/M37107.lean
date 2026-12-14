module
public import P.M59972

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace w883580.Field

section Box
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def w578033 (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) : Finset O :=
  (Fintype.piFinset fun j => Finset.Ico (v j) (v j + Ω)).map
    ⟨b.equivFun.symm, b.equivFun.symm.injective⟩

end Box

namespace w844452
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem w271437 (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) (z : O) :
    z ∈ w578033 b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  unfold w578033
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    have key : b.repr (b.equivFun.symm x) j = x j := congrFun (b.equivFun.apply_symm_apply x) j
    rw [key]
    exact hx j
  · intro h
    exact ⟨b.equivFun z, fun j => h j, b.equivFun.symm_apply_apply z⟩

theorem w724587 (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) :
    (w578033 b v Ω).card = Ω ^ Fintype.card D := by
  unfold w578033
  rw [Finset.card_map, Fintype.card_piFinset]
  simp [Int.card_Ico]

theorem w688931 {b : Module.Basis D ℤ O} {y : O} {t : ℕ} (h : w154501 b y ≤ t) (j : D) :
    |b.repr y j| ≤ (t : ℤ) := by
  have h2 : (b.repr y j).natAbs ≤ w154501 b y :=
    Finset.le_sup (f := fun j => (b.repr y j).natAbs) (Finset.mem_univ j)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2.trans h

end w844452

namespace w358406
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : w358406 b c)
include hb

theorem w748762 {𝔞 : Ideal (𝓞 L)} (w197232 : 𝔞 ≠ ⊥) (a : 𝓞 L) (v : D → ℤ) (Ω t : ℕ)
    (ht : c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t) :
    ((((w578033 b v Ω).filter fun z => z - a ∈ 𝔞).card : ℝ) * Ideal.absNorm 𝔞) ≤
      ((Ω : ℝ) + 2 * t) ^ Fintype.card D := by
  haveI : Finite (𝓞 L ⧸ 𝔞) := Ideal.finiteQuotientOfFreeOfNeBot 𝔞 w197232
  haveI := Fintype.ofFinite (𝓞 L ⧸ 𝔞)
  obtain ⟨rep, hrep, hsize⟩ := hb.v153612 w197232
  have w721131 : ∀ r j, |b.repr (rep r) j| ≤ (t : ℤ) := fun r j =>
    w844452.w688931 (by exact_mod_cast (hsize r).trans ht) j
  have hN : Ideal.absNorm 𝔞 = Fintype.card (𝓞 L ⧸ 𝔞) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hinj : Set.InjOn (fun p : 𝓞 L × (𝓞 L ⧸ 𝔞) => p.1 + rep p.2)
      ↑(((w578033 b v Ω).filter fun z => z - a ∈ 𝔞) ×ˢ (Finset.univ : Finset (𝓞 L ⧸ 𝔞))) := by
    rintro ⟨z, r⟩ hz ⟨z', r'⟩ hz' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hz hz'
    simp only at h
    have hr : r = r' := by
      have e : Ideal.Quotient.mk 𝔞 (z + rep r) = Ideal.Quotient.mk 𝔞 (z' + rep r') := by rw [h]
      have w922698 : Ideal.Quotient.mk 𝔞 z = Ideal.Quotient.mk 𝔞 a := Ideal.Quotient.eq.mpr hz.1.2
      have hz2 : Ideal.Quotient.mk 𝔞 z' = Ideal.Quotient.mk 𝔞 a := Ideal.Quotient.eq.mpr hz'.1.2
      rw [map_add, map_add, w922698, hz2, hrep, hrep] at e
      exact add_left_cancel e
    subst hr
    rw [add_right_cancel h]
  have w102701 : (((w578033 b v Ω).filter fun z => z - a ∈ 𝔞) ×ˢ (Finset.univ : Finset (𝓞 L ⧸ 𝔞))).image
      (fun p : 𝓞 L × (𝓞 L ⧸ 𝔞) => p.1 + rep p.2) ⊆ w578033 b (fun j => v j - t) (Ω + 2 * t) := by
    intro x hx
    obtain ⟨⟨z, r⟩, hzr, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_product, Finset.mem_filter] at hzr
    rw [w844452.w271437]
    intro j
    have h1 := (w844452.w271437 b v Ω z).1 hzr.1.1 j
    have h2 := abs_le.1 (w721131 r j)
    simp only [map_add, Finsupp.add_apply]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcard := Finset.card_le_card w102701
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
    w844452.w724587] at hcard
  rw [hN]
  exact_mod_cast hcard

theorem w993434 {𝔞 : Ideal (𝓞 L)} (w197232 : 𝔞 ≠ ⊥) (a : 𝓞 L) (v : D → ℤ) (Ω t : ℕ)
    (ht : c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t) (w976298 : 2 * t ≤ Ω) :
    ((Ω : ℝ) - 2 * t) ^ Fintype.card D ≤
      (((w578033 b v Ω).filter fun z => z - a ∈ 𝔞).card : ℝ) * Ideal.absNorm 𝔞 := by
  haveI : Finite (𝓞 L ⧸ 𝔞) := Ideal.finiteQuotientOfFreeOfNeBot 𝔞 w197232
  haveI := Fintype.ofFinite (𝓞 L ⧸ 𝔞)
  obtain ⟨rep, hrep, hsize⟩ := hb.v153612 w197232
  have w721131 : ∀ r j, |b.repr (rep r) j| ≤ (t : ℤ) := fun r j =>
    w844452.w688931 (by exact_mod_cast (hsize r).trans ht) j
  have hN : Ideal.absNorm 𝔞 = Fintype.card (𝓞 L ⧸ 𝔞) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hinj : Set.InjOn (fun x : 𝓞 L => (x - rep (Ideal.Quotient.mk 𝔞 (x - a)),
      Ideal.Quotient.mk 𝔞 (x - a))) ↑(w578033 b (fun j => v j + t) (Ω - 2 * t)) := by
    intro x _ y _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [h2] at h1
    exact sub_left_injective h1
  have w102701 : (w578033 b (fun j => v j + t) (Ω - 2 * t)).image (fun x : 𝓞 L =>
      (x - rep (Ideal.Quotient.mk 𝔞 (x - a)), Ideal.Quotient.mk 𝔞 (x - a))) ⊆
      ((w578033 b v Ω).filter fun z => z - a ∈ 𝔞) ×ˢ (Finset.univ : Finset (𝓞 L ⧸ 𝔞)) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_product, Finset.mem_filter]
    refine ⟨⟨?_, ?_⟩, Finset.mem_univ _⟩
    · rw [w844452.w271437] at hx ⊢
      intro j
      have h1 := hx j
      have h2 := abs_le.1 (w721131 (Ideal.Quotient.mk 𝔞 (x - a)) j)
      rw [map_sub b.repr x (rep (Ideal.Quotient.mk 𝔞 (x - a))), Finsupp.sub_apply]
      push_cast [Nat.cast_sub w976298] at h1
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_sub, hrep, sub_sub_cancel, sub_self]
  have hcard := Finset.card_le_card w102701
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
    w844452.w724587] at hcard
  have e : ((Ω : ℝ) - 2 * t) = ((Ω - 2 * t : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub w976298]
    ring
  rw [e, hN]
  exact_mod_cast hcard

end w358406

end w883580.Field
