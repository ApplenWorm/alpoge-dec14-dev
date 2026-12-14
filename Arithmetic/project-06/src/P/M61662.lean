import P.M51156

noncomputable section
namespace w439130.w777336
open MvPolynomial w439130.V w439130.V.w618655

namespace w057605

variable {K F ι : Type} [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F)

theorem w765690 {x : ι → K} {y : ι → F} (hxy : w440010 x y) {q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : aeval x q ≠ 0 := fun h => hq (hxy q h)

def w187654 (hxy : w440010 x y) : Subring K where
  carrier := {f | ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    refine ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
    rw [div_add_div _ _ (w765690 hxy hq) (w765690 hxy hq')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
def v080867 (f : K) : F :=
  if h : ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q then
    aeval y h.choose / aeval y h.choose_spec.choose else 0

theorem w927960 {x : ι → K} {y : ι → F} (hxy : w440010 x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : v080867 x y (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have h : ∃ p' q' : MvPolynomial ι ℤ, aeval y q' ≠ 0 ∧ aeval x p / aeval x q = aeval x p' / aeval x q' :=
    ⟨p, q, hq, rfl⟩
  unfold v080867
  rw [dif_pos h]
  obtain ⟨hq', he⟩ := h.choose_spec.choose_spec
  set p' := h.choose
  set q' := h.choose_spec.choose
  rw [div_eq_div_iff (w765690 hxy hq) (w765690 hxy hq')] at he
  have h0 : aeval y (p * q' - p' * q) = 0 := hxy _ (by rw [map_sub, map_mul, map_mul, he, sub_self])
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  rw [div_eq_div_iff hq' hq]
  exact h0.symm

def w699072 (hxy : w440010 x y) : w187654 x y hxy →+* F where
  toFun f := v080867 x y f
  map_one' := by
    have h := w927960 (p := 1) (q := 1) hxy (by simp)
    simpa using h
  map_zero' := by
    have h := w927960 (p := 0) (q := 1) hxy (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have w985840 : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change v080867 x y (aeval x p / aeval x q * (aeval x p' / aeval x q')) =
      v080867 x y (aeval x p / aeval x q) * v080867 x y (aeval x p' / aeval x q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, w927960 hxy w985840, w927960 hxy hq, w927960 hxy hq',
      map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have w985840 : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change v080867 x y (aeval x p / aeval x q + aeval x p' / aeval x q') =
      v080867 x y (aeval x p / aeval x q) + v080867 x y (aeval x p' / aeval x q')
    rw [div_add_div _ _ (w765690 hxy hq) (w765690 hxy hq'), ← map_mul, ← map_mul, ← map_mul,
      ← map_add, w927960 hxy w985840, w927960 hxy hq, w927960 hxy hq', div_add_div _ _ hq hq', map_add,
      map_mul, map_mul, map_mul]

def v779970 (hxy : w440010 x y) : v294081 K F := ⟨w187654 x y hxy, w699072 x y hxy⟩

theorem w787274 {x : ι → K} {y : ι → F} (hxy : w440010 x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : (v779970 x y hxy).val (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have hmem : aeval x p / aeval x q ∈ (v779970 x y hxy).A := ⟨p, q, hq, rfl⟩
  rw [v294081.val, dif_pos hmem]
  exact w927960 hxy hq

theorem v577747 {x : ι → K} {y : ι → F} (hx : gen x = ⊤) (hxy : w440010 x y) :
    Subfield.closure ((v779970 x y hxy).A : Set K) = ⊤ := by
  set S := Subfield.closure ((v779970 x y hxy).A : Set K)
  let L : IntermediateField ℚ K := S.toIntermediateField fun q => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S q
  have hL : gen x ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    refine Subfield.subset_closure ⟨X b, 1, by simp, by simp⟩
  rw [hx] at hL
  exact eq_top_iff.2 fun f _ => hL (IntermediateField.mem_top (x := f))

end w057605

open w057605 in
theorem w299412 : w057605 := by
  intro K F ι _ _ _ _ x y hx hxy
  refine ⟨v779970 x y hxy, fun b => ⟨X b, 1, by simp, by simp⟩, ?_, ?_, v577747 hx hxy⟩
  · funext b
    have h := w787274 (p := X b) (q := 1) hxy (by simp)
    simpa using h
  · rintro _ ⟨p, q, hq, rfl⟩ w573381
    rw [w787274 hxy hq] at w573381
    have hp : aeval y p ≠ 0 := fun h => w573381 (by rw [h, zero_div])
    exact ⟨q, p, hp, by rw [inv_div]⟩

end w439130.w777336
