module

public import P.M47534
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497.w211573
open Polynomial
open scoped NNReal

variable {N : Type*} [Field N] (w : Valuation N ℝ≥0)

abbrev w507421 := IsLocalRing.ResidueField ↥w.valuationSubring

def reduce (x : N) : w507421 w :=
  if h : w x ≤ 1 then IsLocalRing.residue _ ⟨x, (w.mem_valuationSubring_iff x).2 h⟩ else 0

variable {w}

theorem w962499 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x + y) = reduce w x + reduce w y := by
  unfold reduce
  rw [dite_eq_left (w.map_add_le hx hy), dite_eq_left hx, dite_eq_left hy, ← map_add]
  rfl

theorem w524716 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x * y) = reduce w x * reduce w y := by
  have hxy : w (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  unfold reduce
  rw [dite_eq_left hxy, dite_eq_left hx, dite_eq_left hy, ← map_mul]
  rfl

theorem w715107 : reduce w (1 : N) = 1 := by
  unfold reduce
  rw [dite_eq_left (by simp), ← map_one (IsLocalRing.residue w.valuationSubring)]
  rfl

theorem w724538 {ι : Type*} (s : Finset ι) (f : ι → N) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    reduce w (∑ i ∈ s, f i) = ∑ i ∈ s, reduce w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold reduce
    rw [Finset.sum_empty, Finset.sum_empty, dite_eq_left (by simp)]
    exact map_zero (IsLocalRing.residue w.valuationSubring)
  | insert a s w994966 ih =>
    have hs : ∀ i ∈ s, w (f i) ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert w994966, Finset.sum_insert w994966,
      w962499 (h a (Finset.mem_insert_self a s)) (w.map_sum_le hs), ih hs]

theorem w582239 {x : N} (hx : w x ≤ 1) : reduce w x = 0 ↔ w x < 1 := by
  unfold reduce
  rw [dite_eq_left hx, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem w705053 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x - y) = reduce w x - reduce w y := by
  rw [eq_sub_iff_add_eq, ← w962499 (w.map_sub_le hx hy) hy, sub_add_cancel]

theorem w437367 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w x = reduce w y ↔ w (x - y) < 1 := by
  rw [← sub_eq_zero, ← w705053 hx hy, w582239 (w.map_sub_le hx hy)]

variable {E : Type*} [Field E] [Algebra E N]

variable (E w) in
private def w971585 : Submonoid N where
  carrier := {x | w x ≤ 1 ∧ ∀ ι ∈ w967193 E w, ι x = x}
  one_mem' := ⟨by simp, fun ι _ => map_one ι⟩
  mul_mem' {x y} hx hy := by
    refine ⟨?_, fun ι hι => ?_⟩
    · rw [map_mul]; exact mul_le_one' hx.1 hy.1
    · rw [map_mul, hx.2 ι hι, hy.2 ι hι]

private def w134874 (q : w568470 E w) : w971585 (E := E) (w := w) →* w507421 w where
  toFun x := reduce w (w272950 E w q x)
  map_one' := by simp only [OneMemClass.coe_one, map_one]; exact w715107
  map_mul' x y := by
    simp only [Submonoid.coe_mul, map_mul]
    rw [w524716] <;> rw [w434521 q]
    exacts [x.2.1, y.2.1]

variable [FiniteDimensional E N]

private theorem w398386 :
    Function.Injective (w134874 (E := E) (w := w)) := by
  intro q q' w985840
  set σ := w272950 E w q
  set σ' := w272950 E w q'
  have hσ : σ ∈ w546601 E w := w434521 q
  have hσ' : σ' ∈ w546601 E w := w434521 q'
  have hτ : σ⁻¹ * σ' ∈ w967193 E w := by
    refine w532948 (mul_mem (inv_mem hσ) hσ') fun x hx hxI => ?_
    have w418967 : reduce w (σ x) = reduce w (σ' x) :=
      DFunLike.congr_fun w985840 ⟨x, hx, hxI⟩
    rw [w437367 (by rw [hσ]; exact hx) (by rw [hσ']; exact hx)] at w418967
    have hx' : x = σ⁻¹ (σ x) := (AlgEquiv.symm_apply_apply σ x).symm
    calc w ((σ⁻¹ * σ') x - x) = w (σ⁻¹ (σ' x - σ x)) := by
          congr 1
          rw [map_sub σ⁻¹, AlgEquiv.mul_apply, ← hx']
      _ = w (σ x - σ' x) := by rw [inv_mem hσ, Valuation.map_sub_swap]
      _ < 1 := w418967
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  exact hτ


theorem w305669 (t : w568470 E w → w507421 w) (ht : t ≠ 0) :
    ∃ x, w x ≤ 1 ∧ (∀ ι ∈ w967193 E w, ι x = x) ∧
      ∑ q, t q * reduce w (w272950 E w q x) ≠ 0 := by
  by_contra w713276
  push Not at w713276
  have hind := (linearIndependent_monoidHom (w971585 (E := E) (w := w)) (w507421 w)).comp _
    w398386
  refine ht (funext fun q => Fintype.linearIndependent_iff.1 hind t (funext fun x => ?_) q)
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact w713276 x.1 x.2.1 x.2.2

theorem w351115 {y : N} (hy : ∀ ι ∈ w967193 E w, ι y = y) :
    ∃ z, (∀ ρ ∈ w546601 E w, ρ z = z) ∧ w z = w y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, fun ρ _ => map_zero ρ, rfl⟩
  have hwy : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy0
  have w107972 : ∀ q, w (w272950 E w q y / y) = 1 := fun q => by
    rw [map_div₀, w434521 q, div_self hwy]
  set t : w568470 E w → w507421 w := fun q => reduce w (w272950 E w q y / y)
  have ht : t ≠ 0 := fun h => by
    have h1 := congr_fun h (QuotientGroup.mk 1)
    simp only [t, Pi.zero_apply] at h1
    rw [w582239 (w107972 _).le, w107972 _] at h1
    exact lt_irrefl _ h1
  obtain ⟨x, hx, hxI, hsum⟩ := w305669 t ht
  have hyx : ∀ ι ∈ w967193 E w, ι (y * x) = y * x := fun ι hι => by
    rw [map_mul, hy ι hι, hxI ι hι]
  refine ⟨trace E w (y * x), fun ρ hρ => w674668 hyx hρ, ?_⟩
  have w220495 : ∀ q ∈ (Finset.univ : Finset (w568470 E w)),
      w (w272950 E w q y / y * w272950 E w q x) ≤ 1 := fun q _ => by
    rw [map_mul, w107972 q, one_mul, w434521 q]; exact hx
  have w157548 : trace E w (y * x) / y = ∑ q, w272950 E w q y / y * w272950 E w q x := by
    simp only [trace, map_mul, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hle : w (trace E w (y * x) / y) ≤ 1 := by rw [w157548]; exact w.map_sum_le w220495
  have w418967 : reduce w (trace E w (y * x) / y) ≠ 0 := by
    rw [w157548, w724538 _ _ w220495]
    refine fun h => hsum ?_
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [w524716 (w107972 q).le (by rw [w434521 q]; exact hx)]
  have w313712 : w (trace E w (y * x) / y) = 1 :=
    le_antisymm hle (not_lt.1 fun h => w418967 ((w582239 hle).2 h))
  rwa [map_div₀, div_eq_one_iff_eq hwy] at w313712

theorem w950084 {c : N} (w906234 : ∀ ι ∈ w967193 E w, ι c = c)
    (w643909 : ∀ ρ ∈ w546601 E w, w (ρ c - c) < 1) :
    ∃ z, (∀ ρ ∈ w546601 E w, ρ z = z) ∧ w (z - c) < 1 := by
  have ht : (fun _ => 1 : w568470 E w → w507421 w) ≠ 0 := fun h => by
    simpa using congr_fun h (QuotientGroup.mk 1)
  obtain ⟨u, hu, w560246, hsum⟩ := w305669 _ ht
  have w220495 : ∀ q ∈ (Finset.univ : Finset (w568470 E w)), w (w272950 E w q u) ≤ 1 :=
    fun q _ => by rw [w434521 q]; exact hu
  have hle : w (trace E w u) ≤ 1 := w.map_sum_le w220495
  have w418967 : reduce w (trace E w u) ≠ 0 := by
    rw [trace, w724538 _ _ w220495]
    simpa only [one_mul] using hsum
  have w313712 : w (trace E w u) = 1 :=
    le_antisymm hle (not_lt.1 fun h => w418967 ((w582239 hle).2 h))
  have hT : trace E w u ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [w313712]; exact one_ne_zero)
  have hcu : ∀ ι ∈ w967193 E w, ι (c * u) = c * u := fun ι hι => by
    rw [map_mul, w906234 ι hι, w560246 ι hι]
  refine ⟨trace E w (c * u) / trace E w u, fun ρ hρ => ?_, ?_⟩
  · rw [map_div₀, w674668 hcu hρ, w674668 w560246 hρ]
  have hdiff : trace E w (c * u) / trace E w u - c =
      (∑ q, (w272950 E w q c - c) * w272950 E w q u) / trace E w u := by
    have hsum' : ∑ q, (w272950 E w q c - c) * w272950 E w q u =
        trace E w (c * u) - c * trace E w u := by
      simp only [trace, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsum', sub_div, mul_div_assoc, div_self hT, mul_one]
  rw [hdiff, map_div₀, w313712, div_one]
  refine w.map_sum_lt one_ne_zero fun q _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (by rw [w434521 q]; exact hu)).trans_lt
    (w643909 _ (w434521 q))

end w439130.w611278.v274497.w211573
