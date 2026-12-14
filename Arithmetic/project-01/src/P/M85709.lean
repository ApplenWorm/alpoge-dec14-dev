module

public import P.M93039
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497.w211573
open Polynomial
open scoped NNReal

variable {E N : Type*} [Field E] [Field N] [Algebra E N] [FiniteDimensional E N]
  {w : Valuation N ℝ≥0}

private theorem w744838 (x : w.valuationSubring) :
    reduce w (x : N) = IsLocalRing.residue _ x := by
  unfold reduce
  split_ifs with h
  · rfl
  · exact absurd ((w.mem_valuationSubring_iff _).1 x.2) h

private theorem w337919 {x : w.valuationSubring}
    (hx : IsLocalRing.residue _ x = 0) : w (x : N) < 1 := by
  rw [← w744838] at hx
  exact (w582239 ((w.mem_valuationSubring_iff _).1 x.2)).1 hx

private theorem w720739 {x z : N} (hx : w x ≤ 1) (hz : w z ≤ 1) : w (x - z) ≤ 1 :=
  (w.map_sub x z).trans (max_le hx hz)

private theorem w818793 {ι F : Type*} [FunLike F N N] [RingHomClass F N N] (φ : F)
    (S : Finset ι) (a : ι → N) (n : ℕ) :
    φ ((∏ q ∈ S, (X - C (a q))).coeff n) = (∏ q ∈ S, (X - C (φ (a q)))).coeff n := by
  change (φ : N →+* N) _ = _
  rw [← coeff_map, Polynomial.map_prod]
  simp

private theorem w997048 {ι : Type*} (S : Finset ι) (a : ι → N) (ha : ∀ q, w (a q) ≤ 1) :
    ∏ q ∈ S, (X - C (a q)) = (∏ q ∈ S, (X - C (⟨a q, (w.mem_valuationSubring_iff _).2 (ha q)⟩ :
      w.valuationSubring))).map w.valuationSubring.subtype := by
  simp [Polynomial.map_prod]

private theorem w839874 {ι : Type*} (S : Finset ι) (a : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (n : ℕ) : w ((∏ q ∈ S, (X - C (a q))).coeff n) ≤ 1 := by
  rw [w997048 S a ha, coeff_map]
  exact (w.mem_valuationSubring_iff _).1 (Subtype.property _)

private theorem w028353 {ι : Type*} (S : Finset ι) (a b : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (hb : ∀ q, w (b q) ≤ 1)
    (hab : ∀ q ∈ S, reduce w (a q) = reduce w (b q)) (n : ℕ) :
    w ((∏ q ∈ S, (X - C (a q))).coeff n - (∏ q ∈ S, (X - C (b q))).coeff n) < 1 := by
  rw [w997048 S a ha, w997048 S b hb, coeff_map, coeff_map, ← map_sub,
    ValuationSubring.coe_subtype]
  apply w337919
  rw [map_sub, sub_eq_zero, ← coeff_map, ← coeff_map, Polynomial.map_prod, Polynomial.map_prod]
  refine congrArg (fun P : (w507421 w)[X] => P.coeff n) (Finset.prod_congr rfl fun q hq => ?_)
  simp only [Polynomial.map_sub, map_X, map_C]
  rw [← w744838, ← w744838]
  exact congrArg (fun c => X - C c) (hab q hq)

private theorem w478094 {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (w190203 : q0 ∈ S) (h0 : w (y - a q0) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).eval y) < 1 := by
  classical
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [← Finset.mul_prod_erase S (fun q => y - a q) w190203, map_mul, map_prod]
  exact (mul_le_of_le_one_right zero_le
    (Finset.prod_le_one fun q _ => w720739 hy1 (ha q))).trans_lt h0

private theorem w943279 {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (w190203 : q0 ∈ S) (h0 : w (y - a q0) < 1)
    (w713276 : ∀ q ∈ S, q ≠ q0 → ¬ w (y - a q) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).derivative.eval y) = 1 := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, ← Finset.add_sum_erase S _ w190203]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_sub,
    eval_X, eval_C]
  have main : w (∏ q ∈ S.erase q0, (y - a q)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun q hq => ?_
    exact le_antisymm (w720739 hy1 (ha q))
      (not_lt.1 (w713276 q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)))
  have w433116 : w (∑ q ∈ S.erase q0, ∏ b ∈ S.erase q, (y - a b)) < 1 := by
    refine w.map_sum_lt one_ne_zero fun q hq => ?_
    rw [← Finset.mul_prod_erase (S.erase q) (fun b => y - a b)
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hq).symm, w190203⟩), map_mul, map_prod]
    exact (mul_le_of_le_one_right zero_le
      (Finset.prod_le_one fun b _ => w720739 hy1 (ha b))).trans_lt h0
  rw [w.map_add_eq_of_lt_left (main ▸ w433116), main]
theorem w409677 {y : N} (hy1 : w y ≤ 1) (hy : ∀ ι ∈ w967193 E w, ι y = y) :
    ∃ P : N[X], (∀ i, w (P.coeff i) ≤ 1 ∧ (∀ ι ∈ w967193 E w, ι (P.coeff i) = P.coeff i) ∧
      ∀ ρ ∈ w546601 E w, w (ρ (P.coeff i) - P.coeff i) < 1) ∧
      w (P.eval y) < 1 ∧ w (P.derivative.eval y) = 1 := by
  classical
  let F : w568470 E w → N := fun q => w272950 E w q y
  have w203289 : ∀ q, w (F q) ≤ 1 := fun q => ((w434521 q) y).trans_le hy1
  have hFI : ∀ q, ∀ ι ∈ w967193 E w, ι (F q) = F q := fun q => w152219 hy (w434521 q)
  let one : w568470 E w := QuotientGroup.mk (⟨1, (w546601 E w).one_mem⟩ : w546601 E w)
  have w313712 : F one = y := (w806529 (w546601 E w).one_mem hy).trans (AlgEquiv.one_apply y)
  have : Nonempty (w568470 E w) := ⟨one⟩
  let r : w568470 E w → w507421 w := fun q => reduce w (F q)
  have w752278 : ∀ p q, r p = r q ↔ w (F p - F q) < 1 := fun p q =>
    w437367 (w203289 p) (w203289 q)
  let w996693 : w568470 E w → w568470 E w := fun q => Function.invFun r (r q)
  have w829616 : ∀ q, r (w996693 q) = r q := fun q => Function.invFun_eq ⟨q, rfl⟩
  let S : Finset (w568470 E w) := Finset.univ.image w996693
  have w735577 : ∀ q, w996693 q ∈ S := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hS : ∀ q ∈ S, w996693 q = q := by
    intro q hq
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    change Function.invFun r (r (w996693 p)) = Function.invFun r (r p)
    rw [w829616]
  have hinj : ∀ p ∈ S, ∀ q ∈ S, r p = r q → p = q := by
    intro p hp q hq h
    rw [← hS p hp, ← hS q hq]
    change Function.invFun r (r p) = Function.invFun r (r q)
    rw [h]
  have w190203 : w996693 one ∈ S := w735577 one
  have h0 : w (y - F (w996693 one)) < 1 := by
    have h := (w752278 _ _).1 (w829616 one)
    rwa [w313712, ← neg_sub, Valuation.map_neg] at h
  have w713276 : ∀ q ∈ S, q ≠ w996693 one → ¬ w (y - F q) < 1 := by
    intro q hq w076740 h
    refine w076740 (hinj q hq _ w190203 ?_)
    rw [w829616, w752278, w313712, ← neg_sub, Valuation.map_neg]
    exact h
  refine ⟨∏ q ∈ S, (X - C (F q)), fun i => ⟨w839874 S F w203289 i, fun ι hι => ?_,
    fun ρ hρ => ?_⟩, w478094 w203289 hy1 w190203 h0, w943279 w203289 hy1 w190203 h0 w713276⟩
  · rw [w818793]
    simp only [fun q => hFI q ι hι]
  · let ρ' : w546601 E w := ⟨ρ, hρ⟩
    have w813691 : ∀ q, ρ (F q) = F (ρ' • q) := fun q => w194988 hρ q hy
    let t : w568470 E w → w568470 E w := fun q => w996693 (ρ' • q)
    have ht : Set.InjOn t S := by
      intro p hp q hq h
      have h1 := congrArg r h
      change r (w996693 (ρ' • p)) = r (w996693 (ρ' • q)) at h1
      rw [w829616, w829616, w752278, ← w813691, ← w813691, ← map_sub, hρ] at h1
      exact hinj p hp q hq ((w752278 p q).2 h1)
    have himage : S.image t = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun q _ => w735577 _)
        (Finset.card_image_of_injOn ht).ge
    have w063764 : ∏ q ∈ S, (X - C (F (t q))) = ∏ q ∈ S, (X - C (F q)) := by
      rw [← Finset.prod_image (f := fun q => X - C (F q)) ht, himage]
    rw [w818793, ← w063764]
    simp only [w813691]
    exact w028353 S _ _ (fun q => w203289 _) (fun q => w203289 _)
      (fun q _ => (w829616 (ρ' • q)).symm) i

end w439130.w611278.v274497.w211573
