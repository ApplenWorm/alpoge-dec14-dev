import Mathlib
import P.M61624

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
open Polynomial

section w443735
variable {K : Type} [Field K] (v : Val K)

theorem w461923 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.w173738 _ _).trans (max_le ih (by simp))

theorem w579807 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using w461923 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast w461923 v (k + 1)

theorem w952039 {N : ℕ} {m : ℤ} (h0 : m ≠ 0) (h1 : m.natAbs ≤ N) : v.ν (N.factorial : K) ≤ v.ν (m : K) := by
  have d : m ∣ (N.factorial : ℤ) :=
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 h0) h1))
  obtain ⟨k, hk⟩ := d
  have : (N.factorial : K) = (m : K) * (k : K) := by exact_mod_cast congrArg (Int.cast : ℤ → K) hk
  rw [this, map_mul]
  exact (mul_le_mul_of_nonneg_left (w579807 v k) (v.ν.nonneg _)).trans (mul_one _).le

variable {n : ℕ} (L : w148367 n)

theorem w851661 : v.ν (w825663 L K).det ≤ 1 := by
  have e : (w825663 L K).det = (((w825663 L ℤ).det : ℤ) : K) := (Int.cast_det (w825663 L ℤ)).symm
  rw [e]; exact w579807 v _

theorem w659968 {c : ℕ} {b : ℝ} (ok : v364617 L v c b) : 1 ≤ b ∧ ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 * c → 1 ≤ b * v.ν (m : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := w851661 v L
  have f := w461923 v (2 * c).factorial
  have a0 := v.ν.nonneg (w825663 L K).det
  have w085608 := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg w085608 a0]
  refine ⟨?_, fun m h0 hm => ?_⟩
  · nlinarith [mul_le_one₀ f a0 a]
  · have := w952039 v h0 hm
    nlinarith [mul_le_mul_of_nonneg_right this a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (m : K))]

theorem w666541 {r : ℝ} {x : w295602 n K} (w575353 : 0 ≤ r) (hx : v080436 v r x) : w779333 v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact v660036 _ w575353 fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (w579807 v _) (v.ν.nonneg _) w575353).trans (mul_one r).le


theorem w251385 {r : ℝ} {A B : w427199 n K} (a : w779333 v r A) (b : w779333 v r B) : w779333 v r (A - B) := fun p q => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (v.w173738 _ _).trans (max_le (a p q) (by rw [AbsoluteValue.map_neg]; exact b p q))

variable [CharZero K]

theorem w548523 {b : ℝ} (w747348 : 1 ≤ b) {A : w427199 n K} (hA : w779333 v b A) {i j : ℤ}
    (hinv : 1 ≤ b * v.ν (((i - j : ℤ)) : K)) :
    w779333 v (b * b) (aeval A (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))) := by
  have w277002 : (0 : ℝ) ≤ b := by linarith
  have hp : 0 < v.ν (((i - j : ℤ)) : K) := by
    by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg (((i - j : ℤ)) : K)]
  rw [map_mul, map_sub, aeval_C, aeval_C, aeval_X]
  refine w779333.mul ?_ (w251385 v hA ?_) w277002 w277002
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_inv₀, map_intCast, map_inv₀]
      calc (v.ν (((i - j : ℤ)) : K))⁻¹ = (v.ν (((i - j : ℤ)) : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν (((i - j : ℤ)) : K))⁻¹ * (b * v.ν (((i - j : ℤ)) : K)) :=
          mul_le_mul_of_nonneg_left hinv (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    · simp; exact w277002
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_intCast]; exact (w579807 v j).trans w747348
    · simp; exact w277002

theorem w474574 {r : ℝ} (w575353 : 0 ≤ r) (A : w427199 n K) (s : Finset ℤ) (f : ℤ → ℚ[X])
    (h : ∀ j ∈ s, w779333 v r (aeval A (f j))) : w779333 v (r ^ s.card) (aeval A (∏ j ∈ s, f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w770000 : w779333 v 1 (1 : w427199 n K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, Finset.card_insert_of_notMem ha, pow_succ']
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) w575353 (pow_nonneg w575353 _)

theorem w767011 {A : w427199 n K} {μ : K} {y : w295602 n K} (hy : A *ᵥ y = μ • y) (p : ℚ[X]) :
    aeval A p *ᵥ y = aeval μ p • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval A) (C a * X ^ k) X, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih,
      map_mul (aeval μ) (C a * X ^ k) X, aeval_X, smul_smul, mul_comm]

def w475357 (I T : Finset ℤ) : ℚ[X] := ∑ i ∈ T, ∏ j ∈ I.erase i, (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))

theorem w090490 (I T : Finset ℤ) (hT : T ⊆ I) {i : ℤ} (hi : i ∈ I) :
    aeval ((i : ℤ) : K) (w475357 I T) = if i ∈ T then 1 else 0 := by
  classical
  simp only [w475357, map_sum, map_prod, map_mul, map_sub, aeval_C, aeval_X, map_inv₀, map_intCast]
  split_ifs with w941877
  · rw [Finset.sum_eq_single i]
    · refine Finset.prod_eq_one fun j hj => ?_
      have hj' : j ≠ i := (Finset.mem_erase.1 hj).1
      have : ((i - j : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hj'))
      rw [← Int.cast_sub]; exact inv_mul_cancel₀ this
    · intro b _ hb
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb, hi⟩) (by simp)
    · intro h; exact absurd w941877 h
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hb' : b ≠ i := fun e => w941877 (e ▸ hb)
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb', hi⟩) (by simp)

theorem w377612 {c : ℕ} {h : w295602 n K} (hz : w873665 L c h) {i : ℤ} (hi : i ∉ Set.Icc (-(c : ℤ)) c) {y : w295602 n K}
    (hy : y ∈ wt L h i) : y = 0 := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L K h).mulVecLin
  have d := ind.disjoint_biSup (x := (i : K)) (y := (Int.cast : ℤ → K) '' Set.Icc (-(c : ℤ)) c) (by
    rintro ⟨j, hj, e⟩; exact hi (Int.cast_injective e ▸ hj))
  rw [iSup_image] at d
  have e : (⨆ j ∈ Set.Icc (-(c : ℤ)) c, Module.End.eigenspace (ad L K h).mulVecLin (j : K)) = ⊤ := hz
  rw [e, disjoint_top] at d
  have : y ∈ (⊥ : Submodule K (w295602 n K)) := d ▸ hy
  simpa using this

end w443735

theorem w214379 : w681509 := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨w747348, hinv⟩ := w659968 v L ok
  have w277002 : (0 : ℝ) ≤ b := by linarith
  have hA : w779333 v b (ad L K h) := w666541 v L w277002 hb
  refine ⟨aeval (ad L K h) (w475357 (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [w475357, map_sum]
    refine Finset.sum_induction _ (w779333 v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg w277002])
      fun i hi => ?_
    have w894497 : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem w894497, Int.card_Icc]; omega
    have := w474574 v (mul_nonneg w277002 w277002) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have w187398 := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have w172974 := Finset.mem_Icc.1 w894497
      exact w548523 v w747348 hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [w767011 hy', w090490 _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := w377612 L hz (by simpa using hI) hy
      subst this; simp

end w581521.w608183
