import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.w624951.v532899
open Polynomial Matrix Finset Function IntermediateField
variable {B S κ : Type} [CommRing B] [CommRing S] [Fintype κ] [DecidableEq κ] {d : ℕ}
def v888293 (p : B[X]) (i j : Fin d) : B := if i.1 + 1 < d then (if j.1 = i + 1 then p.coeff d else 0) else -p.coeff j
theorem w454079 {p : B[X]} (l : p.natDegree ≤ d) (f : B →+* S) {x : S} (h : p.eval₂ f x = 0) (i : Fin d) :
    ∑ j, f (v888293 p i j) * x ^ j.1 = f (p.coeff d) * x * x ^ i.1 := by
  unfold v888293
  split_ifs with c
  · rw [sum_eq_single ⟨_, c⟩ (fun j _ o => by rw [if_neg fun e => o (Fin.ext e), map_zero, zero_mul]) (by simp), if_pos rfl, pow_succ']
    ring
  · rw [eval₂_eq_sum_range' f (Nat.lt_succ_of_le l), sum_range_succ, sum_range] at h
    simp only [map_neg, neg_mul, sum_neg_distrib]
    rw [mul_assoc, ← pow_succ', show i.1 + 1 = d by omega]
    exact neg_eq_of_add_eq_zero_right h
def w863670 (p : B[X]) (d : ℕ) (i : κ) : Matrix (κ → Fin d) (κ → Fin d) B :=
  of fun ν μ => if μ = Function.update ν i (μ i) then v888293 p (ν i) (μ i) else 0
theorem w124349 {p : B[X]} (l : p.natDegree ≤ d) (f : B →+* S) {x : κ → S} {i : κ} (h : p.eval₂ f (x i) = 0) :
    (w863670 p d i).map f *ᵥ (fun ν => ∏ k, x k ^ (ν k).1) = (f (p.coeff d) * x i) • fun ν => ∏ k, x k ^ (ν k).1 := funext fun ν => by
  have e : ∀ j, ∏ k, x k ^ (Function.update ν i j k).1 = x i ^ j.1 * ∏ k ∈ univ.erase i, x k ^ (ν k).1 := fun j => by
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    exact congrArg _ (prod_congr rfl fun k m => by rw [Function.update_of_ne (ne_of_mem_erase m)])
  change ∑ μ, f (if μ = Function.update ν i (μ i) then v888293 p (ν i) (μ i) else 0) * ∏ k, x k ^ (μ k).1 = _
  refine (Fintype.sum_of_injective (Function.update ν i) (update_injective ν i) (fun j => f (v888293 p (ν i) j) * x i ^ j.1 *
    ∏ k ∈ univ.erase i, x k ^ (ν k).1) _ (fun μ m => ?_) fun j => ?_).symm.trans ?_
  · rw [if_neg fun o => m ⟨_, o.symm⟩, map_zero, zero_mul]
  · rw [Function.update_self, if_pos rfl, e, mul_assoc]
  · rw [← sum_mul, w454079 l f h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← e, Function.update_eq_self]
theorem w100542 {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree) {r : ℕ} (b : ∀ i, |f.coeff i| ≤ r) {N : ℕ}
    (hN : Fintype.card (Bool → Fin f.natDegree) = N) : ∃ R : ℤ[X], (∀ (m : ℕ) (a b : ℤ), (m : ℤ) ∣ f.eval a → (m : ℤ) ∣ f.eval b →
      (m : ℤ) ∣ R.eval (a - b)) ∧ (∀ (U : ℕ) (h : ℤ), h.natAbs ≤ U → (R.eval h).natAbs ≤ N.factorial * (U + 2 * r) ^ N) ∧
      ∀ h : ℤ, R.eval h = 0 → h.natAbs ≤ N * (2 * r) := by
  have e : ∀ (i : Bool) ν μ, |w863670 f f.natDegree i ν μ| ≤ r := fun i ν μ => by
    simp only [w863670, v888293, of_apply]
    split_ifs <;> simp [b, -coeff_natDegree]
  obtain ⟨M, hM⟩ : ∃ M, M = w863670 f f.natDegree true - w863670 f f.natDegree false := ⟨_, rfl⟩
  have e2 : ∀ ν μ, |M ν μ| ≤ 2 * r := fun ν μ => hM ▸ (abs_sub _ _).trans (by linarith [e true ν μ, e false ν μ])
  refine ⟨M.charpoly, fun m a b p q => ?_, fun U h l => ?_, fun h z => ?_⟩ <;> rw [eval_charpoly] at *
  · have k := fun i => w124349 (p := f) le_rfl (Int.castRingHom (ZMod m)) (x := fun k => Int.castRingHom _ (cond k a b)) (i := i)
      ((eval₂_at_apply _ _).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 (by cases i; exacts [q, p])))
    generalize w573381 : (fun ν : Bool → Fin f.natDegree => ∏ k, Int.castRingHom (ZMod m) (cond k a b) ^ (ν k).1) = v at k
    have z : (Int.castRingHom (ZMod m)).mapMatrix (scalar _ (a - b) - M) *ᵥ v = 0 := by
      rw [hM, map_sub, map_sub _ (w863670 _ _ _), sub_mulVec, sub_mulVec, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, k, k,
        scalar_apply, diagonal_map (map_zero _), hf.coeff_natDegree]
      ext ν
      simp [mulVec_diagonal, sub_mul]
    have := congrFun (congrArg (adjugate ((Int.castRingHom (ZMod m)).mapMatrix (scalar _ (a - b) - M)) *ᵥ ·) z) fun _ => ⟨0, hd⟩
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero, ← RingHom.map_det, ← w573381] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 (by simpa using this)
  · have := Matrix.det_le (abv := AbsoluteValue.abs) (A := scalar _ h - M) (x := (U + 2 * r : ℤ)) fun ν μ => (abs_sub _ _).trans
      (add_le_add (by
        rw [scalar_apply, diagonal_apply]
        split_ifs
        exacts [(Int.natCast_natAbs h).ge.trans (Int.ofNat_le.2 l), by simp]) (e2 ν μ))
    rw [hN, nsmul_eq_mul, AbsoluteValue.abs_apply, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  · obtain ⟨v, v0, z⟩ := exists_mulVec_eq_zero_iff.2 z
    obtain ⟨i, -, m⟩ := exists_max_image univ (fun i => |v i|) ⟨fun _ => ⟨0, hd⟩, mem_univ _⟩
    have p : 0 < |v i| := (ne_iff.1 v0).elim fun j o => (abs_pos.2 o).trans_le (m j (mem_univ j))
    have k := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul univ _ _ fun j o => (abs_mul (M i j) (v j)).trans_le
      (mul_le_mul (e2 i j) (m j o) (abs_nonneg _) (by positivity)))
    have y := congrFun z i
    rw [sub_mulVec, Pi.sub_apply, scalar_apply, mulVec_diagonal, Pi.zero_apply, sub_eq_zero] at y
    rw [show ∑ j, M i j * v j = h * v i from y.symm, card_univ, hN, nsmul_eq_mul, abs_mul, ← mul_assoc, ← Int.natCast_natAbs h] at k
    exact_mod_cast le_of_mul_le_mul_right k p
theorem w670872 {T : Set ℂ} (h : ∀ z ∈ T, IsIntegral ℚ z ∧ ∀ w, aeval w (minpoly ℚ z) = 0 → w ∈ T) : IsGalois ℚ (adjoin ℚ T) := by
  have := isAlgebraic_adjoin fun z m => (h z m).1
  have : Normal ℚ (adjoin ℚ T) := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, minpoly_eq x ▸
    splits_of_mem_adjoin ℚ ℂ (fun z m => ⟨(h z m).1, splits_of_splits (IsAlgClosed.splits _) fun w o =>
      subset_adjoin ℚ T ((h z m).2 w (aeval_eq_zero_of_mem_rootSet o))⟩) x.2⟩
  exact ⟨⟩
theorem w395834 {θ : ℂ} (h : IsIntegral ℚ θ) {T : Set ℂ} (k : ∀ i ≤ Module.finrank ℚ ℚ⟮θ⟯, θ ^ i ∈ T) :
    ∀ z ∈ ℚ⟮θ⟯, z ∈ Submodule.span ℚ T := fun z m => by
  obtain ⟨f, l, e⟩ := (adjoin.powerBasis h).exists_eq_aeval ⟨z, m⟩
  rw [show z = aeval θ f from (congrArg ℚ⟮θ⟯.val e).trans (aeval_algHom_apply ℚ⟮θ⟯.val _ f).symm, aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i o => Submodule.smul_mem _ _ (Submodule.subset_span (k i ((Nat.le_of_lt_succ (mem_range.1 o)).trans
    (l.le.trans (adjoin.powerBasis h).finrank.ge))))
end w399838.w624951.v532899
