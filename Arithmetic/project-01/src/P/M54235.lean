import P.M71333
import P.M06258

noncomputable section
namespace w439130.v819083
open w439130.V w439130.V.v817492 w439130.w906888 w439130.w906888.w487073
open MvPolynomial Height w439130.V.w618655 w439130.V.w618655.w450958
open Fintype (card)
open w439130.v274497 (w588642 w718181 v319926)
variable {F : Type} [Field F]

private theorem w135651 {σ ι R : Type} [CommRing R] [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (φ : σ → MvPolynomial ι R) (p : MvPolynomial σ ℤ) (j : ι) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval φ), ite_mul]

private theorem w918350 {σ ι : Type} (φ : σ → MvPolynomial ι ℤ) (y : ι → F) (p : MvPolynomial σ ℤ) :
    aeval y (aeval φ p) = aeval (fun l => aeval y (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

variable {σ ν : Type} {n : ℕ} (e : ν ≃ Fin n)

private def w768146 : σ ⊕ ν → σ ⊕ Fin (n + 1) := Sum.map id fun j => (e j).castSucc

private theorem w478030 : Function.Injective (w768146 (σ := σ) e) :=
  Sum.map_injective.2 ⟨Function.injective_id, Fin.castSucc_injective _ |>.comp e.injective⟩

private theorem w620258 (l : σ ⊕ ν) : w768146 e l ≠ .inr (Fin.last n) := by
  rcases l with s | j
  · simp [w768146]
  · simp [w768146, Fin.castSucc_ne_last]

private theorem w315326 [Fintype σ] [Fintype ν] {M : Type} [AddCommMonoid M] (F : σ ⊕ Fin (n + 1) → M) :
    ∑ l, F l = ∑ l, F (w768146 e l) + F (.inr (Fin.last n)) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_castSucc, w768146, Sum.map_inl, Sum.map_inr, id]
  rw [← e.sum_comp (fun k => F (.inr k.castSucc)), add_assoc]

private def w384898 (c : ν → ℤ) (l : σ ⊕ ν) : MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  X (w768146 e l) - C (Sum.elim (fun _ => 0) c l)

private def w354294 (c : ν → ℤ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Fin (n + 1) → MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  Fin.lastCases (motive := fun _ => MvPolynomial (σ ⊕ Fin (n + 1)) ℤ) (X (.inr (Fin.last n)) - 1)
    fun k => aeval (w384898 e c) (ρ (e.symm k))

private def w244943 (c : ν → ℤ) (x : σ ⊕ ν → F) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun s => x (.inl s)) (Fin.lastCases (motive := fun _ => F) 1 fun k => x (.inr (e.symm k)) + c (e.symm k))

private def w737286 (v : σ → σ ⊕ ν → F) (s : σ) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun t => v s (.inl t)) (Fin.lastCases (motive := fun _ => F) 0 fun k => v s (.inr (e.symm k)))

private theorem w282024 (c : ν → ℤ) (x : σ ⊕ ν → F) (l : σ ⊕ ν) :
    w244943 e c x (w768146 e l) = x l + (Sum.elim (fun _ => 0) c l : ℤ) := by
  rcases l with s | j <;> simp [w244943, w768146]

private theorem w842638 (v : σ → σ ⊕ ν → F) (s : σ) (l : σ ⊕ ν) :
    w737286 e v s (w768146 e l) = v s l := by
  rcases l with t | j <;> simp [w737286, w768146]

private theorem w029416 (c : ν → ℤ) (x : σ ⊕ ν → F) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (w244943 e c x) (aeval (w384898 e c) p) = aeval x p := by
  have h : (fun l => aeval (w244943 e c x) (w384898 e c l)) = x :=
    funext fun l => by simp [w384898, w282024]
  rw [w918350, h]

private theorem w783595 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) (l : σ ⊕ ν) :
    pderiv (w768146 e l) (aeval (w384898 e c) p) = aeval (w384898 e c) (pderiv l p) := by
  rw [w135651]
  simp [w384898, pderiv_X, Pi.single_apply, (w478030 e).eq_iff]

private theorem w445388 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (Fin.last n)) (aeval (w384898 (σ := σ) e c) p) = 0 := by
  rw [w135651]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [w384898, pderiv_X, (w620258 e l).symm]

private theorem w198064 {τ : Type} (i : τ) {m : ℤ} (hm : m.natAbs ≤ 1) :
    v992012 1 (X i - C m : MvPolynomial τ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X i).le ((totalDegree_C m).le.trans zero_le_one)), ?_⟩
  have h := w187810 (X i : MvPolynomial τ ℤ) (-C m)
  rw [w423254, ← sub_eq_add_neg] at h
  have hX : w526300 (X i : MvPolynomial τ ℤ) = 1 := (w289370 (Finsupp.single i 1) 1).trans Int.natAbs_one
  have hC : w526300 (C m : MvPolynomial τ ℤ) = m.natAbs := by rw [C_apply, w289370]
  change w526300 _ ≤ 2 ^ 1
  omega

private theorem w302445 {τ κ : Type} {g : ℕ} {p : MvPolynomial τ ℤ} (hp : p.totalDegree ≤ g)
    (Q : τ → MvPolynomial κ ℤ) (hQ : ∀ i, v992012 1 (Q i)) : (aeval Q p).totalDegree ≤ g := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  simpa using (w225877 p hp Q hQ hd).1

theorem w310780 : w566677 := by
  classical
  intro F _ _ g σ ν _ _ _ _ ρ x v hg hρ hT hx
  obtain ⟨w579418, w557112, w573381, w441061⟩ := hT
  set e := Fintype.equivFin ν
  set c : ν → ℤ := fun j => if x (.inr j) = 0 then 1 else 0 with hc
  have hshift : ∀ l, v992012 1 (w384898 (σ := σ) e c l) := by
    intro l
    refine w198064 _ ?_
    rcases l with s | j
    · simp
    · simp only [Sum.elim_inr, hc]
      split_ifs <;> simp
  refine ⟨w354294 e c ρ, w244943 e c x, w737286 e v, w768146 e, fun i => ?_,
    ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩, fun l => ?_, rfl, ?_, fun l hl => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      have h := w198064 (τ := σ ⊕ Fin (card ν + 1)) (.inr (Fin.last _)) (m := 1) (by simp)
      rw [C_1] at h
      simp only [w354294, Fin.lastCases_last]
      exact ⟨h.1.trans hg, w586498 (by omega) h⟩
    | cast k =>
      simp only [w354294, Fin.lastCases_castSucc]
      exact ⟨w302445 (hρ _).1 _ hshift, w586498 (by omega) (w459499 (hρ _) _ hshift)⟩
  · cases i using Fin.lastCases with
    | last => simp [w354294, w244943]
    | cast k =>
      simp only [w354294, Fin.lastCases_castSucc, w029416]
      exact w579418 _
  · rw [Matrix.det_succ_row _ (Fin.last _), Fin.sum_univ_castSucc]
    have w908846 : ∀ j, aeval (w244943 e c x) (pderiv (.inr j) (w354294 e c ρ (Fin.last _))) =
        if j = Fin.last _ then 1 else 0 := by
      intro j
      simp [w354294, pderiv_X, Pi.single_apply, eq_comm]
    have w150941 : (Matrix.of fun i j => aeval (w244943 e c x) (pderiv (.inr j) (w354294 e c ρ i))).submatrix
        (Fin.last _).succAbove (Fin.last _).succAbove =
        (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).submatrix e.symm e.symm := by
      ext i j
      have hj : (Sum.inr j.castSucc : σ ⊕ Fin (card ν + 1)) = w768146 e (.inr (e.symm j)) := by simp [w768146]
      simp only [Fin.succAbove_last, Matrix.submatrix_apply, Matrix.of_apply, w354294, Fin.lastCases_castSucc]
      rw [hj, w783595, w029416]
    simp only [Matrix.of_apply] at w150941 ⊢
    simp only [w908846, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      mul_one, w150941, Matrix.det_submatrix_equiv_self, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact w557112
  · simp [w737286, w573381]
  · cases i using Fin.lastCases with
    | last =>
      rw [w315326 e]
      simp [w354294, w737286, pderiv_X, fun l => (w620258 e l).symm]
    | cast k =>
      rw [w315326 e]
      simp only [w354294, Fin.lastCases_castSucc, w783595, w029416, w842638,
        w445388, map_zero, mul_zero, add_zero]
      exact w441061 s _
  · rcases l with s | k
    · simpa [w244943] using hx s
    · cases k using Fin.lastCases with
      | last => simp [w244943]
      | cast k => by_cases h : x (.inr (e.symm k)) = 0 <;> simp [w244943, hc, h]
  · rw [w315326 e]
    have hlast : w244943 e c x (.inr (Fin.last _)) = 1 := by simp [w244943]
    rw [hlast, logHeight₁_one, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [w282024]
    rcases l with s | j
    · simp
    · by_cases h : x (.inr j) = 0 <;> simp [hc, h]
  · refine ⟨?_, fun s => w842638 e v s l⟩
    rw [w282024]
    rcases l with s | j
    · simp
    · simp [hc, hl]

end w439130.v819083
