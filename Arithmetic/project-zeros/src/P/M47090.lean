module

public import P.M18644
public import P.M12300

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v173046

open w357961 w357961.w080701 Classical

variable (p : ℕ) [Fact p.Prime] {M : w322504.{0} (w702044 p)}

theorem w666355 (γ : GL (Fin 2) (ZMod p)) (a b : Fin 3 → OnePoint (ZMod p)) (s s' : OnePoint (ZMod p))
    (hab : ∀ i, γ • a i = b i) (hs : γ • s = s') (z z' : OnePoint (ZMod p) → M.F)
    (hz : ∀ u, z' (γ • u) = z u) :
    v812354 p (Finset.univ.image b) z' s' = v812354 p (Finset.univ.image a) z s := by
  have w775088 : ∀ u : OnePoint (ZMod p), w357961.w080701.v343061 (K := w702044 p) p (γ • u) =
      (γ.map (algebraMap (ZMod p) (w702044 p))) • w357961.w080701.v343061 (K := w702044 p) p u :=
    fun u => OnePoint.map_smul (algebraMap (ZMod p) (w702044 p)) γ u
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (w357961.w080701.v343061 (K := w702044 p) p) (w357961.w080701.v343061 (K := w702044 p) p u) = u :=
    fun u => Function.leftInverse_invFun (w357961.w080701.v343061 (K := w702044 p) p).injective u
  have hN : (Finset.univ.image b).map (w357961.w080701.v343061 (K := w702044 p) p) =
      ((Finset.univ.image a).map (w357961.w080701.v343061 (K := w702044 p) p)).image
        ((γ.map (algebraMap (ZMod p) (w702044 p))) • ·) := by
    ext v
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, w775088]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, w775088]⟩
  unfold v812354
  rw [hN, ← hs, w775088, ← w678198 p ((Finset.univ.image a).map (w357961.w080701.v343061 (K := w702044 p) p))
    (fun v => z (Function.invFun (w357961.w080701.v343061 (K := w702044 p) p) v)) (w357961.w080701.v343061 (K := w702044 p) p s)
    (γ.map (algebraMap (ZMod p) (w702044 p)))]
  refine w771558 p _ _ _ _ fun v w573381 => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 w573381
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
  simp only [inv_smul_smul]
  rw [← w775088, hinv, hinv, hz]

theorem w935942 (hp : p ≠ 2) (z z' : OnePoint (ZMod p) → M.F)
    (h2 : z' ((2 : ZMod p) : OnePoint (ZMod p)) = z ((-1 : ZMod p) : OnePoint (ZMod p)))
    (h1 : z' ((1 : ZMod p) : OnePoint (ZMod p)) = z ((-2 : ZMod p) : OnePoint (ZMod p)))
    (h0 : z' ((0 : ZMod p) : OnePoint (ZMod p)) = z OnePoint.infty) :
    v812354 p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
        ((2 : ZMod p) : OnePoint (ZMod p))} z' OnePoint.infty =
      v812354 p {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} z
        ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have w376289 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h')
  have w088573 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have w304552 : (-2 : ZMod p) ≠ 0 := neg_ne_zero.2 w376289
  have w557112 : (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using w376289
  set γ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ w557112 with w228540
  have hγ : (γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![0, -2; 1, 0] := rfl
  have w721897 : γ • ((-1 : ZMod p) : OnePoint (ZMod p)) = ((2 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [w088573]
  have w341837 : γ • ((-2 : ZMod p) : OnePoint (ZMod p)) = ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [w304552, w376289]
  have w056674 : γ • (OnePoint.infty : OnePoint (ZMod p)) = ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_infty_eq_ite, hγ]
    simp
  have hγs : γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp
  let a : Fin 3 → OnePoint (ZMod p) :=
    ![((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty]
  let b : Fin 3 → OnePoint (ZMod p) :=
    ![((2 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), ((0 : ZMod p) : OnePoint (ZMod p))]
  have hab : ∀ i, γ • a i = b i := by
    intro i
    fin_cases i
    · exact w721897
    · exact w341837
    · exact w056674
  have hz : ∀ u, (fun v => z (γ⁻¹ • v)) (γ • u) = z u := fun u => by simp only [inv_smul_smul]
  have w137697 := w666355 p γ a b _ _ hab hγs z (fun v => z (γ⁻¹ • v)) hz
  have hA : Finset.univ.image a = {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)),
      OnePoint.infty} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, a, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  have hB : Finset.univ.image b = {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
      ((2 : ZMod p) : OnePoint (ZMod p))} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, b, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  rw [hA, hB] at w137697
  rw [← w137697]
  have w264240 : γ⁻¹ • ((2 : ZMod p) : OnePoint (ZMod p)) = ((-1 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 w721897.symm
  have hi1 : γ⁻¹ • ((1 : ZMod p) : OnePoint (ZMod p)) = ((-2 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 w341837.symm
  have w802658 : γ⁻¹ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := inv_smul_eq_iff.2 w056674.symm
  unfold v812354
  refine w771558 p _ _ _ _ fun v w573381 => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381
  have hinv : Function.invFun (w357961.w080701.v343061 (K := w702044 p) p) (w357961.w080701.v343061 (K := w702044 p) p u) = u :=
    Function.leftInverse_invFun (w357961.w080701.v343061 (K := w702044 p) p).injective u
  simp only [hinv]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · rw [h0, w802658]
  · rw [h1, hi1]
  · rw [h2, w264240]

end w920300.v173046
