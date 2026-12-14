module
public import P.M39175

@[expose] public section

noncomputable section

namespace w439130.w611278

section Alternating

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {n : ℕ}

private theorem w815915 (φ : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) (c : Fin n → R)
    (w : M) (T : Finset (Fin n)) (a : Fin n) (ha : a ∉ T) :
    φ (Function.update (fun j => if j ∈ T then v j + c j • w else v j) a w) =
      φ (Function.update v a w) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    have hab : a ≠ b := fun h => ha (h ▸ Finset.mem_insert_self _ _)
    have ha' : a ∉ T := fun h => ha (Finset.mem_insert_of_mem h)
    have key : (fun j => if j ∈ insert b T then v j + c j • w else v j) =
        Function.update (fun j => if j ∈ T then v j + c j • w else v j) b (v b + c b • w) := by
      funext j
      by_cases hj : j = b
      · subst hj; simp
      · simp [Finset.mem_insert, hj]
    rw [key, Function.update_comm hab.symm, φ.map_update_add, φ.map_update_smul,
      φ.map_update_update _ hab, smul_zero, add_zero]
    have hb' : (Function.update (fun j => if j ∈ T then v j + c j • w else v j) a w) b = v b := by
      rw [Function.update_of_ne hab.symm]; simp [hb]
    rw [← hb', Function.update_eq_self, ih ha']

private theorem w978525 (φ : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) (c : Fin n → R)
    (w : M) (T : Finset (Fin n)) :
    φ (fun j => if j ∈ T then v j + c j • w else v j) =
      φ v + ∑ k ∈ T, c k • φ (Function.update v k w) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    have key : (fun j => if j ∈ insert b T then v j + c j • w else v j) =
        Function.update (fun j => if j ∈ T then v j + c j • w else v j) b (v b + c b • w) := by
      funext j
      by_cases hj : j = b
      · subst hj; simp
      · simp [Finset.mem_insert, hj]
    have hb' : (fun j => if j ∈ T then v j + c j • w else v j) b = v b := by simp [hb]
    rw [key, φ.map_update_add, φ.map_update_smul, w815915 φ v c w T b hb,
      ← hb', Function.update_eq_self, ih, Finset.sum_insert hb]
    abel

private theorem w301444 (φ : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) (c : Fin n → R)
    (w : M) :
    φ (fun j => v j + c j • w) = φ v + ∑ k, c k • φ (Function.update v k w) := by
  simpa using w978525 φ v c w Finset.univ

private theorem w175260 (φ : M [⋀^Fin (n + 1)]→ₗ[R] N) (u : Fin (n + 2) → M)
    (k : Fin (n + 1)) :
    φ (Function.update (fun j => u j.succ) k (u 0)) =
      ((-1 : R) ^ (k : ℕ)) • φ (fun j => u (k.succ.succAbove j)) := by
  have h : (fun j => u (k.succ.succAbove j)) =
      Function.update (fun j => u j.succ) k (u 0) ∘ (Fin.cycleRange k).symm := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.cycleRange_symm_zero]
    · simp [Fin.cycleRange_symm_succ, Fin.succ_succAbove_succ]
  rw [h, φ.map_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R, smul_smul]
  push_cast
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end Alternating

private theorem w141878 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] (a b : K')
    (hb : b ≠ 0) :
    b • KaehlerDifferential.D L' K' (a / b) =
      KaehlerDifferential.D L' K' a + (-(a / b)) • KaehlerDifferential.D L' K' b := by
  have h := (KaehlerDifferential.D L' K').leibniz (a / b) b
  rw [div_mul_cancel₀ _ hb] at h
  rw [h, neg_smul]
  abel

theorem w711548 : w512048 := by
  intro g L' K' _ _ _ f hf
  have w239453 : f 0 ^ g • exteriorPower.ιMulti K' g
      (fun j : Fin g => KaehlerDifferential.D L' K' (f j.succ / f 0)) =
      exteriorPower.ιMulti K' g
        (fun j : Fin g => f 0 • KaehlerDifferential.D L' K' (f j.succ / f 0)) := by
    rw [AlternatingMap.map_smul_univ]
    simp
  rw [pow_succ', mul_smul, w239453]
  simp only [w141878 _ _ hf]
  rw [w301444, smul_add, Finset.smul_sum]
  unfold w439020
  rw [Fin.sum_univ_succ]
  cases g with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 2
  | succ n =>
    congr 1
    · simp
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [w175260 (exteriorPower.ιMulti K' (n + 1))
        (fun j => KaehlerDifferential.D L' K' (f j)) k, smul_smul, smul_smul]
      congr 1
      rw [Fin.val_succ, pow_succ]
      field_simp

end w439130.w611278
