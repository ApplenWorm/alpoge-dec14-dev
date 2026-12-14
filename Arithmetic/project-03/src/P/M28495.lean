module
public import P.M56336

@[expose] public section

noncomputable section

namespace w439130.w611278.v281166

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem w572532 (g : ℕ) : 2 ^ g ≤ w448245 g := by
  unfold w448245
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

private theorem w809566 (g : ℕ) : 2 ^ g ≤ w511739 g := by
  unfold w511739
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem w750427 (hM : 0 < M) {C : ℕ} (w307406 : w764859 g M C) (hC : 1 ≤ C)
    (a : w935068 g M) :
    w681483 (w131092 g M 1 (2 ^ g) 0 C 1) M 1 fun τ => w667951 M τ a := by
  refine w290310 hM w307406 hC le_rfl le_rfl one_pos _ (w252331 M a) (fun κ => w470528 κ a)
    (w343485 M a) (fun x => by rw [w025360, pow_one]) (fun Γ => ?_)
    fun κ => (w221390 hM (κ.1 a)).w830297 hM _
  rw [w446586 hM, Nat.cast_one, one_smul]

theorem w041875 (hM : 0 < M) {C : ℕ} (w307406 : w764859 g M C) (hC : 1 ≤ C)
    (f : Frame g M) :
    w681483 (w131092 g M (w111681 g) (w448245 g) (w316664 g) C (M ^ (2 * w957111 g))) M (w277345 g)
      fun τ => w593078 M τ f := by
  refine w290310 (k := w277345 g) hM w307406 hC (by unfold w277345; omega) (w572532 g)
    (pow_pos hM _) _ (w725268 M f) (fun κ => ((M : ℂ) ^ (2 * w957111 g)) • w139455 κ f)
    (w616626 M f) (w629404 M f) (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, w592080 hM, Nat.cast_pow]
  · rw [w139455, smul_comm]
    exact (w287035 hM (κ.1 ∘ f)).w830297 hM _

theorem w287283 (hM : 0 < M) {C : ℕ} (w307406 : w764859 g M C) (hC : 1 ≤ C)
    (E : Fin g → w935068 g M) :
    w681483 (w131092 g M (g + 2) (w511739 g) (w632552 g) C (M ^ g)) M (g + 2)
      fun τ => w652013 M τ E := by
  refine w290310 hM w307406 hC (by omega) (w809566 g) (pow_pos hM _) _ (w829896 M E)
    (fun κ => ((M : ℂ) ^ g) • w468989 κ E) (w740119 M E) (w556697 M E)
    (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, w828271 hM, Nat.cast_pow]
  · rw [w468989, smul_comm]
    exact (w353990 hM (κ.1 ∘ E)).w830297 hM _

end w439130.w611278.v281166
