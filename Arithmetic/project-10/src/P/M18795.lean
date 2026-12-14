module
public import P.M26446

public import P.M15497

@[expose] public section

namespace w387988

open CongruenceSubgroup Matrix
open scoped MatrixGroups

private lemma w322737 (N : ℕ) (g : SL(2, ℤ)) : g ∈ Gamma0 N ↔ (N : ℤ) ∣ g 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma w268662 (N : ℕ) :
    ((w851535 N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ), 1] := rfl

private lemma w109298 (N n : ℕ) :
    ((w851535 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ) * n, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ]
    change ((w851535 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((w851535 N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [ih, w268662]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma w908568 (N n : ℕ) (g : SL(2, ℤ)) :
    (w851535 N ^ n * g) 1 0 = (N : ℤ) * n * g 0 0 + g 1 0 := by
  change (((w851535 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
    (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
  rw [w109298]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma w073746 (N p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (hg : g ∈ Gamma0 N)
    (ha : ((g 0 0 : ℤ) : ZMod p) ≠ 0) : ∃ n : ℕ, w851535 N ^ n * g ∈ Gamma0 (p * N) := by
  obtain ⟨c, hc⟩ := (w322737 N g).1 hg
  set n : ℕ := (-(c : ZMod p) * ((g 0 0 : ℤ) : ZMod p)⁻¹).val with hn
  have hk : (p : ℤ) ∣ (n : ℤ) * g 0 0 + c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hn, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ ha, neg_add_cancel]
  refine ⟨n, ?_⟩
  rw [w322737, w908568, hc]
  obtain ⟨m, hm⟩ := hk
  exact ⟨m, by push_cast; linear_combination (N : ℤ) * hm⟩

private lemma w763007 (M : ℕ) : ModularGroup.T ∈ Gamma0 M := by
  rw [w322737, ModularGroup.coe_T]
  simp

private lemma w199637 (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (ha : ((g 0 0 : ℤ) : ZMod p) = 0) : (((ModularGroup.T * g) 0 0 : ℤ) : ZMod p) ≠ 0 := by
  have w557112 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hcast := congrArg (Int.cast : ℤ → ZMod p) w557112
  change (((((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
    (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℤ) : ZMod p) ≠ 0
  rw [ModularGroup.coe_T]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, one_mul]
  intro h
  push_cast at h hcast
  rw [ha, zero_add] at h
  rw [ha, h] at hcast
  simp at hcast

theorem w052299 : w504446 := by
  intro N p hp
  have := Fact.mk hp
  apply le_antisymm
  · refine sup_le ?_ ?_
    · intro g hg
      rw [w322737] at hg ⊢
      exact dvd_trans ⟨p, by push_cast; ring⟩ hg
    · rw [Subgroup.zpowers_le, w322737, w268662]
      simp
  · intro g hg
    set H := Gamma0 (p * N) ⊔ Subgroup.zpowers (w851535 N)
    have w573381 : ∀ n : ℕ, w851535 N ^ n ∈ H := fun n =>
      Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers _ n)
    have hG : ∀ x ∈ Gamma0 (p * N), x ∈ H := fun x hx => Subgroup.mem_sup_left hx
    by_cases ha : ((g 0 0 : ℤ) : ZMod p) = 0
    · have w137398 : ModularGroup.T * g ∈ Gamma0 N :=
        (Gamma0 N).mul_mem (w763007 N) hg
      obtain ⟨n, hn⟩ := w073746 N p _ w137398 (w199637 p g ha)
      have hg' : g = ModularGroup.T⁻¹ *
          ((w851535 N ^ n)⁻¹ * (w851535 N ^ n * (ModularGroup.T * g))) := by group
      rw [hg']
      exact H.mul_mem (H.inv_mem (hG _ (w763007 _)))
        (H.mul_mem (H.inv_mem (w573381 n)) (hG _ hn))
    · obtain ⟨n, hn⟩ := w073746 N p g hg ha
      have hg' : g = (w851535 N ^ n)⁻¹ * (w851535 N ^ n * g) := by group
      rw [hg']
      exact H.mul_mem (H.inv_mem (w573381 n)) (hG _ hn)

end w387988
