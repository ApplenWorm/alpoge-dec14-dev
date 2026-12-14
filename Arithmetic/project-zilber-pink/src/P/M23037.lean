import P.M56348

set_option autoImplicit false
set_option pp.maxSteps 22
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w228282.w642562
open w230523 (v407895 w142498 w011396 v099498 w062698 w385834 v040221)

theorem w450410 (f1 : w230523.w459039) : w705812 := by
  intro ι _ _
  refine ⟨3 * (Fintype.card ι * Fintype.card ι + Fintype.card ι + 1), fun E J θ k _ w N T h hσ => ?_⟩
  classical
  haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  let G : (ι → ℤ) → (ι → ℤ) → ℂ := fun y b => w230523.w221971 (v407895 E (v099498 N y) (v099498 N b) / 2) * w062698 E (v099498 N (b + y)) θ w
  let F : (ι → ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) → (ι → Fin N) → ℂ := fun p a =>
    G ((of fun i j => ((p.1 i j).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) fun i => (p.2 i).cast
  obtain ⟨k', h1, h2, h3, h4⟩ := f1 k _ (fun p : (ι → Fin N) × (ι → Fin N) => v510590 E θ N w p.1 / v510590 E θ N w p.2)
    (insert 0 (Finset.univ.image fun p q => F p q.1 / F p q.2)) fun σ hk => by
      obtain ⟨u, b, H, -⟩ := hσ σ hk
      obtain ⟨s, hs⟩ := H N
      rw [Int.cast_natCast, div_self (Nat.cast_ne_zero.2 h.ne'), one_smul, one_smul] at hs
      have e : ∀ a, σ (v510590 E θ N w a) = s / w230523.w221971 (v407895 E (w011396 b) w / 2) * F (fun i j => u i j, v040221 N (N • b)) a := fun a => by
        have e1 := congrFun (w883849 (E := E) (v099498 N (N • b)) (v099498 N (u *ᵥ fun i => ((a i : ℕ) : ℤ))) θ) w
        have r1 : v040221 N (u *ᵥ fun i => ((a i : ℕ) : ℤ)) =
            v040221 N ((of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) := funext fun i => by
          simp only [v040221, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ZMod.intCast_zmod_cast]
        have r2 : v040221 N (N • b) = v040221 N fun i => (v040221 N (N • b) i).cast := funext fun i => (ZMod.intCast_zmod_cast _).symm
        rw [← w989142, w645941 h r1 r2, w601184 T h (a := N • b + u *ᵥ fun i => ((a i : ℕ) : ℤ)) (a' := (fun i => (v040221 N (N • b) i).cast) +
          (of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) (funext fun i =>
            (Int.cast_add _ _).trans ((congrArg₂ (· + ·) (congrFun r2 i) (congrFun r1 i)).trans (Int.cast_add _ _).symm)),
          w398467 h] at e1
        rw [v510590, hs, div_mul_eq_mul_div, mul_div_assoc]
        exact congrArg _ (eq_div_of_mul_eq (w335586 _) ((mul_comm _ _).trans e1))
      simp only [map_div₀, e]
      by_cases h0 : s / w230523.w221971 (v407895 E (w011396 b) w / 2) = 0
      · exact Finset.mem_insert.2 (.inl (funext fun q => by simp [h0]))
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun q => (mul_div_mul_left _ _ h0).symm⟩)
  refine ⟨k', h1, h2, h3.trans (Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans
    ((Nat.succ_le_succ Finset.card_image_le).trans ?_))), fun i j => h4 (i, j)⟩
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_mul, ← pow_add]
  rw [pow_mul, pow_succ ((N + 2) ^ 3)]
  have h5 : 2 * N ^ 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3)]
  have w911673 := Nat.pow_le_pow_left h5 (Fintype.card ι * Fintype.card ι + Fintype.card ι)
  have h7 : 0 < ((N + 2) ^ 3) ^ (Fintype.card ι * Fintype.card ι + Fintype.card ι) := by positivity
  have w376869 : 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]
  exact (Nat.add_le_add w911673 h7).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ w376869))

end w228282.w205746
