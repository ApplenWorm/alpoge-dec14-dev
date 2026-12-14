module
public import P.M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w580041 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι × Fin d) :
    w921185 p K ι d n c ((w317477 p (fun _ : ι × Fin d => n) K l).coeff 0) =
      ∑ a : Fin d, C ((c l.2 a).coeff 0) * (w317477 p (fun _ : ι × Fin d => n) K (l.1, a)).coeff 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ m : ι × Fin d, (w317477 p (fun _ : ι × Fin d => 0) K m).coeff 0 = 0 := fun m => by
      simp [w317477]
    simp [h0]
  · have hX : (w317477 p (fun _ : ι × Fin d => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : v973332 fun _ : ι × Fin d => n) := by
      simp [w317477, hn]
      try rfl
    rw [hX, w921185, ev]
    erw [aeval_X]
    change WittVector.constantCoeff (∑ a : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]

theorem w851117 : w926291 := by
  intro p _ K _ _ ι _ _ d n c q
  have hb : ∀ m : ι × Fin d, w199037 p (fun _ : ι × Fin d => n) K (X m) =
      (w317477 p (fun _ : ι × Fin d => n) K m).coeff 0 ^ p ^ (n - 1) := fun m => by
    rw [w199037, aeval_X]
  rw [hb, map_pow, w580041, sum_pow_char_pow, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hb, mul_pow, w199037, aeval_C, algebraMap_eq, map_pow]

end w439130
