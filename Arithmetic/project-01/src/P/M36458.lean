import P.M42459
import P.M99568
import P.M25815
import P.M54537
set_option autoImplicit false

open w249175.P.w538980 Matrix Module in
theorem w249175.P.w342267 (w296462 : w249175.w828721) (w641078 : w872523.w906669) (w125672 : w872523.w167898) (w314679 : w872523.w191386) (w171392 : w872523.w780492) (adj : w872523.w243231)
    (nm : w872523.w181703) : w249175.w221024 := by
  intro h e W c ε θ w457948 k fd lv y hy hl
  obtain ⟨a, rfl⟩ := w708886 y hl
  rcases h with _ | n
  · rw [Subsingleton.elim (v858588 a) 0]
    exact zero_mem _
  obtain ⟨R, sc, hb⟩ := nm.2.2 n
  have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
  have s : W ∈ w810138.w499241 (n + 1) := w457948.sg
  have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
  have g := gen w641078 w125672 w314679 w171392 adj nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
    (w700363 w457948 k fun s N n0 => (lv s N n0).imp fun U u =>
      ⟨u.1, fun a ha => (w296462 _ e W c ε θ w457948 k lv).2 s N U a n0 u.1 u.2.1 ha⟩) a (v473848 s hy)
  rw [← q.finrank_eq] at g
  have d0 : 0 < finrank ℚ k := finrank_pos
  have hC : w872523.w857491 99 R (finrank ℚ k) ≤ (2 * finrank ℚ k) ^ ack 7 (n + 1) :=
    (hb _ d0).trans (v952775 5 n _ (Nat.le_add_right 3 2) d0)
  generalize w872523.w857491 99 R (finrank ℚ k) = X at g hC
  generalize (2 * finrank ℚ k) ^ ack 7 (n + 1) = C at hC ⊢
  refine (AddSubgroup.closure_le (AddSubgroup.comap w396549 (AddSubgroup.closure
    {y' | w249175.w179820 W W C y' ∧ ∀ l ∈ w123946.w829584 _, y' l ∈ w123946.w829584 _}))).2
    (fun b hb => AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨?_, w978296 b⟩)) g
  obtain ⟨N, hN⟩ := w873203 (w872523.P.w515290.w881317 s) (w066893 s) w301611 hb.1
  have pd := ((w810138.w550940 _).1 W s).2.2.1
  refine ⟨N, w750059 s hb.1 hN fun x => (w098123 pd (w583767 s hb.1) x).trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · have t := hb.2.trans (Nat.cast_le.2 hC)
    generalize J (Fin (n + 1)) ℤ * (bᵀ * -J (Fin (n + 1)) ℤ * b) = M at t
    have : (w872523.v930430 ℝ M).trace = (M.trace : ℤ) := by simp only [trace, diag, map_apply, Int.cast_sum]
    rw [this]
    exact_mod_cast t
  · simpa using pd.posSemidef.dotProduct_mulVec_nonneg x
