import P.M59894

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

theorem w500611 {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : w733343 k H a u) :
    ∃ (n : ℕ) (γ : Fin n → ℂ) (μ : Fin n → ℕ) (R : Fin n → ℂ[X]) (π : Equiv.Perm (Fin n)),
      Function.Injective γ ∧ (∀ i, γ i ≠ 0) ∧ ∑ i, μ i = k ∧ (∀ i, (R i).natDegree < μ i) ∧
      (∀ m, (u m : ℂ) = w321188 γ R m) ∧
      (∀ i, γ (π i) = starRingEnd ℂ (γ i) ∧ R (π i) = (R i).map (starRingEnd ℂ)) ∧
      ∀ i j, (∃ M : ℕ, 0 < M ∧ (γ i / γ j) ^ M = 1) → (γ i / γ j) ^ w558593 k = 1 := by
  classical
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, w795580, hστ, hinj, w713276, -, hμ, -, w740072, hD, -, w773064, -,
    hPe⟩ := w674023 hu
  have w404064 : σ D ≠ 0 := (map_ne_zero σ).2 hD
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin n → ℂ, ∀ i, γ i = σ (α i) := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin n → ℂ[X], ∀ i, R i = C (σ D)⁻¹ * (P i).map σ := ⟨_, fun _ => rfl⟩
  have w570326 : Function.Injective γ := fun i j h => hinj (σ.injective (by rw [← hγ, ← hγ, h]))
  have w248270 : ∀ i, γ i ≠ 0 := fun i => by rw [hγ]; exact (map_ne_zero σ).2 (w713276 i)
  have w914978 : ∀ i, (R i).natDegree < μ i := fun i => by
    rw [hR]
    exact (natDegree_C_mul_le _ _).trans_lt (natDegree_map_le.trans_lt (w773064 i))
  have w365541 : ∀ m, (u m : ℂ) = w321188 γ R m := by
    intro m
    have hσ := congrArg σ (hPe m)
    rw [map_mul, map_intCast, w357297] at hσ
    unfold w321188 at hσ ⊢
    simp only [hγ, hR, eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← hσ, ← mul_assoc, inv_mul_cancel₀ w404064, one_mul]
  choose w323966 w225445 w221263 using w740072
  have w632879 : ∀ x, τ (τ x) = x := fun x => σ.injective (by rw [hστ, hστ]; simp)
  have hinv : Function.Involutive w323966 := fun i => hinj (by rw [w225445, w225445, w632879])
  let π := Function.Involutive.toPerm w323966 hinv
  have w527515 : ∀ i, π (π i) = i := hinv
  have w552306 : ∀ i, γ (π i) = starRingEnd ℂ (γ i) := fun i => by
    rw [hγ, hγ]
    change σ (α (w323966 i)) = _
    rw [w225445, hστ]
  have w312296 : ∀ m, (u m : ℂ) = w321188 γ (fun i => (R (π i)).map (starRingEnd ℂ)) m := by
    intro m
    have h := congrArg (starRingEnd ℂ) (w365541 m)
    rw [map_intCast, w357297] at h
    rw [h]
    unfold w321188
    refine Fintype.sum_equiv π _ _ fun i => ?_
    simp only [w527515, w552306]
  have w307406 := w634522 ℂ k n γ (fun i => R i - (R (π i)).map (starRingEnd ℂ))
    w570326 w248270 (by
      rw [← hμ]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := w914978 i
      have h2 := w914978 (π i)
      have h3 : μ (π i) = μ i := w221263 i
      have h4 := natDegree_sub_le (R i) ((R (π i)).map (starRingEnd ℂ))
      have h5 : ((R (π i)).map (starRingEnd ℂ)).natDegree ≤ (R (π i)).natDegree :=
        natDegree_map_le
      omega)
    (fun m _ => by
      have h1 := w365541 m
      have h2 := w312296 m
      unfold w321188 at h1 h2 ⊢
      simp only [eval_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← h1, ← h2, sub_self])
  refine ⟨n, γ, μ, R, π, w570326, w248270, hμ, w914978, w365541, fun i => ⟨w552306 i, ?_⟩, ?_⟩
  · have h := w307406 (π i)
    simp only [w527515] at h
    exact sub_eq_zero.1 h
  · rintro i j ⟨M, hM, h⟩
    have hζ : (α i / α j) ^ w558593 k = 1 := w641232 w795580
      ⟨M, hM, σ.injective (by rw [map_pow, map_div₀, map_one, ← hγ, ← hγ, h])⟩
    rw [hγ, hγ, ← map_div₀, ← map_pow, hζ, map_one]


theorem w525631 {u : ℕ → ℤ} {n k L : ℕ} {γ : Fin n → ℂ} {μ : Fin n → ℕ}
    {R : Fin n → ℂ[X]} (π : Equiv.Perm (Fin n)) (hinj : Function.Injective γ)
    (w713276 : ∀ i, γ i ≠ 0) (hμ : ∑ i, μ i = k) (hR : ∀ i, (R i).natDegree < μ i)
    (hu : ∀ m, (u m : ℂ) = w321188 γ R m)
    (hπ : ∀ i, γ (π i) = starRingEnd ℂ (γ i) ∧ R (π i) = (R i).map (starRingEnd ℂ)) (hL : 0 < L)
    (w432456 : ∀ i j, (∃ M : ℕ, 0 < M ∧ (γ i / γ j) ^ M = 1) → (γ i / γ j) ^ L = 1) (r : ℕ) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u L r β Q ∧
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ w792472 β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ) := by
  classical
  set q : ℂ[X] := C (L : ℂ) * X + C (r : ℂ) with hq
  let G : ℂ → ℂ[X] := fun b =>
    ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), C (γ i ^ r) * (R i).comp q
  let B : Finset ℂ := (Finset.univ.image fun i => γ i ^ L).filter fun b => G b ≠ 0
  let e := B.equivFin.symm
  have w489823 : ∀ b ∈ B, G b ≠ 0 := fun b hb => (Finset.mem_filter.1 hb).2
  have w828949 : ∀ b ∈ B, ∃ i, γ i ^ L = b := fun b hb => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hb).1
    exact ⟨i, hi⟩
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), γ i ^ L ∈ Finset.univ.image fun i => γ i ^ L :=
    fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have w759487 : ∀ m : ℕ, (u (L * m + r) : ℂ) = ∑ b ∈ B, (G b).eval (m : ℂ) * b ^ m := by
    intro m
    have w220495 : ∀ i, (R i).eval ((L * m + r : ℕ) : ℂ) * γ i ^ (L * m + r) =
        (C (γ i ^ r) * (R i).comp q).eval (m : ℂ) * (γ i ^ L) ^ m := by
      intro i
      have w379370 : ((L * m + r : ℕ) : ℂ) = (L : ℂ) * m + r := by push_cast; ring
      rw [w379370, eval_mul, eval_C, eval_comp, hq, eval_add, eval_mul, eval_C, eval_C, eval_X,
        pow_add, pow_mul]
      ring
    have w423081 : ∀ b, ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b),
        (C (γ i ^ r) * (R i).comp q).eval (m : ℂ) * (γ i ^ L) ^ m = (G b).eval (m : ℂ) * b ^ m := by
      intro b
      rw [eval_finsetSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    calc (u (L * m + r) : ℂ) = ∑ i, (C (γ i ^ r) * (R i).comp q).eval (m : ℂ) * (γ i ^ L) ^ m := by
          rw [hu]; unfold w321188; exact Finset.sum_congr rfl fun i _ => w220495 i
      _ = ∑ b ∈ Finset.univ.image (fun i => γ i ^ L), (G b).eval (m : ℂ) * b ^ m := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          exact Finset.sum_congr rfl fun b _ => w423081 b
      _ = ∑ b ∈ B, (G b).eval (m : ℂ) * b ^ m := by
          refine (Finset.sum_filter_of_ne fun b _ hb => ?_).symm
          intro h0
          apply hb
          rw [h0, eval_zero, zero_mul]
  have w795580 : ∀ b ∈ B,
      (G b).natDegree + 1 ≤ ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ i := by
    intro b hb
    obtain ⟨i₀, hi₀⟩ := w828949 b hb
    have hle : ∀ i ∈ Finset.univ.filter (fun i => γ i ^ L = b),
        μ i ≤ ∑ j ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ j :=
      fun i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    have w094685 : q.natDegree ≤ 1 := natDegree_linear_le
    have hG : (G b).natDegree ≤ (∑ j ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ j) - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      have h1 := natDegree_C_mul_le (γ i ^ r) ((R i).comp q)
      have h2 : ((R i).comp q).natDegree ≤ (R i).natDegree :=
        natDegree_comp_le.trans ((Nat.mul_le_mul_left _ w094685).trans (by rw [mul_one]))
      have h3 := hR i
      have h4 := hle i hi
      omega
    have h5 := hle i₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩)
    have w911673 := hR i₀
    omega
  have hqc : q.map (starRingEnd ℂ) = q := by
    rw [hq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      map_natCast, Polynomial.map_natCast]
  have w327046 : ∀ b, G (starRingEnd ℂ b) = (G b).map (starRingEnd ℂ) := by
    intro b
    change (∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = starRingEnd ℂ b),
      C (γ i ^ r) * (R i).comp q) = (∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b),
        C (γ i ^ r) * (R i).comp q).map (starRingEnd ℂ)
    rw [Polynomial.map_sum]
    symm
    refine Finset.sum_equiv π (fun i => ?_) (fun i _ => ?_)
    · rw [Finset.mem_filter, Finset.mem_filter, (hπ i).1, ← map_pow]
      simp only [Finset.mem_univ, true_and]
      exact ((starRingEnd ℂ).injective.eq_iff).symm
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, hqc, (hπ i).1, (hπ i).2,
        map_pow]
  have w404728 : ∀ t, (e t : ℂ) ≠ 0 := fun t => by
    obtain ⟨i, hi⟩ := w828949 _ (e t).2
    rw [← hi]
    exact pow_ne_zero _ (w713276 i)
  refine ⟨B.card, fun t => (e t : ℂ), fun t => G (e t),
    ⟨fun t t' h => e.injective (Subtype.ext h), w404728, fun t => w489823 _ (e t).2, fun m => ?_⟩,
    ?_, ⟨w404728, fun t t' htt' M hM h => htt' ?_⟩, fun t => ?_⟩
  · rw [w759487 m]
    unfold w321188
    exact (Finset.sum_coe_sort B fun b => (G b).eval (m : ℂ) * b ^ m).symm.trans
      (Equiv.sum_comp e (fun b : B => (G b).eval (m : ℂ) * (b : ℂ) ^ m)).symm
  · calc ∑ t, ((G (e t)).natDegree + 1) = ∑ b ∈ B, ((G b).natDegree + 1) :=
          (Equiv.sum_comp e (fun b : B => (G b).natDegree + 1)).trans
            (Finset.sum_coe_sort B fun b => (G b).natDegree + 1)
      _ ≤ ∑ b ∈ B, ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ i := Finset.sum_le_sum w795580
      _ ≤ ∑ b ∈ Finset.univ.image (fun i => γ i ^ L),
            ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ i :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = k := by rw [Finset.sum_fiberwise_of_maps_to hmaps, hμ]
  · obtain ⟨i, hi⟩ := w828949 _ (e t).2
    obtain ⟨j, hj⟩ := w828949 _ (e t').2
    have h' : (γ i / γ j) ^ (L * M) = 1 := by
      simp only at h
      rw [pow_mul, div_pow, hi, hj, h]
    have h1 := w432456 i j ⟨L * M, Nat.mul_pos hL hM, h'⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (w713276 j)), hi, hj] at h1
    exact e.injective (Subtype.ext h1)
  · obtain ⟨i, hi⟩ := w828949 _ (e t).2
    have hmem : starRingEnd ℂ (e t : ℂ) ∈ B := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨π i, Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [(hπ i).1, ← map_pow, hi]
      · rw [w327046]
        exact (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).2 (w489823 _ (e t).2)
    refine ⟨e.symm ⟨_, hmem⟩, by simp, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact w327046 _

theorem w305472 : w118750 := by
  intro k H a u hu r _
  obtain ⟨n, γ, μ, R, π, hinj, w713276, hμ, hR, w365541, hπ, w432456⟩ := w500611 hu
  exact w525631 π hinj w713276 hμ hR w365541 hπ (Nat.factorial_pos _) w432456 r

end w439130.v447140.v204334
