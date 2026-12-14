module
public import P.M32268
public import P.M03016

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988

namespace w377743

theorem w323788 (J q M R C : ℕ) (x : ℝ) (hx : 0 < x) (w255358 : q * R ≤ M)
    (hR : x ^ ((J : ℝ) - 1 - 1 / 2) ≤ C * R) (hM : (M : ℝ) ≤ (4 * x) ^ J)
    (hC : (4 : ℝ) ^ J * C ≤ Real.sqrt x) : (q : ℝ) ≤ x ^ 2 := by
  have hy : 0 < x ^ ((J : ℝ) - 1 - 1 / 2) := Real.rpow_pos_of_pos hx _
  have e1 : x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
      Real.rpow_one]
  have hxJ : x ^ J = x ^ ((J : ℝ) - 1 - 1 / 2) * (x * Real.sqrt x) := by
    rw [e1, ← Real.rpow_add hx, ← Real.rpow_natCast]
    congr 1
    ring
  have w288103 : (q : ℝ) * R ≤ M := by exact_mod_cast w255358
  have w819175 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have h1 : (q : ℝ) * x ^ ((J : ℝ) - 1 - 1 / 2) ≤
      4 ^ J * C * (x * Real.sqrt x) * x ^ ((J : ℝ) - 1 - 1 / 2) :=
    calc (q : ℝ) * x ^ ((J : ℝ) - 1 - 1 / 2) ≤ q * (C * R) :=
          mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
      _ = C * (q * R) := by ring
      _ ≤ C * M := mul_le_mul_of_nonneg_left w288103 w819175
      _ ≤ C * (4 * x) ^ J := mul_le_mul_of_nonneg_left hM w819175
      _ = 4 ^ J * C * (x * Real.sqrt x) * x ^ ((J : ℝ) - 1 - 1 / 2) := by
          rw [mul_pow, hxJ]; ring
  have h2 : (q : ℝ) ≤ 4 ^ J * C * (x * Real.sqrt x) := le_of_mul_le_mul_right h1 hy
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  calc (q : ℝ) ≤ 4 ^ J * C * (x * Real.sqrt x) := h2
    _ ≤ Real.sqrt x * (x * Real.sqrt x) :=
        mul_le_mul_of_nonneg_right hC (mul_nonneg hx.le (Real.sqrt_nonneg x))
    _ = x * (Real.sqrt x * Real.sqrt x) := by ring
    _ = x ^ 2 := by rw [hs]; ring

end w377743

open w918218 w377743 in
theorem w732938 : w377743 := by
  intro c w099327 w829054 w641307 w824851 w201916 k hk x t m hx ht hxm w304552 w907166
  set J := 60 * k with w094489
  set C := c J 1
  have hJ1 : 1 ≤ J := by omega
  have w555993 : (J : ℝ) = 60 * k := by rw [w094489]; push_cast; ring
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w375504 : (4 ^ J * C) ^ 2 ≤ x := le_trans (Nat.le_succ _) hx
  have hx1 : 1 ≤ x := le_trans (Nat.le_add_left 1 _) hx
  have w715732 : 100 ≤ t := le_trans (Nat.le_add_left 100 (J ^ 2)) ht
  have htm : t < m := w159557 m t (by omega) w907166
  classical
  set S : Finset ℕ := (Finset.Icc 1 t).filter
    (fun i => ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i) with hS
  have w279961 : (t : ℝ) ≤ 7 * S.card := by
    have h := w829054 m t (by omega) w907166
    have w181343 : {i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i} = ↑S := by
      ext i
      simp [hS, and_assoc]
    rwa [w181343, Set.ncard_coe_finset] at h
  have w609939 : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t := fun i hi => Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  have w328357 : ∀ i ∈ S, ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i :=
    fun i hi => (Finset.mem_filter.mp hi).2
  choose! P hPp w462405 w513159 using w328357
  have w027417 : Set.InjOn P ↑S := by
    intro i hi i' hi' he
    have w264240 := w609939 i hi
    have w425994 := w609939 i' hi'
    exact w368398 w715732 (w462405 i hi) w264240.1 w264240.2 w425994.1 w425994.2 (w513159 i hi) (he ▸ w513159 i' hi')
  obtain ⟨b, w841186, w991960⟩ := w824851 J t S hJ1 (le_trans (Nat.le_add_right _ _) ht) w609939 w279961
  set B := S.filter (fun i => b < i ∧ i ≤ b + J)
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have w314780 : 4 * k ≤ B.card := by
    have h : ((4 * k : ℕ) : ℝ) ≤ B.card := by
      rw [w555993] at w991960
      push_cast
      linarith
    exact_mod_cast h
  set s := B.image P with hs
  have w877092 : Set.InjOn P ↑B := Set.InjOn.mono (Finset.coe_subset.mpr hBS) w027417
  have hscard : s.card = B.card := Finset.card_image_of_injOn w877092
  have w596952 : ∀ p ∈ s, p.Prime := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hPp i (hBS hi)
  set M := ∏ j ∈ Finset.Ioc (m + b) (m + b + J), j
  have w931902 : 0 < M := Finset.prod_pos fun j hj => by
    have := (Finset.mem_Ioc.mp hj).1
    omega
  have w126670 : Squarefree (∏ p ∈ s, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp p' hp' w713276 => ?_)
      (fun p hp => (w596952 p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (w596952 p hp) (w596952 p' hp')).mpr w713276)
  have hqdvd : (∏ p ∈ s, p) ^ 2 ∣ M := by
    rw [← Finset.prod_pow, hs, Finset.prod_image w877092]
    calc ∏ i ∈ B, P i ^ 2 ∣ ∏ i ∈ B, (m + i) :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => w513159 i (hBS hi))
      _ = ∏ j ∈ B.image (fun i => m + i), j :=
          by rw [Finset.prod_image (fun i _ i' _ h => Nat.add_left_cancel h)]
      _ ∣ M := by
          refine Finset.prod_dvd_prod_of_subset _ _ _ (fun j hj => ?_)
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          have := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_Ioc]
          omega
  have w062432 : ((m + b : ℕ) : ℝ) ^ ((J : ℝ) - 1 - 1 / 2) ≤ C * w856042 M := by
    have h := w099327 J hJ1 1 (m + b) (by omega)
    rwa [Nat.cast_one, one_add_one_eq_two] at h
  have w255358 := w641307 M _ w931902 w126670 hqdvd
  have w625586 : (M : ℝ) ≤ (4 * x) ^ J := by
    have h : M ≤ (4 * x) ^ J :=
      calc M ≤ (m + b + J) ^ J := by
            have h := Finset.prod_le_pow_card (Finset.Ioc (m + b) (m + b + J)) (fun j => j) (m + b + J)
              (fun j hj => (Finset.mem_Ioc.mp hj).2)
            simpa using h
        _ ≤ (4 * x) ^ J := Nat.pow_le_pow_left (by omega) J
    exact_mod_cast h
  have w354342 : (0 : ℝ) ≤ (J : ℝ) - 1 - 1 / 2 := by rw [w555993]; linarith
  have w254376 : (x : ℝ) ≤ ((m + b : ℕ) : ℝ) := by exact_mod_cast (by omega : x ≤ m + b)
  have w709661 : (x : ℝ) ^ ((J : ℝ) - 1 - 1 / 2) ≤ C * w856042 M :=
    le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) w254376 w354342) w062432
  have w660189 : (4 : ℝ) ^ J * C ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast w375504
  have hq : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 :=
    w323788 J _ M (w856042 M) C x (by positivity) w255358 w709661 w625586 w660189
  have hq' : ∏ p ∈ s, p ≤ x ^ 2 := by exact_mod_cast hq
  obtain ⟨u, hus, hucard, w265392⟩ :=
    w201916 s k (hscard ▸ w314780) (fun p hp => (w596952 p hp).one_lt.le)
  have hu2 : (∏ p ∈ u, p) ^ 2 ≤ x := by
    have h : ((∏ p ∈ u, p) ^ 2) ^ 2 ≤ x ^ 2 := by
      rw [← pow_mul]
      exact le_trans w265392 hq'
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h
  set e := u.orderEmbOfFin hucard
  have hex : ∀ j : Fin k, ∃ i ∈ B, P i = e j :=
    fun j => Finset.mem_image.mp (hus (u.orderEmbOfFin_mem hucard j))
  choose I hIB hIP using hex
  refine ⟨m + b + 1, fun j => I j - b - 1, ⇑e, by omega, by omega, ?_, ?_, e.injective,
    ?_, ?_, ?_⟩
  · intro j
    have := (Finset.mem_filter.mp (hIB j)).2
    show I j - b - 1 < J
    omega
  · intro j
    rw [← hIP j]
    exact hPp _ (hBS (hIB j))
  · intro j
    rw [← hIP j]
    exact w462405 _ (hBS (hIB j))
  · calc ∏ j, e j ^ 2 = ∏ p ∈ u, p ^ 2 := by
          conv_rhs => rw [← u.image_orderEmbOfFin_univ hucard]
          rw [Finset.prod_image (fun a _ a' _ h => e.injective h)]
      _ = (∏ p ∈ u, p) ^ 2 := Finset.prod_pow _ _ _
      _ ≤ x := hu2
  · intro j
    have := (Finset.mem_filter.mp (hIB j)).2
    have h : m + b + 1 + (I j - b - 1) = m + I j := by omega
    dsimp only
    rw [h, ← hIP j]
    exact w513159 _ (hBS (hIB j))

end w439130.w409989.w451509
