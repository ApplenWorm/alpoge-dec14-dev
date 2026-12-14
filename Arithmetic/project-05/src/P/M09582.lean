module
public import P.M70803

@[expose] public section

namespace w387988

private lemma w744450 (L : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ^ (L / p) ∣ L.factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.prod_insert hq]
    have hqp : q.Prime := hs q (Finset.mem_insert_self q s)
    have ih' := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ ?_ ih'
    · refine Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.2 fun p hp => ?_)
      refine Nat.Coprime.pow_right _ ?_
      exact (Nat.coprime_primes hqp (hs p (Finset.mem_insert_of_mem hp))).2
        fun h => hq (h ▸ hp)
    · rw [hqp.pow_dvd_factorial_iff (b := Nat.log q L + 2) (by omega)]
      calc L / q = L / q ^ 1 := by rw [pow_one]
        _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log q L + 2), L / q ^ i :=
          Finset.single_le_sum (f := fun i => L / q ^ i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)

private lemma w548045 {n d p : ℕ} (a L : ℕ) (hp : p.Prime) (hnd : n.Coprime d) :
    ((Finset.Ico a (a + L)).filter (fun i => p ∣ n + i * d)).card ≤ L / p + 1 := by
  by_cases hpd : p ∣ d
  · have hempty : (Finset.Ico a (a + L)).filter (fun i => p ∣ n + i * d) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun i _ h => ?_
      rw [add_comm] at h
      have hpn : p ∣ n := (Nat.dvd_add_right (Dvd.dvd.mul_left hpd i)).1 h
      have hg := Nat.dvd_gcd hpn hpd
      rw [hnd.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · have hcop : p.Coprime d := (Nat.Prime.coprime_iff_not_dvd hp).2 hpd
    refine le_trans ?_ (w686336 (n + a * d) L hp.pos hcop)
    refine Finset.card_le_card_of_injOn (fun i => i - a) ?_ ?_
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq,
        Finset.mem_range] at hi ⊢
      obtain ⟨j, rfl⟩ : ∃ j, i = a + j := ⟨i - a, by omega⟩
      refine ⟨by omega, ?_⟩
      have hj : a + j - a = j := by omega
      rw [hj]
      have he : n + a * d + j * d = n + (a + j) * d := by ring
      rw [he]
      exact hi.2
    · intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hi hj
      simp only at hij
      omega

theorem w855454 {n d : ℕ} (k a L : ℕ) (hnd : n.Coprime d) :
    ∏ i ∈ Finset.Ico a (a + L), w954506 k (n + i * d) ≤ L ^ L * 4 ^ k := by
  classical
  set P := (Finset.range k).filter Nat.Prime with hP
  set I := Finset.Ico a (a + L) with hI
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have h1 : ∏ i ∈ I, w954506 k (n + i * d) ∣
      ∏ i ∈ I, ∏ p ∈ P.filter (· ∣ n + i * d), p := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Finset.prod_dvd_prod_of_subset _ _ _ ?_
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors, hP, Finset.mem_range] at hp ⊢
    exact ⟨⟨hp.2, hp.1.1⟩, hp.1.2.1⟩
  have h2 : ∏ i ∈ I, ∏ p ∈ P.filter (· ∣ n + i * d), p =
      ∏ p ∈ P, p ^ (I.filter (fun i => p ∣ n + i * d)).card := by
    simp_rw [Finset.prod_filter]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const]
  have hpos : 0 < ∏ p ∈ P, p ^ (I.filter (fun i => p ∣ n + i * d)).card :=
    Finset.prod_pos fun p hp => pow_pos (hPp p hp).pos _
  have hprim : ∏ p ∈ P, p ≤ 4 ^ k := by
    refine le_trans (Nat.le_of_dvd (primorial_pos k) ?_) (primorial_le_four_pow k)
    unfold primorial
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    simp only [hP, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  calc ∏ i ∈ I, w954506 k (n + i * d)
      ≤ ∏ p ∈ P, p ^ (I.filter (fun i => p ∣ n + i * d)).card :=
        Nat.le_of_dvd hpos (h2 ▸ h1)
    _ ≤ ∏ p ∈ P, p ^ (L / p + 1) :=
        Finset.prod_le_prod fun p hp =>
          Nat.pow_le_pow_right (hPp p hp).pos (w548045 a L (hPp p hp) hnd)
    _ = (∏ p ∈ P, p ^ (L / p)) * ∏ p ∈ P, p := by
        rw [← Finset.prod_mul_distrib]
        simp only [pow_succ]
    _ ≤ L ^ L * 4 ^ k :=
        Nat.mul_le_mul
          ((Nat.le_of_dvd (Nat.factorial_pos L) (w744450 L P hPp)).trans
            (Nat.factorial_le_pow L))
          hprim

end w387988
