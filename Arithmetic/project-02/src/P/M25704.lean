import P.M83913
import P.M61021

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208.w267173
open w439130.w705092.w541206 MvPolynomial HahnSeries

variable {R : Type} [CommRing R]

private theorem w392707 (q : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (ofPowerSeries ℤ R q).coeff n = 0 := by
  rw [ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨m, rfl⟩
  simp at hn
  omega

private def w356441 (k : ℕ) (x : R⸨X⸩) : PowerSeries R := PowerSeries.mk fun n : ℕ => x.coeff ((n : ℤ) - k)

private theorem w625839 (x : R⸨X⸩) (k : ℕ) (hx : ∀ n < -(k : ℤ), x.coeff n = 0) :
    x = single (-(k : ℤ)) 1 * ofPowerSeries ℤ R (w356441 k x) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + -(k : ℤ) := ⟨n + k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with h | h
  · rw [w392707 _ h, hx _ (by omega)]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [ofPowerSeries_apply_coeff, w356441, PowerSeries.coeff_mk]
    congr 1

theorem w877196 {k l : ℕ} {y z : R⸨X⸩} (hy : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hz : ∀ n < -(l : ℤ), z.coeff n = 0) (w : ℕ) :
    (y * z).coeff ((w : ℤ) - (k + l : ℕ)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal w, y.coeff ((p.1 : ℤ) - k) * z.coeff ((p.2 : ℤ) - l) := by
  have h : y * z = single (-((k + l : ℕ) : ℤ)) 1 * ofPowerSeries ℤ R (w356441 k y * w356441 l z) := by
    conv_lhs => rw [w625839 y k hy, w625839 z l hz]
    have hs : single (-((k + l : ℕ) : ℤ)) (1 : R) = single (-(k : ℤ)) 1 * single (-(l : ℤ)) 1 := by
      rw [single_mul_single, mul_one, show -((k + l : ℕ) : ℤ) = -(k : ℤ) + -(l : ℤ) by push_cast; ring]
    rw [map_mul, hs, mul_mul_mul_comm]
  have hw : ((w : ℤ) - (k + l : ℕ)) = (w : ℤ) + -((k + l : ℕ) : ℤ) := by ring
  rw [h, hw, coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff, PowerSeries.coeff_mul]
  simp only [w356441, PowerSeries.coeff_mk]

private theorem w934934 {k l : ℕ} {y z : R⸨X⸩} (hy : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hz : ∀ n < -(l : ℤ), z.coeff n = 0) : ∀ n < -((k + l : ℕ) : ℤ), (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun w842588 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : w842588.1 < -(k : ℤ)
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by push_cast at hn; omega), mul_zero]

theorem w729995 (S : Subring R) {k l M : ℕ} {y z : R⸨X⸩} (hy0 : ∀ n < -(k : ℤ), y.coeff n = 0)
    (w333658 : ∀ n < -(l : ℤ), z.coeff n = 0) (hy : w799828 (S : Set R) k M y)
    (hz : w799828 (S : Set R) l M z) : w799828 (S : Set R) (k + l) M (y * z) := by
  intro w hw
  rw [w877196 hy0 w333658 w]
  refine Subring.sum_mem S fun p hp => S.mul_mem ?_ ?_
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact hy _ (by omega)
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact hz _ (by omega)

private theorem w671806 : w371391 0 (1 : R⸨X⸩) := by
  refine ⟨by simp, fun n hn => ?_⟩
  have h : n ≠ 0 := by omega
  simp [HahnSeries.coeff_one, h]

theorem w510329 {k : ℕ} {y : R⸨X⸩} (hy : w371391 k y) (n : ℕ) : w371391 (n * k) (y ^ n) := by
  induction n with
  | zero => simpa using w671806
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w882896.w558704 ih hy

private theorem w530839 (S : Subring R) {k M : ℕ} {y : R⸨X⸩} (hy0 : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hy : w799828 (S : Set R) k M y) (n : ℕ) :
    (∀ m < -((n * k : ℕ) : ℤ), (y ^ n).coeff m = 0) ∧ w799828 (S : Set R) (n * k) M (y ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun m hm => ?_, fun w _ => ?_⟩
    · simp only [zero_mul, Nat.cast_zero, neg_zero] at hm
      have h : m ≠ 0 := by omega
      simp [HahnSeries.coeff_one, h]
    · rw [pow_zero, HahnSeries.coeff_one]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ⟨w934934 ih.1 hy0, w729995 S ih.1 hy0 ih.2 hy⟩

theorem w412786 (S : Subring R) {k M : ℕ} {y : R⸨X⸩} (hy0 : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hy : w799828 (S : Set R) k M y) (n : ℕ) : w799828 (S : Set R) (n * k) M (y ^ n) :=
  (w530839 S hy0 hy n).2

theorem w191003 (y z : R⸨X⸩) (G : MvPolynomial (Fin 2) R) (n : ℤ) :
    (aeval ![y, z] G).coeff n = ∑ m ∈ G.support, G.coeff m * (y ^ m 0 * z ^ m 1).coeff n := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, w752861,
    HahnSeries.coeff_single_mul, sub_zero]
  simp

theorem w045475 {a b : ℕ} (hab : a.Coprime b) :
    Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) {m | m 1 < a} := by
  intro m hm m' hm' h
  simp only [Set.mem_ofPred_eq] at hm hm' h
  have hz : (m 0 : ℤ) * a + m 1 * b = m' 0 * a + m' 1 * b := by exact_mod_cast h
  have hd : (a : ℤ) ∣ ((m 1 : ℤ) - m' 1) * b := ⟨m' 0 - m 0, by linarith⟩
  have hd' := (Nat.isCoprime_iff_coprime.2 hab).dvd_of_dvd_mul_right hd
  have h1 : (m 1 : ℤ) - m' 1 = 0 := Int.eq_zero_of_abs_lt_dvd hd' (by rw [abs_lt]; constructor <;> omega)
  have w860464 : m 1 = m' 1 := by omega
  have h0 : m 0 = m' 0 := by
    have h2 : ((m 0 : ℤ) - m' 0) * a = 0 := by linear_combination hz - (b : ℤ) * h1
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> omega
  ext i
  fin_cases i
  · exact h0
  · exact w860464

theorem w153388 {a b : ℕ} (hab : a.Coprime b) :
    Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) {m | m 0 < b} := by
  intro m hm m' hm' h
  simp only [Set.mem_ofPred_eq] at hm hm' h
  have hz : (m 0 : ℤ) * a + m 1 * b = m' 0 * a + m' 1 * b := by exact_mod_cast h
  have hd : (b : ℤ) ∣ ((m 0 : ℤ) - m' 0) * a := ⟨m' 1 - m 1, by linarith⟩
  have hd' := (Nat.isCoprime_iff_coprime.2 hab.symm).dvd_of_dvd_mul_right hd
  have h0 : (m 0 : ℤ) - m' 0 = 0 := Int.eq_zero_of_abs_lt_dvd hd' (by rw [abs_lt]; constructor <;> omega)
  have w918091 : m 0 = m' 0 := by omega
  have h1 : m 1 = m' 1 := by
    have h2 : ((m 1 : ℤ) - m' 1) * b = 0 := by linear_combination hz - (a : ℤ) * h0
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> omega
  ext i
  fin_cases i
  · exact w918091
  · exact h1

private theorem w915372 {a b : ℕ} {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z) (m : Fin 2 →₀ ℕ) :
    w371391 (m 0 * a + m 1 * b) (y ^ m 0 * z ^ m 1) :=
  w882896.w558704 (w510329 hy _) (w510329 hz _)

theorem w998395 {a b N : ℕ} {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z)
    (G : MvPolynomial (Fin 2) R) (hN : ∀ m ∈ G.support, m 0 * a + m 1 * b ≤ N) :
    (∀ n < -(N : ℤ), (aeval ![y, z] G).coeff n = 0) ∧
      (aeval ![y, z] G).coeff (-(N : ℤ)) = ∑ m ∈ G.support with m 0 * a + m 1 * b = N, G.coeff m := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [w191003]
    refine Finset.sum_eq_zero fun m hm => ?_
    have := hN m hm
    rw [(w915372 hy hz m).2 n (by omega), mul_zero]
  · rw [w191003, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := hN m hm
    split_ifs with h
    · rw [← h, (w915372 hy hz m).1, mul_one]
    · rw [(w915372 hy hz m).2 _ (by omega), mul_zero]

theorem v567804 {a b : ℕ} {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z)
    {G : MvPolynomial (Fin 2) R}
    (hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) G.support)
    (h : aeval ![y, z] G = 0) : G = 0 := by
  by_contra hG
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_of_ne_empty
    (by rwa [Ne, MvPolynomial.support_eq_empty])) (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
  have key := (w998395 hy hz G (N := G.support.sup fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    fun m' hm' => Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm').2
  rw [h, HahnSeries.coeff_zero, Finset.sum_eq_single_of_mem m (Finset.mem_filter.2 ⟨hm, hmax.symm⟩)] at key
  · exact (MvPolynomial.mem_support_iff.1 hm) key.symm
  · intro m' hm' w713276
    exact absurd (hinj (Finset.mem_filter.1 hm').1 hm ((Finset.mem_filter.1 hm').2.trans hmax)) w713276

end w439130.w705092.w541206.v476208.w267173
