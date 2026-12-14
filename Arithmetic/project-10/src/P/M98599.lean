module
public import P.M74964

@[expose] public section

namespace w387988.w224247

open Polynomial IsDedekindDomain NumberField IsLocalRing

private lemma w223421 {p : ℕ} (hp : p.Prime) (H K : ArithmeticFunction ℤ)
    (hH : ∀ a, H (p ^ a) = (1 : ArithmeticFunction ℤ) (p ^ a)) (k : ℕ) :
    (H * K) (p ^ k) = K (p ^ k) := by
  have h1 : H 1 = 1 := by simpa using hH 0
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ H a * K b),
    Finset.sum_eq_single 1]
  · rw [h1, Nat.div_one, one_mul]
  · intro d hd w110546
    obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd)
    rw [hH a, ArithmeticFunction.one_apply_ne w110546, zero_mul]
  · intro h
    exact absurd (Nat.one_mem_divisors.mpr (pow_ne_zero k hp.ne_zero)) h

private lemma w356723 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (f : PowerSeries ℤ) (hf : f.constantCoeff = 1) (a : ℕ) :
    ArithmeticFunction.ofPowerSeries q f (p ^ a) = (1 : ArithmeticFunction ℤ) (p ^ a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [hf]
  have hpa : 1 < p ^ a := Nat.one_lt_pow ha.ne' hp.one_lt
  rw [ArithmeticFunction.ofPowerSeries_apply hq.one_lt, Function.extend_apply',
    ArithmeticFunction.one_apply_ne hpa.ne', Pi.zero_apply]
  rintro ⟨b, hb⟩
  rcases Nat.eq_zero_or_pos b with rfl | w055743
  · exact hpa.ne' (by simpa using hb.symm)
  · have hdvd : q ∣ p ^ a := by
      rw [← hb]
      exact dvd_pow_self q w055743.ne'
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

private lemma w609419 {ι : Type*} (q : ι → ℕ) (hq : ∀ i, (q i).Prime)
    (f : ι → PowerSeries ℤ) (hf : ∀ i, (f i).constantCoeff = 1) {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (hs : ∀ i ∈ s, q i ≠ p) : ∀ a : ℕ,
    (∏ i ∈ s, ArithmeticFunction.ofPowerSeries (q i) (f i)) (p ^ a) =
      (1 : ArithmeticFunction ℤ) (p ^ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro a
    rw [Finset.prod_insert hj, mul_comm, w223421 hp _ _
      (ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)))]
    exact w356723 hp (hq j) (hs j (Finset.mem_insert_self j s)) _
      (hf j) a

private lemma w730036 {ι : Type*} (q : ι → ℕ) [Northcott q]
    (hq : ∀ i, (q i).Prime) (f : ι → PowerSeries ℤ) (hf : ∀ i, (f i).constantCoeff = 1)
    (i₀ : ι) (hinj : ∀ i, q i = q i₀ → i = i₀) (k : ℕ) :
    ArithmeticFunction.eulerProduct (fun i ↦ ArithmeticFunction.ofPowerSeries (q i) (f i))
      (q i₀ ^ k) = PowerSeries.coeff k (f i₀) := by
  classical
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
    (ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q f hf (q i₀ ^ k))
  rw [← hs (insert i₀ s) (Finset.subset_insert _ _),
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self i₀ s), mul_comm,
    w223421 (hq i₀) _ _
      (w609419 q hq f hf (hq i₀) _ ?_),
    ArithmeticFunction.ofPowerSeries_apply_pow (hq i₀).one_lt]
  intro i hi w751579
  exact Finset.notMem_erase i₀ _ (hinj i w751579 ▸ hi)

private lemma w484150 (t a : ℤ) :
    let c := fun k ↦ PowerSeries.coeff k
      (PowerSeries.invOfUnit ((1 - C t * X + C a * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1)
    c 0 = 1 ∧ c 1 = t ∧ ∀ n, c (n + 2) = t * c (n + 1) - a * c n := by
  intro c
  set φ : PowerSeries ℤ := ((1 - C t * X + C a * X ^ 2 : ℤ[X]) : PowerSeries ℤ) with hφ
  have hφ' : φ = 1 - PowerSeries.C t * PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2 := by
    rw [hφ]; push_cast; rfl
  have hmul : φ * PowerSeries.invOfUnit φ 1 = 1 :=
    PowerSeries.mul_invOfUnit φ 1 (by rw [hφ']; simp)
  have hgen : ∀ (ψ : PowerSeries ℤ) (m : ℕ), PowerSeries.coeff m (φ * ψ) =
      PowerSeries.coeff m ψ - (if 1 ≤ m then t * PowerSeries.coeff (m - 1) ψ else 0) +
        (if 2 ≤ m then a * PowerSeries.coeff (m - 2) ψ else 0) := by
    intro ψ m
    rw [hφ', add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    rcases m with _ | _ | m <;> simp [PowerSeries.coeff_succ_X_mul]
  have hcoeff : ∀ m, PowerSeries.coeff m (φ * PowerSeries.invOfUnit φ 1) =
      c m - (if 1 ≤ m then t * c (m - 1) else 0) + (if 2 ≤ m then a * c (m - 2) else 0) :=
    hgen _
  have h0 : c 0 = 1 := by simp [c, PowerSeries.coeff_zero_eq_constantCoeff]
  refine ⟨h0, ?_, fun n ↦ ?_⟩
  · have := hcoeff 1
    rw [hmul] at this
    simp [h0] at this
    linarith
  · have := hcoeff (n + 2)
    rw [hmul] at this
    simp at this
    linarith

theorem w806662 {ι : Type*} (e : ι ≃ Nat.Primes) (t ε : ℕ → ℤ) :
    let g := ArithmeticFunction.eulerProduct fun i : ι ↦
      ArithmeticFunction.ofPowerSeries (e i : ℕ) (PowerSeries.invOfUnit
        ((1 - C (t (e i)) * X + C (ε (e i) * (e i : ℕ)) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1)
    g 0 = 0 ∧ g 1 = 1 ∧ ∀ p n : ℕ, p.Prime →
      g (p * n) = t p * g n - if p ∣ n then ε p * p * g (n / p) else 0 := by
  intro g
  set q : ι → ℕ := fun i ↦ (e i : ℕ)
  have hqp : ∀ i, (q i).Prime := fun i ↦ (e i).prop
  have hN : Northcott q := ⟨fun b ↦ ((Set.finite_Iic b).preimage
    Nat.Primes.coe_nat_injective.injOn).preimage e.injective.injOn⟩
  set f : ι → PowerSeries ℤ := fun i ↦ PowerSeries.invOfUnit
    ((1 - C (t (q i)) * X + C (ε (q i) * (q i : ℕ)) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1
  have hf1 : ∀ i, (f i).constantCoeff = 1 := fun i ↦ by simp [f]
  have hg : g = ArithmeticFunction.eulerProduct
      fun i ↦ ArithmeticFunction.ofPowerSeries (q i) (f i) := rfl
  have hmul : g.IsMultiplicative := hg ▸ ArithmeticFunction.isMultiplicative_eulerProduct _
    fun i ↦ ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ (hqp i).isPrimePow _
      (hf1 i)
  have w462571 : ∀ p (hp : p.Prime) k, g (p ^ k) = PowerSeries.coeff k (PowerSeries.invOfUnit
      ((1 - C (t p) * X + C (ε p * p) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) := by
    intro p hp k
    obtain ⟨i₀, hi₀⟩ := e.surjective ⟨p, hp⟩
    have hi : q i₀ = p := by simp only [q, hi₀]
    have h := w730036 q hqp f hf1 i₀
      (fun i hi' ↦ e.injective (Nat.Primes.coe_nat_injective (hi'.trans (by simp only [q, hi₀])))) k
    rw [hi] at h
    rw [hg, h]
    simp only [f, hi]
  refine ⟨by simp, hmul.map_one, fun p n hp ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hcop : ∀ j, Nat.Coprime (p ^ j) m :=
    fun j ↦ Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)
  have hc := w484150 (t p) (ε p * p)
  dsimp only at hc
  obtain ⟨h0, h1, hrec⟩ := hc
  rw [← mul_assoc, ← pow_succ', hmul.map_mul_of_coprime (hcop _),
    hmul.map_mul_of_coprime (hcop _), w462571 p hp, w462571 p hp]
  rcases k with _ | k
  · have w392499 : ¬p ∣ p ^ 0 * m := by simpa using hm
    simp only [w392499, ↓reduceIte, zero_add, h0, h1]
    ring
  · have hdvd : p ∣ p ^ (k + 1) * m := dvd_mul_of_dvd_left (dvd_pow_self p k.succ_ne_zero) m
    have w157548 : p ^ (k + 1) * m / p = p ^ k * m := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    simp only [hdvd, ↓reduceIte]
    rw [w157548, hmul.map_mul_of_coprime (hcop _), w462571 p hp, hrec k]
    ring

end w387988.w224247
