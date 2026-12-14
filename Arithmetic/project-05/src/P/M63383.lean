module

public import P.M73519

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w128345
variable {V : Type} {w914793 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (w914793 v)] [∀ v, Fintype (Wo v)]
variable {T : (∀ v, w914793 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ}

omit [∀ v, Fintype (Wo v)] in
theorem w414484 (hh : w417749 T ord h) (x) : |(T x : ℝ)| ≤ Real.exp h := by
  classical
  obtain ⟨p, hp, -, hsum, hT⟩ := hh
  refine (hT x).trans (mul_le_of_le_one_right (Real.exp_pos h).le
    (prod_le_one₀ (fun v _ => hp v x) fun v _ => le_trans ?_ (hsum v x)))
  simpa using single_le_sum (f := fun a : w914793 v => p v (Function.update x v (a, (x v).2))) (fun a _ => hp v _)
    (mem_univ (x v).1)

theorem w326357 {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (b : ℕ → ℕ) :
    ∏ ℓ ∈ S, (ℓ : ℝ) ^ b ℓ = Real.exp (∑ ℓ ∈ S, b ℓ * Real.log ℓ) := by
  rw [Real.exp_sum]
  exact prod_congr rfl fun ℓ hℓ => by rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (hS ℓ hℓ).pos)]

omit [∀ v, Fintype (Wo v)] in
theorem w449327 (hT : Integral T) (h0 : T ≠ 0) (hh : w417749 T ord h) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    {b : ℕ → ℕ} (hb : ∀ ℓ ∈ S, ∀ x, ∃ n : ℤ, T x = ℓ ^ b ℓ * n) : ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨k, hk⟩ := hT x
  have hdvd : ∏ ℓ ∈ S, (ℓ : ℤ) ^ b ℓ ∣ k := by
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun ℓ hℓ => ?_
    · exact (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq)).pow
    · obtain ⟨n, hn⟩ := hb ℓ hℓ x
      exact ⟨n, by exact_mod_cast hk.symm.trans hn⟩
  have hle := Int.le_of_dvd (abs_pos.2 (by rintro rfl; exact hx (by simpa using hk))) ((dvd_abs _ _).2 hdvd)
  have habs := w414484 hh x
  rw [hk, Rat.cast_intCast] at habs
  rw [← Real.exp_le_exp, ← w326357 hS]
  exact le_trans (by exact_mod_cast hle) habs

def w742698 (w914793 Wo : V → Type) [∀ v, Fintype (w914793 v)] [∀ v, Fintype (Wo v)] : ℝ :=
  ∑ v, Real.log (Fintype.card (w914793 v × Wo v)) + 1

omit [DecidableEq V] in
theorem w944204 : 1 ≤ w742698 w914793 Wo :=
  le_add_of_nonneg_left (sum_nonneg fun _ _ => Real.log_natCast_nonneg _)

variable {m R ν r : ℕ}

theorem w434804 (a : Fin r → w572227 w914793 Wo m ν) (hr : r ≤ ν) (p : v810589 V m → v297605) :
    (w156992 (w264436 (X := fun _ s => Fin ν → w914793 s.1.2 × Wo s.1.2) a) p).w185712
      (Fintype.card (v810589 V m) * (ν * w742698 w914793 Wo)) := by
  refine (w048932.w099673 _).mono ((sum_le_card_nsmul _ _ _ fun s _ => ?_).trans_eq (nsmul_eq_mul _ _))
  have w573381 := single_le_sum (f := fun v => Real.log (Fintype.card (w914793 v × Wo v)))
    (fun _ _ => Real.log_natCast_nonneg _) (mem_univ s.1.2)
  have hcard : Fintype.card (Σ _ : Fin r, Fin ν → w914793 s.1.2 × Wo s.1.2) =
      r * Fintype.card (w914793 s.1.2 × Wo s.1.2) ^ ν := by simp
  have w463900 : Real.log r ≤ ν := (Real.log_le_self r.cast_nonneg).trans (by exact_mod_cast hr)
  have hmul := mul_le_mul_of_nonneg_left w573381 ν.cast_nonneg
  change Real.log (Fintype.card (Σ _ : Fin r, Fin ν → w914793 s.1.2 × Wo s.1.2)) ≤ _
  rw [hcard, Nat.cast_mul, Nat.cast_pow, w742698]
  by_cases hz : (r : ℝ) * (Fintype.card (w914793 s.1.2 × Wo s.1.2) : ℝ) ^ ν = 0
  · rw [hz, Real.log_zero]
    exact mul_nonneg ν.cast_nonneg (zero_le_one.trans w944204)
  · rw [Real.log_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz), Real.log_pow]
    linarith

theorem w198398 (A : ℝ) {ε : ℝ} (hε : 0 < ε) {w366876 : ℕ} (h0 : 0 < w366876) (r : ℕ) :
    ∃ ν : ℕ, w366876 ∣ ν ∧ 0 < ν ∧ r ≤ ν ∧ ∀ n ≥ ν, A * Real.log ((n : ℕ) + 1) ≤ ε * n := by
  have h1 : (fun n : ℕ => A * Real.log (n + 1)) =o[atTop] fun n : ℕ => (n : ℝ) + 1 :=
    (Real.isLittleO_log_id_atTop.comp_tendsto
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_left A
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1.def (half_pos hε))
  have w112245 : n₀ + r + 1 ≤ w366876 * (n₀ + r + 1) := Nat.le_mul_of_pos_left _ h0
  refine ⟨w366876 * (n₀ + r + 1), dvd_mul_right _ _, by omega, by omega, fun n hn => ?_⟩
  have h2 := (le_abs_self _).trans (hn₀ n (by omega))
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rw [Real.norm_of_nonneg (by positivity)] at h2
  nlinarith

theorem w078030 [Nonempty V] {F : Flat} (hF : F.w735106) (hT : Integral T) (h0 : T ≠ 0) (y : V → v297605)
    (hh : w417749 T ord h) (hR : 0 < R) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) {U : ℕ → (∀ v, w914793 v × Wo v) → ℚ}
    {b : ℕ → ℕ} {η κ : ℝ} (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → F.val (w156992 (U ℓ) y) ≤ F.val (w156992 T y) - η)) (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    {a : Fin r → w572227 w914793 Wo m ν} (ha : ∀ i, w589732 T m R ν (a i)) {ε t c : ℝ} (ht : 0 ≤ t)
    (hε : ∀ n ≥ ν, Flat.w844658 (w661848 y m) * Real.log ((n : ℕ) + 1) ≤ ε * n)
    (hc : ν * (m + 1) ^ Fintype.card V * (h + Real.log R) + c + ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤
      (1 - κ) * (ν * (m + 1) ^ Fintype.card V) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ) :
    ∃ H, F.w684939 (w156992 (w264436 (X := fun _ s => Fin ν → w914793 s.1.2 × Wo s.1.2) a) fun s => t • w661848 y m s) S
      (t * (ν * (m + 1) ^ Fintype.card V * (F.val (w156992 T y) + Flat.w844658 y * Real.log 4 - κ * η + ε) +
        Flat.w844658 (w661848 y m) * Real.log (Fintype.card (Fin r)))) H c := by
  choose! H hH using fun ℓ hℓ => w813225 F y hT h0 (hU ℓ hℓ).1 (N := ℓ ^ b ℓ)
    (by simpa only [Nat.cast_pow] using (hU ℓ hℓ).2.1) hη hκ (hU ℓ hℓ).2.2 m R
  refine ⟨(∑ ℓ ∈ S, |H ℓ|) * ν, w272978 hF _ a ht S
    (fun n ℓ => b ℓ * ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊) (fun n hn ℓ hℓ w => ?_)
    fun n hn w z => ?_⟩
  · obtain ⟨B, h1, h2, h3, h4⟩ := hH ℓ hℓ ν n ε (hε _ (Nat.le_mul_of_pos_left ν hn)) a ha w
    refine ⟨B, h1, fun z => (h2 z).trans ?_, by simpa only [Nat.cast_pow, pow_mul] using h3, h4⟩
    have := (le_abs_self _).trans (single_le_sum (f := fun ℓ => |H ℓ|) (fun _ _ => abs_nonneg _) hℓ)
    gcongr
  · refine (mul_le_mul_of_nonneg_right (w895318 ha hh hR w z) (Real.exp_pos _).le).trans ?_
    have w017495 := (Nat.lt_floor_add_one ((1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V : ℝ))).le
    generalize ⌊(_ : ℝ)⌋₊ = k at w017495 ⊢
    have hsum : ∑ ℓ ∈ S, ((b ℓ * k : ℕ) : ℝ) * Real.log ℓ = k * ∑ ℓ ∈ S, b ℓ * Real.log ℓ := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by push_cast; ring
    rw [w326357 hS, hsum, ← Real.exp_add, Real.exp_le_exp]
    have hpos : 0 ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
      sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
    have h1 := mul_le_mul_of_nonneg_right w017495 hpos
    have h2 := mul_le_mul_of_nonneg_left hc n.cast_nonneg
    have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by exact_mod_cast hn) hpos
    push_cast at h1
    linarith

end w357961.v174784.w128345
