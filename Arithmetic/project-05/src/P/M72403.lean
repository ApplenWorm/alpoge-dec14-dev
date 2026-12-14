module
public import P.M10469
public import P.M74685
public import P.M26556
public import P.M03736

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc
open Polynomial NumberField IsDedekindDomain w439130.w966260.Core

section Val
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem w215407 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := by
  have := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at this

theorem w383964 {u : Γ} (hu0 : u ≠ 0) (hu1 : u ≤ 1) {m n : ℤ} (h : m ≤ n) :
    u ^ n ≤ u ^ m := by
  have hk : n = m + ((n - m).toNat : ℤ) := by omega
  rw [hk, zpow_add₀ hu0, zpow_natCast]
  calc u ^ m * u ^ (n - m).toNat ≤ u ^ m * 1 := mul_le_mul' le_rfl (pow_le_one' hu1 _)
    _ = u ^ m := mul_one _

theorem w318247 {u : Γ} (hu0 : u ≠ 0) (hu1 : u < 1) {m n : ℤ} (h : m < n) :
    u ^ n < u ^ m := by
  have hk : n = (m + 1) + ((n - m - 1).toNat : ℤ) := by omega
  have h1 : u ^ n ≤ u ^ (m + 1) := w383964 hu0 hu1.le (by omega)
  refine lt_of_le_of_lt h1 ?_
  rw [zpow_add₀ hu0, zpow_one]
  by_contra hc
  push_neg at hc
  have : (1 : Γ) * u ^ m ≤ u * u ^ m := by rw [mul_comm u]; simpa using hc
  exact absurd (w215407 (zpow_ne_zero m hu0) this) (not_le.2 hu1)

theorem w936324 {R : Type*} [Ring R] (v : Valuation R Γ) {x y : R} (h : v y < v x) :
    v (x + y) = v x := by
  apply le_antisymm (v.map_add_le le_rfl h.le)
  by_contra hc
  push_neg at hc
  have : v x ≤ max (v (x + y)) (v y) := by
    have e : x = x + y - y := by abel
    calc v x = v (x + y - y) := by rw [← e]
      _ ≤ max (v (x + y)) (v y) := v.map_sub _ _
  rcases le_max_iff.1 this with h' | h'
  · exact absurd h' (not_le.2 hc)
  · exact absurd h' (not_le.2 h)
end Val

variable {L : Type} [Field L] [NumberField L]

theorem w420050 {w : w682678 L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)

theorem w787358 {w : w682678 L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) < 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) q]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 hq.2

theorem v364476 {w : w682678 L} {q : ℕ} {N : ℤ} {y : L} : w961495 w q N y ↔ w.valuation L y ≤ w.valuation L (q : L) ^ N := by
  unfold w961495
  rw [map_zpow₀]

theorem w961495.mul {w : w682678 L} {q : ℕ} {N M : ℤ} {x y : L} (hq : Over w q) (hx : w961495 w q N x) (hy : w961495 w q M y) :
    w961495 w q (N + M) (x * y) := by
  rw [v364476] at *
  rw [map_mul, zpow_add₀ (w420050 hq)]
  exact mul_le_mul' hx hy

theorem w961495.add {w : w682678 L} {q : ℕ} {N : ℤ} {x y : L} (hx : w961495 w q N x) (hy : w961495 w q N y) :
    w961495 w q N (x + y) := by
  rw [v364476] at *
  exact (w.valuation L).map_add_le hx hy

theorem w961495.v480196 {w : w682678 L} {q : ℕ} {N : ℤ} {x : L} (hx : w961495 w q N x) : w961495 w q N (-x) := by
  rw [v364476] at *
  rwa [Valuation.map_neg]

theorem w961495.v121055 {w : w682678 L} {q : ℕ} {N : ℤ} {x y : L} (hx : w961495 w q N x) (hy : w961495 w q N y) :
    w961495 w q N (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.v480196

theorem w961495.mono {w : w682678 L} {q : ℕ} {N M : ℤ} {x : L} (hq : Over w q) (h : M ≤ N) (hx : w961495 w q N x) :
    w961495 w q M x := by
  rw [v364476] at *
  exact hx.trans (w383964 (w420050 hq) (w787358 hq).le h)

theorem w961495.v078602 {w : w682678 L} {q : ℕ} {N : ℤ} {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, w961495 w q N (f i)) :
    w961495 w q N (∑ i ∈ s, f i) := by
  rw [v364476]
  exact (w.valuation L).map_sum_le fun i hi => v364476.1 (h i hi)

theorem w268919 {w : w682678 L} {q : ℕ} (N : ℤ) : w961495 w q N 0 := by
  rw [v364476, Valuation.map_zero]
  exact zero_le'

theorem w000389 {w : w682678 L} {q : ℕ} {y : L} : w961495 w q 0 y ↔ w.valuation L y ≤ 1 := by
  rw [v364476, zpow_zero]

theorem w961495.map {w : w682678 L} {q : ℕ} {N : ℤ} {γ : L ≃ₐ[ℚ] L} (hγ : w746031 w γ) {y : L} :
    w961495 w q N (γ y) ↔ w961495 w q N y := by
  rw [v364476, v364476, hγ]

theorem w058291 {w : w682678 L} {q : ℕ} (hq : Over w q) {M N : ℤ} (hMN : M < N) {x y : L}
    (hx : w.valuation L (q : L) ^ M ≤ w.valuation L x) (hy : w961495 w q N y) :
    w.valuation L (x + y) = w.valuation L x :=
  w936324 _ ((v364476.1 hy).trans_lt
    ((w318247 (w420050 hq) (w787358 hq) hMN).trans_le hx))

theorem w959249 {w : w682678 L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    w.valuation L y ≤ w.valuation L (q : L) ^ ⌊w628036 w q y⌋ := by
  set u := w.valuation L (q : L)
  have hu0 : u ≠ 0 := w420050 hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have w463900 : WithZero.log u < 0 := by
    have := w787358 hq
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 this
  have w504820 : (0 : ℝ) < (v121985 w (q : L) : ℝ) := by
    unfold v121985
    exact_mod_cast neg_pos.2 w463900
  have hfl : (⌊w628036 w q y⌋ : ℝ) * (v121985 w (q : L) : ℝ) ≤ (v121985 w y : ℝ) := by
    have := Int.floor_le (w628036 w q y)
    unfold w628036 at this
    exact (le_div_iff₀ w504820).1 this
  have hint : ⌊w628036 w q y⌋ * v121985 w (q : L) ≤ v121985 w y := by exact_mod_cast hfl
  unfold v121985 at hint
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul]
  have h2 : ⌊w628036 w q y⌋ * -(WithZero.log u) ≤ -(WithZero.log (w.valuation L y)) := hint
  linarith

theorem w139688 (γ : L ≃ₐ[ℚ] L) (x : L) (P : ℚ[X]) : aeval (γ x) P = γ (aeval x P) := by
  simpa using Polynomial.aeval_algHom_apply (γ : L →ₐ[ℚ] L) x P

theorem w063658 (γ : L ≃ₐ[ℚ] L) (x : L) (D : ℚ) : γ (x / (D : L)) = γ x / (D : L) := by
  rw [map_div₀, map_ratCast]

theorem w659960 {ι : Type} [Fintype ι] (P : ℚ[X]) (ρ : ι → L)
    (hP : P.map (algebraMap ℚ L) = ∏ i, (X - C (ρ i))) (γ : L ≃ₐ[ℚ] L) (i : ι) : ∃ j, γ (ρ i) = ρ j := by
  have h0 : ∀ x : L, aeval x P = ∏ j, (x - ρ j) := by
    intro x
    rw [aeval_def, ← eval_map, hP, eval_prod]
    simp
  have hz : aeval (γ (ρ i)) P = 0 := by
    rw [w139688, h0 (ρ i), Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), map_zero]
  rw [h0] at hz
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hz
  exact ⟨j, sub_eq_zero.1 hj⟩

section w565168
variable {η ζ A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] {𝒞 : w263970 ℚ η ζ}
  (S : 𝒞.w565168 (algebraMap ℚ L) A E)

def w263970.w565168.w199368 (a₀ : A) : v996760 L A :=
  ⟨S.Θ, S.inj.1, fun γ a => w659960 _ _ S.w883369.1 γ a, a₀⟩

def w263970.w565168.w793438 (i : ζ) (σ₀ : E i) : v996760 L (E i) :=
  ⟨S.ρ i, S.inj.2 i, fun γ σ => w659960 _ _ (S.w883369.2 i) γ σ, σ₀⟩

theorem w263970.w565168.w312515 (i : ζ) (a : A) : S.ρ i (S.s i a) = aeval (S.Θ a) (𝒞.w456816 i) := by
  rw [← S.w456816 i a, aeval_def]

theorem w263970.w565168.w441502 {γ : L ≃ₐ[ℚ] L} {a₀ a : A} (h : γ (S.Θ a₀) = S.Θ a) (i : ζ) :
    S.ρ i (S.s i a) = γ (S.ρ i (S.s i a₀)) := by
  rw [S.w312515, S.w312515, ← h, w139688]

theorem w263970.w565168.w716808 {w : w682678 L} {a₀ a : A} (h : (S.w199368 a₀).w623087 w a) (i : ζ) :
    (S.w793438 i (S.s i a₀)).w623087 w (S.s i a) := by
  obtain ⟨γ, hγ, hΘ⟩ := h
  exact ⟨γ, hγ, (S.w441502 hΘ i).symm⟩
end w565168

theorem w653064 (w : w682678 L) {E X c d : L} (hc : c ≠ 0) (h : X * c = d)
    (hle : w.valuation L E * w.valuation L d ≤ w.valuation L c) : w.valuation L (E * X) ≤ 1 := by
  have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  apply w215407 hc0
  rw [one_mul, ← map_mul, mul_assoc, h, map_mul]
  exact hle

theorem w515797 (w : w682678 L) {κ : Type*} (s : Finset κ) (f : κ → L) (u : WithZero (Multiplicative ℤ))
    (K : ℤ) (h : ∀ i ∈ s, u ^ K ≤ w.valuation L (f i)) : u ^ (K * s.card) ≤ w.valuation L (∏ i ∈ s, f i) := by
  rw [map_prod, zpow_mul, zpow_natCast, ← Finset.prod_const]
  exact Finset.prod_le_prod' h

theorem w961495.v371914 {w : w682678 L} {q : ℕ} (hq : Over w q) {N : ℤ} {x : L} (hx : w961495 w q 0 x) (h : w961495 w q N (x - 1))
    (k : ℕ) : w961495 w q N (x ^ k - 1) := by
  rw [← geom_sum_mul, mul_comm]
  have hs : w961495 w q 0 (∑ i ∈ Finset.range k, x ^ i) := by
    apply w961495.v078602
    intro i _
    rw [w000389] at *
    rw [map_pow]
    exact pow_le_one' hx i
  simpa using h.mul hq hs

theorem w345346 {w : w682678 L} {q : ℕ} (hq : Over w q) {N : ℤ} {y : L} (hy : y ≠ 0) (h : w961495 w q N y) :
    N ≤ ⌊w628036 w q y⌋ := by
  rw [v364476] at h
  have hu0 : w.valuation L (q : L) ≠ 0 := w420050 hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have w463900 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 (w787358 hq)
  have w504820 : (0 : ℝ) < (v121985 w (q : L) : ℝ) := by
    unfold v121985
    exact_mod_cast neg_pos.2 w463900
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul] at h
  have hint : N * v121985 w (q : L) ≤ v121985 w y := by
    unfold v121985
    linarith
  apply Int.le_floor.2
  unfold w628036
  rw [le_div_iff₀ w504820]
  exact_mod_cast hint

theorem w189047.w455236 {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : w189047 L η ζ A E) (w : w682678 L)
    (w125360 : ∀ i σ, w.valuation L (T.w456816 i σ) ≤ 1) (w358315 : ∀ i σ, w.valuation L (T.ep' i σ) ≤ 1)
    (hz : ∀ i σ, w.valuation L (T.ep' i σ * T.z i σ) ≤ 1) (w315725 : ∀ j a, w.valuation L (T.w580876 j a) ≤ 1)
    (w867565 : w.valuation L T.w733006 ≤ 1) : ∀ t ∈ T.w382262, w.valuation L t ≤ 1 := by
  have w161219 : ∀ (i : ζ) (c : E i → L), (∀ σ, w.valuation L (c σ) ≤ 1) →
      ∀ k, w.valuation L ((T.w891608 i c).coeff k) ≤ 1 := by
    intro i c hc k
    unfold w189047.w891608
    rw [finset_sum_coeff]
    apply (w.valuation L).map_sum_le
    intro σ _
    rw [coeff_C_mul, map_mul]
    exact mul_le_one' (hc σ) (w421895 (w.valuation L) _ _ (fun σ' => w125360 i σ') k)
  rintro t (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, -, rfl⟩)
  · exact w867565
  · exact w421895 (w.valuation L) _ _ (w125360 i) k
  · exact w161219 i _ (w358315 i) k
  · exact w161219 i _ (fun σ => by simpa using hz i σ) k
  · exact w421895 (w.valuation L) _ _ (w315725 j) k
  · apply (w.valuation L).map_sum_le
    intro a _
    rw [map_prod]
    exact Finset.prod_le_one' (fun j _ => by rw [map_pow]; exact pow_le_one' (w315725 j a) _)

theorem w325369 (z : ℤ) : Height.logHeight₁ (z : ℚ) = v023688 z := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max, v023688]
  simp [max_comm]

theorem logHeight₁_natCast {M : ℕ} (hM : 0 < M) : Height.logHeight₁ (M : ℚ) = Real.log M := by
  have := w325369 (M : ℤ)
  rw [Int.cast_natCast] at this
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [this, v023688, Int.cast_natCast, Nat.abs_cast, max_eq_right h1]

theorem w370260 {a : ℚ[X]} {h : ℝ} (ha : w384056 a h) (k : ℕ) :
    Height.logHeight₁ (a.coeff k) ≤ 2 * h := by
  obtain ⟨M, hM, w260099, hz⟩ := ha
  obtain ⟨z, w579332, w159769⟩ := hz k
  rw [w579332, div_eq_mul_inv]
  calc Height.logHeight₁ ((z : ℚ) * (M : ℚ)⁻¹)
      ≤ Height.logHeight₁ (z : ℚ) + Height.logHeight₁ ((M : ℚ)⁻¹) := Height.logHeight₁_mul_le _ _
    _ = v023688 z + Real.log M := by rw [Height.logHeight₁_inv, w325369, logHeight₁_natCast hM]
    _ ≤ 2 * h := by linarith

def w054401 (s : Finset ℕ) (n : ℕ → ℤ) : ℚ := ∏ q ∈ s, (q : ℚ) ^ n q

theorem w519455 {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) : w054401 s n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q hq => zpow_ne_zero _ (Nat.cast_ne_zero.2 (hs q hq))

theorem w773330 {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (n : ℕ → ℤ) {p : ℕ} (hp : p ∈ s) :
    padicValRat p (w054401 s n) = n p := by
  haveI : Fact p.Prime := ⟨hs p hp⟩
  have key : ∀ t ⊆ s, padicValRat p (∏ q ∈ t, (q : ℚ) ^ n q) = ∑ q ∈ t, if q = p then n q else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have w082701 : t ⊆ s := (Finset.subset_insert _ _).trans ht
      have w994966 : a ∈ s := ht (Finset.mem_insert_self _ _)
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hs a w994966).ne_zero
      have hz : padicValRat p ((a : ℚ) ^ n a) = n a * padicValRat p a := by
        obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
        · rw [hm, zpow_natCast, padicValRat.pow _]
        · rw [hm, zpow_neg, zpow_natCast, padicValRat.inv, padicValRat.pow _]
          ring
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValRat.mul (zpow_ne_zero _ ha0)
          (show (∏ q ∈ t, (q : ℚ) ^ n q) ≠ 0 from w519455 (fun q hq => (hs q (w082701 hq)).ne_zero) n),
        hz, ih w082701]
      congr 1
      by_cases hap : a = p
      · rw [if_pos hap, hap, padicValRat.self (hs p hp).one_lt, mul_one]
      · haveI : Fact a.Prime := ⟨hs a w994966⟩
        rw [if_neg hap, padicValRat.of_nat, padicValNat_primes (Ne.symm hap)]
        simp
  rw [w054401, key s le_rfl, Finset.sum_ite_eq' s p n, if_pos hp]

theorem w212829 {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) :
    Height.logHeight₁ (w054401 s n) ≤ ∑ q ∈ s, (|n q| : ℝ) * Real.log q := by
  unfold w054401
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have w462571 : Height.logHeight₁ ((a : ℚ) ^ n a) = (|n a| : ℝ) * Real.log a := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (hs a (Finset.mem_insert_self _ _))
      obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
      · rw [hm, zpow_natCast, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
      · rw [hm, zpow_neg, zpow_natCast, Height.logHeight₁_inv, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
    calc Height.logHeight₁ ((a : ℚ) ^ n a * ∏ q ∈ t, (q : ℚ) ^ n q)
        ≤ Height.logHeight₁ ((a : ℚ) ^ n a) + Height.logHeight₁ (∏ q ∈ t, (q : ℚ) ^ n q) :=
          Height.logHeight₁_mul_le _ _
      _ ≤ _ := by
          rw [w462571]
          exact add_le_add le_rfl (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))

def w966308 (δ B : ℕ) : ℕ := (δ + 1) ^ 4 + 1 + δ ^ 2 * (2 * B + 1)

def w791658 (δ B : ℕ) : ℕ := δ * w966308 δ B + 2 * B + δ + 2

def w281057 (δ k₁ : ℕ) : ℕ := 32 * (δ + 1) ^ 5 * (k₁ + 2)

theorem w703766 (δ B : ℕ) : w791658 δ B + 4 * δ * B ≤ 8 * (δ + 1) ^ 5 * (B + 1) := by
  unfold w791658 w966308
  have h1 : δ * (δ + 1) ^ 4 ≤ (δ + 1) ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_succ δ) |>.trans_eq' (Nat.mul_comm _ _)
  have h2 : δ ^ 3 ≤ (δ + 1) ^ 5 :=
    (Nat.pow_le_pow_left (Nat.le_succ δ) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos δ) (by norm_num))
  have h3 : δ ≤ (δ + 1) ^ 5 :=
    (Nat.le_succ δ).trans (by simpa using Nat.pow_le_pow_right (Nat.succ_pos δ) (show 1 ≤ 5 by norm_num))
  have h4 : 1 ≤ (δ + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos δ)
  have h5 : δ ^ 3 * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h2
  have w911673 : δ * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h3
  have h7 : B ≤ (δ + 1) ^ 5 * B := by nlinarith
  nlinarith

section w528014
variable [IsGalois ℚ L]

def w518424 {ι : Type} [Fintype ι] (Φ : v996760 L ι) (w : w682678 L) (q : ℕ) : AddSubgroup ℚ[X] where
  carrier := {a | a.degree < Fintype.card ι ∧ ∀ i, w961495 w q 0 (aeval (Φ.ρ i) a)}
  zero_mem' := by
    refine ⟨by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun i => ?_⟩
    rw [map_zero]
    exact w268919 0
  add_mem' := by
    intro a b ha hb
    exact ⟨(degree_add_le _ _).trans_lt (max_lt ha.1 hb.1), fun i => by rw [map_add]; exact (ha.2 i).add (hb.2 i)⟩
  neg_mem' := by
    intro a ha
    exact ⟨by rw [degree_neg]; exact ha.1, fun i => by rw [map_neg]; exact (ha.2 i).v480196⟩

def w928634 {ι : Type} [Fintype ι] (Φ : v996760 L ι) (w : w682678 L) (q : ℕ) (σ σ' : ι) : w518424 Φ w q →+ L where
  toFun g := aeval (Φ.ρ σ) (g : ℚ[X]) - aeval (Φ.ρ σ') (g : ℚ[X])
  map_zero' := by simp
  map_add' x y := by simp only [AddSubgroup.coe_add, map_add]; ring

theorem w163833 {w : w682678 L} {q : ℕ} (B : ℕ) : w961495 w q (B : ℤ) ((q : L) ^ B) := by
  rw [v364476, map_pow, zpow_natCast]

theorem w361587 (w143018 : w009048) (w656390 : w348885) {ι : Type} [Fintype ι] (Φ : v996760 L ι) (w : w682678 L)
    (q B C : ℕ) (hq : Over w q) (hB : Φ.w488775 w q B)
    (hC : C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, w827422 w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, w961495 w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i j, i ≠ j → ¬ w961495 w q ((C + 1 + Fintype.card ι ^ 2 * (2 * B + 1) : ℕ) : ℤ)
        (aeval (Φ.ρ i) a - aeval (Φ.ρ j) a)) ∧
      ∀ i, i ≠ Φ.i₀ →
        w.valuation L (q : L) ^ (C : ℤ) ≤ w.valuation L (aeval (Φ.ρ Φ.i₀) a - aeval (Φ.ρ i) a) := by
  classical
  obtain ⟨a₀, w467652, w745561, w817541⟩ := w143018 L ι Φ w q C hq hC
  have hu0 : w.valuation L (q : L) ≠ 0 := w420050 hq
  have hu1 : w.valuation L (q : L) < 1 := w787358 hq
  let P := {p : ι × ι // p.1 ≠ p.2}
  let e := Fintype.equivFin P
  let f : Fin (Fintype.card P) → w518424 Φ w q →+ L := fun j => w928634 Φ w q (e.symm j).1.1 (e.symm j).1.2
  have hf : ∀ (j : Fin (Fintype.card P)) (g : w518424 Φ w q),
      f j g = aeval (Φ.ρ (e.symm j).1.1) (g : ℚ[X]) - aeval (Φ.ρ (e.symm j).1.2) (g : ℚ[X]) := fun _ _ => rfl
  have w029106 : ∀ j g, w961495 w q 0 (f j g) := fun j g => by rw [hf]; exact (g.2.2 _).v121055 (g.2.2 _)
  have hfC : ∀ j, ∃ g, ¬ w961495 w q ((2 * B + 1 : ℕ) : ℤ) (f j g) := by
    intro j
    have w713276 : (e.symm j).1.1 ≠ (e.symm j).1.2 := (e.symm j).2
    have hcard : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨_, _, w713276⟩
    have w107972 : ∀ i, aeval (Φ.ρ i) (Polynomial.C ((q : ℚ) ^ B) * X) = (q : L) ^ B * Φ.ρ i := fun i => by simp
    have hmem : Polynomial.C ((q : ℚ) ^ B) * X ∈ w518424 Φ w q := by
      refine ⟨(degree_C_mul_X_le _).trans_lt (by exact_mod_cast hcard), fun i => ?_⟩
      rw [w107972]
      have := (w163833 (w := w) (q := q) B).mul hq (hB.1 i)
      simpa using this
    refine ⟨⟨_, hmem⟩, ?_⟩
    show ¬ w961495 w q _ (aeval (Φ.ρ (e.symm j).1.1) (Polynomial.C ((q : ℚ) ^ B) * X) -
      aeval (Φ.ρ (e.symm j).1.2) (Polynomial.C ((q : ℚ) ^ B) * X))
    rw [w107972, w107972, ← mul_sub]
    intro w112245
    rw [v364476, map_mul] at w112245
    have hd : w.valuation L (q : L) ^ B ≤ w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      have := hB.2 _ _ w713276
      rwa [map_pow] at this
    have h1 : w.valuation L (q : L) ^ ((2 * B : ℕ) : ℤ) ≤
        w.valuation L ((q : L) ^ B) * w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      rw [map_pow, zpow_natCast, two_mul, pow_add]
      exact mul_le_mul' le_rfl hd
    have h2 := w318247 hu0 hu1 (show ((2 * B : ℕ) : ℤ) < ((2 * B + 1 : ℕ) : ℤ) by omega)
    exact absurd (w112245.trans_lt h2) (not_lt.2 h1)
  obtain ⟨g, hg⟩ := w656390 L (w518424 Φ w q) w q (2 * B + 1) (Fintype.card P) f ⟨a₀, w467652, w745561⟩ (C + 1)
    hq w029106 hfC
  let x : w518424 Φ w q := ⟨a₀, w467652, w745561⟩ + (q ^ (C + 1)) • g
  have hxv : ∀ y : L, aeval y (x : ℚ[X]) = aeval y a₀ + (q : L) ^ (C + 1) * aeval y (g : ℚ[X]) := by
    intro y
    simp [x, nsmul_eq_mul]
  have hP : Fintype.card P ≤ Fintype.card ι ^ 2 := by
    rw [sq, ← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  refine ⟨(x : ℚ[X]), x.2.1, x.2.2, fun i j hij w112245 => ?_, fun i hi => ?_⟩
  · have h := hg (e ⟨(i, j), hij⟩)
    rw [hf] at h
    simp only [Equiv.symm_apply_apply] at h
    apply h
    refine w112245.mono hq ?_
    have := Nat.mul_le_mul_right (2 * B + 1) hP
    push_cast
    push_cast at this
    linarith
  · have hs := w817541 i hi
    rw [map_pow, Valuation.map_sub_swap] at hs
    have heq : aeval (Φ.ρ Φ.i₀) (x : ℚ[X]) - aeval (Φ.ρ i) (x : ℚ[X]) =
        (aeval (Φ.ρ Φ.i₀) a₀ - aeval (Φ.ρ i) a₀) +
          (q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X])) := by
      rw [hxv, hxv]
      ring
    have w740289 : w961495 w q ((C + 1 : ℕ) : ℤ)
        ((q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X]))) := by
      simpa using (w163833 (w := w) (q := q) (C + 1)).mul hq ((g.2.2 _).v121055 (g.2.2 _))
    rw [heq, w058291 hq (M := (C : ℤ)) (by push_cast; omega) _ w740289]
    · rwa [zpow_natCast]
    · rwa [zpow_natCast]

theorem w343877 (w810842 : w130921) {ι : Type} [Fintype ι] (Φ : v996760 L ι) (w : w682678 L) (q B : ℕ)
    (hq : Over w q) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, w961495 w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i, Φ.w623087 w i → w961495 w q 1 (aeval (Φ.ρ i) a - 1)) ∧
      ∀ i, ¬ Φ.w623087 w i → w961495 w q ((B + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) a - (q : L) ^ (B + 1)) := by
  obtain ⟨a₀, w795580, ha₀⟩ := w810842 L ι Φ w q (B + 2) hq
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨Φ.i₀⟩
  have w107972 : ∀ i, aeval (Φ.ρ i) (a₀ + C ((q : ℚ) ^ (B + 1))) = aeval (Φ.ρ i) a₀ + (q : L) ^ (B + 1) :=
    fun i => by simp
  have w094685 : w961495 w q 1 ((q : L) ^ (B + 1)) := (w163833 (B + 1)).mono hq (by omega)
  have w190203 : w961495 w q 0 ((q : L) ^ (B + 1)) := (w163833 (B + 1)).mono hq (by omega)
  have w313712 : w961495 w q 0 (1 : L) := w000389.2 (by rw [map_one])
  refine ⟨a₀ + C ((q : ℚ) ^ (B + 1)), ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact (degree_add_le _ _).trans_lt (max_lt w795580 (degree_C_le.trans_lt (by exact_mod_cast hcard)))
  · rw [w107972]
    by_cases hi : Φ.w623087 w i
    · have h1 := ((ha₀ i).1 hi).mono hq (show (0 : ℤ) ≤ ((B + 2 : ℕ) : ℤ) by omega)
      have : aeval (Φ.ρ i) a₀ = (aeval (Φ.ρ i) a₀ - 1) + 1 := by ring
      rw [this]
      exact (h1.add w313712).add w190203
    · exact (((ha₀ i).2 hi).mono hq (by omega)).add w190203
  · rw [w107972, add_sub_right_comm]
    exact (((ha₀ i).1 hi).mono hq (by omega)).add w094685
  · rw [w107972, add_sub_cancel_right]
    exact (ha₀ i).2 hi
end w528014

section Approx
variable [IsGalois ℚ L]

theorem w668660 (w143018 : w009048) (w656390 : w348885) (w638245 : w061140) {ι : Type} [Fintype ι] (Φ : v996760 L ι)
    (Ps : Finset ℕ) (w : ℕ → w682678 L) (B C : ℕ → ℕ)
    (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.w488775 (w q) q (B q) ∧ (C q = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C q = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, w827422 (w q) h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      w384056 b (∑ q ∈ Ps, (((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℝ) + 4 * Fintype.card ι * B q) *
        Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧ Function.Injective (fun i => aeval (Φ.ρ i) b) ∧
      ∀ q ∈ Ps, (∀ i, w961495 (w q) q 0 (aeval (Φ.ρ i) b)) ∧
        (∀ i j, i ≠ j → ¬ w961495 (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
          (aeval (Φ.ρ i) b - aeval (Φ.ρ j) b)) ∧
        ∀ i, i ≠ Φ.i₀ →
          (w q).valuation L (q : L) ^ (C q : ℤ) ≤ (w q).valuation L (aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b) := by
  classical
  have hex := fun q (hq : q ∈ Ps) =>
    w361587 w143018 w656390 Φ (w q) q (B q) (C q) (h q hq).1 (h q hq).2.1 (h q hq).2.2
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, w795580, w757326, happ, w713276, hinj⟩ := w638245 L ι Φ Ps w B
    (fun q => C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1)) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2.1, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, w795580, w757326, w713276, hinj, fun q hq => ?_⟩
  have hq' := (h q hq).1
  have w714540 : ∀ i, w961495 (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
      (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := fun i => by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, hint, w286148, hbase⟩ := ha q hq
  refine ⟨fun i => ?_, fun i j hij w112245 => ?_, fun i hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
    rw [e]
    exact ((w714540 i).mono hq' (by positivity)).add (hint i)
  · have e : aeval (Φ.ρ i) b - aeval (Φ.ρ j) b =
        ((aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) - (aeval (Φ.ρ j) b - aeval (Φ.ρ j) (a q hq))) +
          (aeval (Φ.ρ i) (a q hq) - aeval (Φ.ρ j) (a q hq)) := by ring
    rw [e, v364476] at w112245
    exact v619529.w544491 _ (v364476.1 ((w714540 i).v121055 (w714540 j)))
      (fun h' => w286148 i j hij (v364476.2 h')) w112245
  · have e : aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b =
        (aeval (Φ.ρ Φ.i₀) (a q hq) - aeval (Φ.ρ i) (a q hq)) +
          ((aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ Φ.i₀) (a q hq)) - (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, w058291 hq' (M := (C q : ℤ)) (by omega) (hbase i hi)
      ((w714540 Φ.i₀).v121055 (w714540 i))]
    exact hbase i hi

theorem w458745 (w810842 : w130921) (w638245 : w061140) {ι : Type} [Fintype ι] (Φ : v996760 L ι)
    (Ps : Finset ℕ) (w : ℕ → w682678 L) (B : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.w488775 (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      w384056 b (∑ q ∈ Ps, (((B q + 2 : ℕ) : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      ∀ q ∈ Ps, ∀ i, (Φ.w623087 (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = 1) ∧
        (¬ Φ.w623087 (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = (w q).valuation L (q : L) ^ (B q + 1)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => w343877 w810842 Φ (w q) q (B q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, w795580, w757326, happ, w713276, -⟩ := w638245 L ι Φ Ps w B (fun q => B q + 2) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, w795580, w757326, w713276, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have w714540 : w961495 (w q) q ((B q + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, -, w752278, w965006⟩ := ha q hq
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = 1 + ((aeval (Φ.ρ i) (a q hq) - 1) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, w058291 hq' (M := 0) (N := 1) (by norm_num) (by rw [map_one, zpow_zero])
      ((w752278 i hi).add (w714540.mono hq' (by omega))), map_one]
  · have e : aeval (Φ.ρ i) b = (q : L) ^ (B q + 1) +
        ((aeval (Φ.ρ i) (a q hq) - (q : L) ^ (B q + 1)) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by ring
    rw [e, w058291 hq' (M := ((B q + 1 : ℕ) : ℤ)) (N := ((B q + 2 : ℕ) : ℤ)) (by omega)
      (by rw [map_pow, zpow_natCast]) ((w965006 i hi).add w714540), map_pow]

theorem w304470 (w810842 : w130921) (w638245 : w061140) {ι : Type} [Fintype ι] (Φ : v996760 L ι)
    (Ps : Finset ℕ) (w : ℕ → w682678 L) (B N : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.w488775 (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      w384056 b (∑ q ∈ Ps, ((N q : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      ∀ q ∈ Ps, ∀ i, w961495 (w q) q 0 (aeval (Φ.ρ i) b) ∧
        (Φ.w623087 (w q) i → w961495 (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - 1)) ∧
        (¬ Φ.w623087 (w q) i → w961495 (w q) q (N q : ℤ) (aeval (Φ.ρ i) b)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => w810842 L ι Φ (w q) q (N q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  have w313712 : ∀ q, w961495 (w q) q 0 (1 : L) := fun q => w000389.2 (by rw [map_one])
  have hint : ∀ q (hq : q ∈ Ps) i, w961495 (w q) q 0 (aeval (Φ.ρ i) (a q hq)) := by
    intro q hq i
    by_cases hi : Φ.w623087 (w q) i
    · have e : aeval (Φ.ρ i) (a q hq) = (aeval (Φ.ρ i) (a q hq) - 1) + 1 := by ring
      rw [e]
      exact ((((ha q hq).2 i).1 hi).mono (h q hq).1 (by positivity)).add (w313712 q)
    · exact (((ha q hq).2 i).2 hi).mono (h q hq).1 (by positivity)
  obtain ⟨b, w795580, w757326, happ, -, -⟩ := w638245 L ι Φ Ps w B N a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact hint q hq⟩)
  refine ⟨b, w795580, w757326, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have w714540 : w961495 (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
  refine ⟨?_, fun hi => ?_, fun hi => ?_⟩
  · rw [e]
    exact (w714540.mono hq' (by positivity)).add (hint q hq i)
  · rw [e, add_sub_assoc]
    exact w714540.add (((ha q hq).2 i).1 hi)
  · rw [e]
    exact w714540.add (((ha q hq).2 i).2 hi)
end Approx

end w439130.w966260.Loc
