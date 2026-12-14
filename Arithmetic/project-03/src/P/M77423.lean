import P.M01656
import P.M52950
import P.M12819
import P.M99087
import P.M55831

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 NumberField

def w500123 (n d h : ℕ) : ℕ :=
  let Lt := w026530 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := w055708 d n (2 * n) (w684701 n (w803121 n d hν)) hc
  let k := 4 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (w850194 n k (3 ^ (d * (n * w496017 n k * hν + 1))) + 2)

def w376929 (n d h : ℕ) : ℕ :=
  let Lt := w026530 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  4 * w055708 d n (2 * n) (w684701 n (w803121 n d hν)) hc * 3 ^ (d * h)

private theorem w823580 {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) :
    w337575 x (-b) = (w337575 x b)⁻¹ := by
  simp [w337575, zpow_neg, Finset.prod_inv_distrib]

private theorem w021291 {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) (q : ℕ) :
    w337575 (fun j => x j ^ q) b = w337575 x b ^ q := by
  simp only [w337575, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast (x j ^ b j), ← zpow_mul, ← zpow_mul, mul_comm]

private theorem w028474 {n : ℕ} {x : Fin n → ℂ} (hx : w069693 x)
    (b : Fin n → ℤ) : ‖w337575 x b‖ = 1 := by
  rw [w337575, norm_prod]
  exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hx j, one_zpow]

private theorem w246860 {n : ℕ} {x : Fin n → ℂ} (hx : w069693 x)
    (b : Fin n → ℤ) : starRingEnd ℂ (w337575 x b) = w337575 x (-b) := by
  rw [w823580, Complex.inv_eq_conj (w028474 hx b)]

private theorem w284836 {n : ℕ} {x : Fin n → ℂ} (hx : w069693 x) (q : ℕ) :
    w069693 (fun j => x j ^ q) := fun j => by
  simp only [norm_pow, hx j, one_pow]

private theorem w008864 {n s : ℕ} (hsn : s ≤ n) (x : Fin n → ℂ) (b : Fin s → ℤ) :
    w337575 x (fun i : Fin n => if hi : (i : ℕ) < s then b ⟨i, hi⟩ else 0) =
      w337575 (fun i : Fin s => x (Fin.castLE hsn i)) b := by
  unfold w337575
  have hsub : (Finset.univ : Finset (Fin s)).map ⟨Fin.castLE hsn, Fin.castLE_injective hsn⟩ ⊆
      (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub, Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · intro i _ hi
    have hnot : ¬ (i : ℕ) < s := fun h =>
      hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

private theorem w448238 {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ i, f i = ∑ s : Fin n, (f ⟨s, by have := s.isLt; omega⟩ +
      f ⟨n + s, by have := s.isLt; omega⟩) := by
  rw [← Fin.sum_congr' f (two_mul n).symm, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

private theorem w920735 {n : ℕ} (a : Fin n → ℂ) (E : Fin n → Fin n → ℤ)
    {x : Fin n → ℂ} (hx : w069693 x) :
    ∑ s, (a s * w337575 x (E s) + starRingEnd ℂ (a s) * w337575 x (-E s)) =
      ((2 * ∑ s, (a s * w337575 x (E s)).re : ℝ) : ℂ) := by
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← w246860 hx, ← map_mul, Complex.add_conj]
  push_cast
  ring

private theorem w081099 {K : Type} [Field K] [NumberField K] (a b : K) :
    w321066 (a * b) ≤ w321066 a + w321066 b :=
  (w930033 w070094 K a b).1

private theorem w768254 {K : Type} [Field K] [NumberField K] (a b : K) :
    w321066 (a + b) ≤ w321066 a + w321066 b + Real.log 2 :=
  (w930033 w070094 K a b).2

private theorem w558923 {K : Type} [Field K] [NumberField K] (a : K) (i : ℤ) :
    w321066 (a ^ i) = |(i : ℝ)| * w321066 a :=
  w326956 w070094 K a i

private theorem w817100 {K : Type} [Field K] [NumberField K] (a : K) (k : ℕ) :
    w321066 (a ^ k) = k * w321066 a := by
  simpa using w558923 a k

private theorem w197409 {K : Type} [Field K] [NumberField K] (a : K) :
    w321066 a⁻¹ = w321066 a := by
  simpa using w558923 a (-1)

private theorem w973360 {K : Type} [Field K] [NumberField K] : w321066 (0 : K) = 0 := by
  rw [w070094.1 K, Height.logHeight₁_zero, zero_div]

private theorem w145674 {K : Type} [Field K] [NumberField K] :
    w321066 (-1 : K) = 0 := by
  rw [w070094.1 K, Height.logHeight₁_neg, Height.logHeight₁_one, zero_div]

private theorem w893363 (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

private theorem w245047 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (w : K)
    (hw : w ≠ 1) (A : ℕ) (hA : w321066 w ≤ A) :
    1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1))) ≤ ‖σ w - 1‖ := by
  have w713276 : w - 1 ≠ 0 := sub_ne_zero.2 hw
  have hL := w777965 K σ (w - 1) w713276
  have hh : w321066 (w - 1) ≤ A + Real.log 2 := by
    have h1 := w768254 w (-1)
    rw [← sub_eq_add_neg, w145674] at h1
    linarith
  rw [map_sub, map_one] at hL
  have w463900 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have w365541 : w819823 ![w - 1] = w321066 (w - 1) := rfl
  calc 1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1)))
      ≤ 1 / Real.exp ((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (Real.exp_pos _) (w893363 _)
    _ = Real.exp (-((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ)) := by rw [Real.exp_neg, one_div]
    _ ≤ Real.exp (-((Module.finrank ℚ K : ℝ) * w819823 ![w - 1])) := by
        apply Real.exp_le_exp.2
        rw [w365541]
        push_cast
        nlinarith
    _ ≤ ‖σ w - 1‖ := hL

private theorem w106804 {K : Type} [Field K] (a : K) (L : ℕ) (c : ℤ) :
    (a ^ L) ^ c = (a ^ c) ^ L := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (a ^ c), ← zpow_mul, mul_comm]

private theorem w895296 {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (z : ℤ)
    (a : Fin n → ℤ) : ∏ j, v j ^ (z • a) j = (∏ j, v j ^ a j) ^ z := by
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem w344617 {K : Type} [Field K] {n r : ℕ} (v : Fin n → K)
    (w573381 : ∀ j, v j ≠ 0) (b : Fin r → Fin n → ℤ)
    (hb : ∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ b i j) ^ m = 1) (c : Fin n → ℤ)
    (hc : c ∈ Submodule.span ℤ (Set.range b)) : ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1 := by
  let S : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {c | ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1}
      add_mem' := by
        rintro a a' ⟨m, hm, ha⟩ ⟨m', hm', ha'⟩
        refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
        have hsplit : ∏ j, v j ^ (a + a') j = (∏ j, v j ^ a j) * ∏ j, v j ^ a' j := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (w573381 j)]
        rw [hsplit, mul_pow, pow_mul, ha, one_pow, one_mul, mul_comm m m', pow_mul, ha', one_pow]
      zero_mem' := ⟨1, one_pos, by simp⟩
      smul_mem' := by
        rintro z a ⟨m, hm, ha⟩
        refine ⟨m, hm, ?_⟩
        change (∏ j, v j ^ (z • a) j) ^ m = 1
        rw [w895296, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha,
          one_zpow] }
  exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i) :
    Submodule.span ℤ (Set.range b) ≤ S) hc

private theorem w785081 {K : Type} [Field K] (u : K) (q : ℤ) (hq : q ≠ 0)
    (hu : ∃ m : ℕ, 0 < m ∧ (u ^ q) ^ m = 1) : ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := by
  obtain ⟨m, hm, h1⟩ := hu
  refine ⟨q.natAbs * m, Nat.mul_pos (Int.natAbs_pos.2 hq) hm, ?_⟩
  rw [pow_mul]
  rcases Int.natAbs_eq q with hq' | hq'
  · rw [hq', zpow_natCast] at h1
    exact h1
  · rw [hq', zpow_neg, zpow_natCast, inv_pow, inv_eq_one] at h1
    exact h1

private theorem w777958 {K : Type} [Field K] (σ : K →+* ℂ) (τ : K →+* K) {n : ℕ}
    (c : Fin n → K) (E : Fin n → Fin n → ℤ) (x : Fin n → ℂ) :
    w964535
        (fun i : Fin (2 * n) => σ (if hi : (i : ℕ) < n then c ⟨i, hi⟩
          else τ (c ⟨i - n, by have := i.isLt; omega⟩)))
        (fun i : Fin (2 * n) => if hi : (i : ℕ) < n then E ⟨i, hi⟩
          else -E ⟨i - n, by have := i.isLt; omega⟩) x =
      ∑ s, (σ (c s) * w337575 x (E s) + σ (τ (c s)) * w337575 x (-E s)) := by
  rw [w964535, w448238]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ¬ (n + (s : ℕ) < n) := by omega
  simp [h1, s.2]

private theorem w300262 {N₀ L Lt q ρ ε W a r : ℕ} (hdm : 2 * L * a + r = N₀)
    (w304552 : 2 * L * (q + 1) ≤ 2 * L * (a + 1 + W)) (w078760 : L * (W + 1) ≤ Lt * (W + 1))
    (w324491 : 1 ≤ Lt) (hρ : ρ + 1 ≤ L) (hε : ε ≤ 1) :
    2 * (L * q + ρ) + ε < N₀ + 2 * Lt * (W + 2) := by
  nlinarith

private theorem w695076 {N₀ L q ρ ε a r : ℕ} (hdm : 2 * L * a + r = N₀) (hr : r < 2 * L)
    (hm1 : 2 * L * (a + 1) ≤ 2 * L * q) : N₀ ≤ 2 * (L * q + ρ) + ε := by
  nlinarith

theorem w316663 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (α e : Fin n → K) (R : ℝ)
    (hα0 : ∀ s, α s ≠ 0) (w066438 : ∀ s, w321066 (α s) ≤ h) (w845982 : ∀ s, w321066 (e s) ≤ h)
    (hneg : ∃ m₁, (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) (N₀ : ℕ) :
    ∃ m, N₀ ≤ m ∧ m < N₀ + w500123 n (Module.finrank ℚ K) h ∧
      (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m).re ≤
        -(R ^ m) / w376929 n (Module.finrank ℚ K) h := by
  have w863199 : w227852 := w821790
  have w831082 : w005845 :=
    w410985 w169508 w648385 w317386
  have w889232 : w688536 := w636651
  have w537813 : w068704 := w518086
  have hMin : w362419 := w617684 w578603 w557068
    w115397 w873542 w343946 w317386
  have w928473 : w643663 := w317386
  classical
  obtain ⟨L, w262360, w642148, w792868⟩ := w863199 K
  set Lt := w026530 (Module.finrank ℚ K) with w578719
  set w888046 := 2 * h * Lt with w333739
  set Hc := 2 * h + 2 * h * Lt + 2 with w882193
  set D₀ := w684701 n (w803121 n (Module.finrank ℚ K) w888046) with w436225
  set δ := w055708 (Module.finrank ℚ K) n (2 * n) D₀ Hc with w930953
  set k := 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 with w082246
  set κ := 3 ^ (Module.finrank ℚ K * (n * w496017 n k * w888046 + 1)) with w493070
  have w979449 : ∀ s, σ (α s) ≠ 0 := fun s => (map_ne_zero σ).2 (hα0 s)
  have w740072 : ∀ s, τ (α s) ≠ 0 := fun s => (map_ne_zero τ).2 (hα0 s)
  have w673009 : ∀ x : K, w321066 (τ x) = w321066 x := (w928473 K).2.2.2.2.1 τ
  have w767044 : ∀ x : K, 0 ≤ w321066 x := (w928473 K).2.2.1
  have w257914 : (L : ℝ) ≤ Lt := by exact_mod_cast w642148
  have w427098 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => α s * (τ (α s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = α s * (τ (α s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (hα0 s) (inv_ne_zero (w740072 s))
  have w221587 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have w957338 : ∀ s, σ (μ s) = σ (α s) / starRingEnd ℂ (σ (α s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have w038970 : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [w957338, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (w979449 s))]
  have hsq : ∀ s, ‖σ (α s)‖ = R → σ (α s) ^ 2 = (R : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (α s)) ≠ 0 := (map_ne_zero _).2 (w979449 s)
    have hm : σ (α s) * starRingEnd ℂ (σ (α s)) = (R : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [w957338, ← hm]
    field_simp
  have w491374 : ∀ s, w321066 (μ s) ≤ 2 * h := fun s => by
    have h1 := w081099 (α s) (τ (α s))⁻¹
    rw [w197409, w673009] at h1
    have := w066438 s
    rw [hμs]; linarith
  have w251070 : ∀ s, w321066 (ν s) ≤ (w888046 : ℝ) := fun s => by
    rw [hνs, w817100, w333739]
    have h1 := w491374 s
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_right w257914 (by positivity : (0 : ℝ) ≤ 2 * h)]
  obtain ⟨r, b, w224255, w580621, w847326⟩ := w831082 K n ν w888046 w221587 w251070
  have w179408 : w069693 (fun j => σ (ν j)) := fun j => by
    change ‖σ (ν j)‖ = 1
    rw [hνs, map_pow, norm_pow, w038970, one_pow]
  have hmono : ∀ c : Fin n → ℤ, w337575 (fun j => σ (ν j)) c = σ (∏ j, ν j ^ c j) :=
    fun c => by simp [w337575, map_prod, map_zpow₀]
  have w141207 : ∀ c : Fin n → ℤ, ∏ j, ν j ^ c j = (∏ j, μ j ^ c j) ^ L := fun c => by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [hνs, w106804]
  have hiff : ∀ c : Fin n → ℤ, w337575 (fun j => σ (ν j)) c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b) := by
    intro c
    constructor
    · intro h1
      rw [hmono, ← map_one σ] at h1
      exact w847326 c ⟨1, one_pos, by rw [σ.injective h1, one_pow]⟩
    · rintro ⟨q, hq, hmem⟩
      obtain ⟨M, hM, w432456⟩ := w785081 (∏ j, ν j ^ c j) q hq
        (by rw [← w895296]; exact w344617 ν w221587 b w580621 _ hmem)
      have w225853 := w792868 (∏ j, μ j ^ c j)
        ⟨L * M, Nat.mul_pos w262360 hM, by rw [pow_mul, ← w141207, w432456]⟩
      rw [hmono, w141207, w225853, map_one]
  obtain ⟨w419095, B, y, hsn, hy, w763410, w357537, w581189⟩ :=
    w889232 n (fun j => σ (ν j)) w179408 r (w803121 n (Module.finrank ℚ K) w888046) b w224255 hiff
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Fin n → ℤ,
      E = fun j (i : Fin n) => if hi : (i : ℕ) < w419095 then B j ⟨i, hi⟩ else 0 := ⟨_, rfl⟩
  have w568634 : ∀ (x : Fin n → ℂ) j, w337575 x (E j) =
      w337575 (fun i : Fin w419095 => x (Fin.castLE hsn i)) (B j) := fun x j => by
    rw [hE]; exact w008864 hsn x (B j)
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → ℂ,
      y' = fun (i : Fin n) => if hi : (i : ℕ) < w419095 then y ⟨i, hi⟩ else 1 := ⟨_, rfl⟩
  have w297888 : (fun i : Fin w419095 => y' (Fin.castLE hsn i)) = y := funext fun i => by
    simp [hy', i.2]
  have w804547 : w069693 y' := fun i => by
    rw [hy']
    by_cases hi : (i : ℕ) < w419095
    · simp only [hi, dite_true]; exact hy _
    · simp [hi]
  have w557827 : ∀ j, σ (ν j) = w337575 y' (E j) := fun j => by
    rw [w568634, w297888]; exact w357537 j
  have w871607 : ∀ j i, |E j i| ≤ (D₀ : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact w763410 _ _
    · simp
  obtain ⟨m₁, hm₁⟩ := hneg
  obtain ⟨ε, t₁, hε, rfl⟩ : ∃ ε t, ε < 2 ∧ m₁ = 2 * t + ε :=
    ⟨m₁ % 2, m₁ / 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod m₁ 2).symm⟩
  obtain ⟨ρ, q₁, hρ, rfl⟩ : ∃ ρ q, ρ < L ∧ t₁ = L * q + ρ :=
    ⟨t₁ % L, t₁ / L, Nat.mod_lt _ w262360, (Nat.div_add_mod t₁ L).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K,
      c = fun s => if ‖σ (α s)‖ = R then e s * α s ^ ε * μ s ^ ρ else 0 := ⟨_, rfl⟩
  have w674590 : ∀ q, w429092 (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε) =
      ((R : ℂ) ^ 2) ^ (L * q + ρ) * ∑ s, σ (c s) * σ (ν s) ^ q := by
    intro q
    rw [w429092, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    by_cases hs : ‖σ (α s)‖ = R
    · simp only [hs, ↓reduceIte, map_mul, map_pow, hνs]
      rw [pow_add (σ (α s)), pow_mul (σ (α s)), hsq s hs, mul_pow, pow_add (σ (μ s)),
        pow_mul (σ (μ s))]
      ring
    · simp [hs]
  have w924505 : ∀ q, (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε)).re =
      (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [w674590]
    have h1 : ((R : ℂ) ^ 2) ^ (L * q + ρ) = (((R ^ 2) ^ (L * q + ρ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have w119855 : (∑ s, σ (c s) * σ (ν s) ^ q₁).re < 0 := by
    have h1 := hm₁
    rw [w924505] at h1
    by_contra hcon
    push Not at hcon
    exact absurd h1 (not_lt.2 (mul_nonneg (pow_nonneg (sq_nonneg R) _) hcon))
  have hR : R ≠ 0 := by
    rintro rfl
    have h1 := hm₁
    rw [w429092, Finset.filter_false_of_mem (fun s _ => norm_ne_zero_iff.2 (w979449 s)),
      Finset.sum_empty] at h1
    simp at h1
  have w043364 : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  have hch : ∀ s, w321066 (c s) ≤ (Hc : ℝ) := fun s => by
    have w586594 : (ρ : ℝ) ≤ L := by exact_mod_cast hρ.le
    have w316566 : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    rw [hc, w882193]; dsimp only
    split_ifs
    · have h1 := w081099 (e s * α s ^ ε) (μ s ^ ρ)
      have h2 := w081099 (e s) (α s ^ ε)
      rw [w817100] at h1 h2
      have h3 := w491374 s
      have h4 := w845982 s
      have h5 := w066438 s
      have w911673 := w767044 (α s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ),
        mul_le_mul_of_nonneg_right w316566 w911673,
        mul_le_mul_of_nonneg_right (w586594.trans w257914) (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [w973360]; positivity
  have w129852 : ∀ s, ‖σ (c s)‖ ≤ (3 : ℝ) ^ (Module.finrank ℚ K * Hc) := fun s => by
    refine ((w928473 K).2.2.2.2.2 σ (c s)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (w893363 (Module.finrank ℚ K * Hc))
    have w579870 : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    push_cast
    exact mul_le_mul_of_nonneg_left (hch s) w579870
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin (2 * n) → K, cc = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c ⟨i, hi⟩ else τ (c ⟨i - n, by have := i.isLt; omega⟩) :=
    ⟨_, rfl⟩
  obtain ⟨w221971, hee⟩ : ∃ w221971 : Fin (2 * n) → Fin n → ℤ, w221971 = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have w286148 : ∀ x : Fin n → ℂ, w069693 x → w964535 (fun i => σ (cc i)) w221971 x =
      ((2 * ∑ s, (σ (c s) * w337575 x (E s)).re : ℝ) : ℂ) := fun x hx => by
    have h1 := w777958 σ τ c E x
    simp_rw [hτ] at h1
    rw [hcc, hee]
    exact h1.trans (w920735 _ E hx)
  have w344951 : ∀ i j, |w221971 i j| ≤ (D₀ : ℤ) := by
    intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact w871607 _ _
    · rw [Pi.neg_apply, abs_neg]; exact w871607 _ _
  have w925926 : ∀ i, w321066 (cc i) ≤ (Hc : ℝ) := by
    intro i
    rw [hcc]; dsimp only
    split_ifs
    · exact hch _
    · rw [w673009]; exact hch _
  have w312585 : ∀ q : ℕ, ∑ s, (σ (c s) * w337575 (fun i => y' i ^ q) (E s)).re =
      (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [w021291, ← w557827]
  rcases hMin K σ n (2 * n) D₀ Hc cc w221971 w344951 w925926
      (fun x hx => by rw [w286148 x hx, Complex.ofReal_im]) with hpos | ⟨xs, hxs, w768740⟩
  · exfalso
    have h1 := hpos _ (w284836 w804547 q₁)
    rw [w286148 _ (w284836 w804547 q₁), Complex.ofReal_re, w312585] at h1
    linarith
  have hxs' : 2 * (∑ s, σ (c s) * w337575 xs (E s)).re ≤ -1 / (δ : ℝ) := by
    have h1 := w768740
    rw [w286148 xs hxs, Complex.ofReal_re, ← Complex.re_sum] at h1
    exact h1
  have hz : w069693 (fun j => w337575 xs (E j)) := fun j => w028474 hxs _
  have w663722 : ∀ c' : Fin n → ℤ, w337575 (fun j => σ (ν j)) c' = 1 →
      w337575 (fun j => w337575 xs (E j)) c' = 1 := by
    intro c' hc'
    have hres : w069693 (fun i : Fin w419095 => xs (Fin.castLE hsn i)) := fun i => hxs _
    have h1 := w581189 _ hres c' hc'
    simpa only [w568634] using h1
  have w753540 : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ w496017 n k) →
      w337575 (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖w337575 (fun j => σ (ν j)) c' - 1‖ := by
    intro c' w266330 w713276
    rw [hmono] at w713276 ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => w713276 (by rw [h1, map_one])
    have w291673 : w321066 (∏ j, ν j ^ c' j) ≤ ((n * w496017 n k * w888046 : ℕ) : ℝ) := by
      refine ((w928473 K).2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
      calc ∑ j, w321066 (ν j ^ c' j)
          ≤ ∑ _j : Fin n, ((w496017 n k : ℝ) * (w888046 : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [w558923]
            have h1 : |((c' j : ℤ) : ℝ)| ≤ w496017 n k := by exact_mod_cast w266330 j
            exact mul_le_mul h1 (w251070 j) (w767044 _) (Nat.cast_nonneg _)
        _ = ((n * w496017 n k * w888046 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h2 := w245047 σ _ hw1 _ w291673
    rw [w493070]
    push_cast
    exact h2
  have w532320 : 0 < k := by rw [w082246]; exact Nat.succ_pos _
  have w336326 : 0 < κ := by rw [w493070]; positivity
  obtain ⟨q, w094685, w423175, hqz⟩ := w537813 n (fun j => σ (ν j)) (fun j => w337575 xs (E j))
    w179408 hz w663722 k κ w532320 w336326 w753540 (N₀ / (2 * L) + 1)
  have w337904 : ‖(∑ s, σ (c s) * σ (ν s) ^ q) - ∑ s, σ (c s) * w337575 xs (E s)‖ ≤
      n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s, ‖σ (c s) * σ (ν s) ^ q - σ (c s) * w337575 xs (E s)‖
        ≤ ∑ _s : Fin n, (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (w129852 s) (hqz s).le (norm_nonneg _) (by positivity)
      _ = n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have w795422 := (Complex.re_le_norm _).trans w337904
  rw [Complex.sub_re] at w795422
  have w522544 : (0 : ℝ) < δ := by
    rw [w930953]; unfold w055708; positivity
  have w036682 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) ≤ 1 / (2 * δ) := by
    have w942730 : (k : ℝ) = 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by
      rw [w082246]; push_cast; ring
    rw [w942730]
    have hA : (0 : ℝ) ≤ 4 * n * 3 ^ (Module.finrank ℚ K * Hc) := by positivity
    have hpos : (0 : ℝ) < 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by positivity
    have h1 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) *
        (1 / (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1))) =
        2 * n * 3 ^ (Module.finrank ℚ K * Hc) /
          (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1) := by
      ring
    rw [h1, div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have w285364 : (∑ s, σ (c s) * σ (ν s) ^ q).re ≤ -((1 / (δ : ℝ)) / 4) := by
    have h1 : 2 * (∑ s, σ (c s) * σ (ν s) ^ q).re ≤
        2 * (∑ s, σ (c s) * w337575 xs (E s)).re +
          2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) := by linarith
    have h3 := hxs'
    have h5 : -1 / (δ : ℝ) = -(1 / δ) := by ring
    rw [h5] at h3
    have w911673 : (1 : ℝ) / (2 * δ) = (1 / δ) / 2 := by ring
    linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s, ‖σ (α s)‖ = R := by
    by_contra hcon
    push Not at hcon
    have h1 := hm₁
    rw [w429092, Finset.filter_false_of_mem (fun s _ => hcon s), Finset.sum_empty] at h1
    simp at h1
  have w870891 : R ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [← hs₀]
    refine ((w928473 K).2.2.2.2.2 σ (α s₀)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (w893363 (Module.finrank ℚ K * h))
    push_cast
    exact mul_le_mul_of_nonneg_left (w066438 s₀) (Nat.cast_nonneg _)
  have w954463 : (1 : ℝ) ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := one_le_pow₀ (by norm_num)
  have w402961 : R ^ ε ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    interval_cases ε
    · simpa using w954463
    · simpa using w870891
  have w509288 : w376929 n (Module.finrank ℚ K) h =
      4 * δ * 3 ^ (Module.finrank ℚ K * h) := by
    rw [w930953, w436225, w882193, w333739, w578719]
    simp only [w376929]
  have w126389 : (w376929 n (Module.finrank ℚ K) h : ℝ) =
      4 * δ * (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [w509288]; push_cast; ring
  have hW : w500123 n (Module.finrank ℚ K) h = 2 * Lt * (w850194 n k κ + 2) := by
    rw [w493070, w082246, w930953, w436225, w882193, w333739, w578719]
    simp only [w500123]
  have hP : 0 < 2 * L := by omega
  have hdm := Nat.div_add_mod N₀ (2 * L)
  have w245098 := Nat.mod_lt N₀ hP
  have hm1 := Nat.mul_le_mul_left (2 * L) w094685
  have w801041 : q + 1 ≤ N₀ / (2 * L) + 1 + w850194 n k κ := w423175
  have w304552 := Nat.mul_le_mul_left (2 * L) w801041
  have w078760 := Nat.mul_le_mul_right (w850194 n k κ + 1) w642148
  have w324491 : 1 ≤ Lt := le_trans w262360 w642148
  refine ⟨2 * (L * q + ρ) + ε, ?_, ?_, ?_⟩
  · exact w695076 hdm w245098 hm1
  · rw [hW]
    exact w300262 hdm w304552 w078760 w324491 hρ (Nat.lt_succ_iff.1 hε)
  · have w158248 : 0 < (R ^ 2) ^ (L * q + ρ) := pow_pos w043364 _
    have hb := mul_le_mul_of_nonneg_left w402961
      (mul_nonneg w158248.le (mul_pos (by norm_num : (0 : ℝ) < 4) w522544).le)
    rw [w924505]
    calc (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re
        ≤ (R ^ 2) ^ (L * q + ρ) * -((1 / (δ : ℝ)) / 4) :=
          mul_le_mul_of_nonneg_left w285364 w158248.le
      _ = -((R ^ 2) ^ (L * q + ρ) / (4 * δ)) := by ring
      _ ≤ -((R ^ 2) ^ (L * q + ρ) * R ^ ε / (4 * δ * 3 ^ (Module.finrank ℚ K * h))) := by
          rw [neg_le_neg_iff, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) w522544)
            (pow_pos (by norm_num : (0 : ℝ) < 3) _)) (mul_pos (by norm_num : (0 : ℝ) < 4) w522544)]
          nlinarith
      _ = -(R ^ (2 * (L * q + ρ) + ε)) / w376929 n (Module.finrank ℚ K) h := by
          rw [w126389, pow_add, pow_mul]; ring

end w439130.v447140.v204334
