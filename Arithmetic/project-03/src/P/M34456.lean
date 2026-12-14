import P.M75304
import P.M77423

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 NumberField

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


private theorem w934369 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K)
    (w814361 : ∀ s, β s ≠ 0) (w909999 : ∀ s, w321066 (β s) ≤ h) :
    ∃ (L : ℕ) (E : Fin n → Fin n → ℤ) (y : Fin n → ℂ), 0 < L ∧
      L ≤ w026530 (Module.finrank ℚ K) ∧ w069693 y ∧
      (∀ s j, |E s j| ≤ (w684701 n (w803121 n (Module.finrank ℚ K)
        (2 * h * w026530 (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ s, σ ((β s * (τ (β s))⁻¹) ^ L) = w337575 y (E s)) ∧
      ∀ z : Fin n → ℂ, w069693 z → ∀ k : ℕ, 0 < k → ∃ q : ℕ,
        ∀ s, ‖σ ((β s * (τ (β s))⁻¹) ^ L) ^ q - w337575 z (E s)‖ < 1 / (k : ℝ) := by
  have w863199 : w227852 := w821790
  have w831082 : w005845 :=
    w410985 w169508 w648385 w317386
  have w889232 : w688536 := w636651
  have w537813 : w068704 := w518086
  have w928473 : w643663 := w317386
  classical
  obtain ⟨L, w262360, w642148, w792868⟩ := w863199 K
  set Lt := w026530 (Module.finrank ℚ K) with w578719
  set w888046 := 2 * h * Lt with w333739
  have w607208 : ∀ s, τ (β s) ≠ 0 := fun s => (map_ne_zero τ).2 (w814361 s)
  have w319248 : ∀ s, σ (β s) ≠ 0 := fun s => (map_ne_zero σ).2 (w814361 s)
  have w673009 : ∀ x : K, w321066 (τ x) = w321066 x := (w928473 K).2.2.2.2.1 τ
  have w257914 : (L : ℝ) ≤ Lt := by exact_mod_cast w642148
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (w814361 s) (inv_ne_zero (w607208 s))
  have w221587 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have w957338 : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have w038970 : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [w957338, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (w319248 s))]
  have w491374 : ∀ s, w321066 (μ s) ≤ 2 * h := fun s => by
    have h1 := w081099 (β s) (τ (β s))⁻¹
    rw [w197409, w673009] at h1
    have := w909999 s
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
  have w871607 : ∀ j i, |E j i| ≤
      (w684701 n (w803121 n (Module.finrank ℚ K) w888046) : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact w763410 _ _
    · simp
  refine ⟨L, E, y', w262360, w642148, w804547, w871607, fun s => by rw [← hμs, ← hνs]; exact w557827 s, ?_⟩
  intro z hz k w532320
  have w663722 : ∀ c' : Fin n → ℤ, w337575 (fun j => σ (ν j)) c' = 1 →
      w337575 (fun j => w337575 z (E j)) c' = 1 := by
    intro c' hc'
    have hres : w069693 (fun i : Fin w419095 => z (Fin.castLE hsn i)) := fun i => hz _
    have h1 := w581189 _ hres c' hc'
    simpa only [w568634] using h1
  have w220343 := w928473 K
  set κ := 3 ^ (Module.finrank ℚ K * (n * w496017 n k * w888046 + 1)) with w493070
  have w753540 : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ w496017 n k) →
      w337575 (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖w337575 (fun j => σ (ν j)) c' - 1‖ := by
    intro c' w266330 w713276
    rw [hmono] at w713276 ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => w713276 (by rw [h1, map_one])
    have w767044 : ∀ x : K, 0 ≤ w321066 x := w220343.2.2.1
    have w291673 : w321066 (∏ j, ν j ^ c' j) ≤ ((n * w496017 n k * w888046 : ℕ) : ℝ) := by
      refine (w220343.2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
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
  have w336326 : 0 < κ := by rw [w493070]; positivity
  have hzt : w069693 (fun j => w337575 z (E j)) := fun j => w028474 hz _
  obtain ⟨q, -, -, hqz⟩ := w537813 n (fun j => σ (ν j)) (fun j => w337575 z (E j))
    w179408 hzt w663722 k κ w532320 w336326 w753540 0
  exact ⟨q, fun s => by rw [← hμs, ← hνs]; exact hqz s⟩

private theorem w753164 (p b μ R : ℂ) (hb : b ^ 2 = R ^ 2 * μ) (L q r ε : ℕ) :
    p * b ^ (2 * (L * q + r) + ε) = (R ^ 2) ^ (L * q + r) * (p * (b ^ ε * μ ^ r) * (μ ^ L) ^ q) := by
  rw [pow_add b, pow_mul b, hb, mul_pow, pow_add μ (L * q) r, pow_mul μ]
  ring

open Polynomial in
theorem w379103 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K)
    (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K) (P : Fin n → K[X])
    (w814361 : ∀ i, β i ≠ 0) (w909999 : ∀ i, w321066 (β i) ≤ h)
    (w627885 : ∀ i j, w321066 ((P i).coeff j) ≤ h) :
    ∃ (L : ℕ) (c : ℕ → ℕ → Fin (2 * n) → K[X]) (E : Fin (2 * n) → Fin n → ℤ) (y : Fin n → ℂ),
      0 < L ∧ L ≤ w026530 (Module.finrank ℚ K) ∧ w069693 y ∧
      (∀ i j, |E i j| ≤ (w684701 n (w803121 n (Module.finrank ℚ K)
          (2 * h * w026530 (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ r ε, r < L → ε < 2 → ∀ i j, w321066 ((c r ε i).coeff j) ≤
          ((2 * h + 2 * h * w026530 (Module.finrank ℚ K) + 2 : ℕ) : ℝ)) ∧
      (∀ r ε i, (c r ε i).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree) ∧
      (∀ r ε (x : ℝ) z, w069693 z →
          (w964535 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).im = 0) ∧
      (∀ r ε q (x : ℝ), w035868 (fun i => σ (β i)) (fun i => (P i).map σ) x
          (2 * (L * q + r) + ε) = (w966123 (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
            (w964535 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E (fun j => y j ^ q)).re) ∧
      (∀ r ε q (x : ℝ), (∀ z, w069693 z →
          0 ≤ (w964535 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) →
          0 ≤ w035868 (fun i => σ (β i)) (fun i => (P i).map σ) x (2 * (L * q + r) + ε)) ∧
      (w389237 (fun i => σ (β i)) (fun i => (P i).map σ) → ∀ r ε,
        ∀ᶠ x : ℝ in Filter.atTop, ∀ z, w069693 z →
          0 ≤ (w964535 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) := by
  classical
  have w928473 : w643663 := w317386
  obtain ⟨L, E, y, w262360, w642148, hy, w871607, w557827, w692779⟩ :=
    w934369 σ τ hτ n h β w814361 w909999
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  simp only [← hμs] at w557827 w692779
  have w319248 : ∀ s, σ (β s) ≠ 0 := fun s => (_root_.map_ne_zero σ).2 (w814361 s)
  have w673009 : ∀ x : K, w321066 (τ x) = w321066 x := (w928473 K).2.2.2.2.1 τ
  have w767044 : ∀ x : K, 0 ≤ w321066 x := (w928473 K).2.2.1
  have w957338 : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, _root_.map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hsq : ∀ s, ‖σ (β s)‖ = w966123 (fun i => σ (β i)) →
      σ (β s) ^ 2 = (w966123 (fun i => σ (β i)) : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (β s)) ≠ 0 := (_root_.map_ne_zero _).2 (w319248 s)
    have hm : σ (β s) * starRingEnd ℂ (σ (β s)) =
        (w966123 (fun i => σ (β i)) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [w957338, ← hm]
    field_simp
  have w491374 : ∀ s, w321066 (μ s) ≤ 2 * h := fun s => by
    have h1 := w081099 (β s) (τ (β s))⁻¹
    rw [w197409, w673009] at h1
    have := w909999 s
    rw [hμs]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → Fin n → K[X], c = fun r ε s =>
      if ‖σ (β s)‖ = w966123 (fun i => σ (β i)) then P s * C (β s ^ ε * μ s ^ r)
      else 0 := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ → ℕ → Fin (2 * n) → K[X], cc = fun r ε (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c r ε ⟨i, hi⟩
      else (c r ε ⟨i - n, by have := i.isLt; omega⟩).map τ := ⟨_, rfl⟩
  obtain ⟨w221971, hee⟩ : ∃ w221971 : Fin (2 * n) → Fin n → ℤ, w221971 = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have hcomp : σ.comp τ = (starRingEnd ℂ).comp σ := RingHom.ext fun a => by simp [hτ]
  have hconj : ∀ (p : K[X]) (x : ℝ),
      (p.map τ).eval₂ σ (x : ℂ) = starRingEnd ℂ (p.eval₂ σ (x : ℂ)) := by
    intro p x
    rw [eval₂_map, hcomp, Polynomial.hom_eval₂, Complex.conj_ofReal]
  have w286148 : ∀ r ε (x : ℝ) (z : Fin n → ℂ), w069693 z →
      w964535 (fun i => (cc r ε i).eval₂ σ (x : ℂ)) w221971 z =
        ((2 * ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * w337575 z (E s)).re : ℝ) : ℂ) := by
    intro r ε x z hz
    rw [← w920735 _ E hz, w964535, w448238]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ¬ (n + (s : ℕ) < n) := by omega
    simp [hcc, hee, h1, s.2, hconj]
  have w674590 : ∀ r ε q (x : ℝ), ∑ i ∈ w141269 (fun i => σ (β i)),
      ((P i).map σ).eval (x : ℂ) * σ (β i) ^ (2 * (L * q + r) + ε) =
      ((w966123 (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) *
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q := by
    intro r ε q x
    rw [w141269, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    beta_reduce
    by_cases hs : ‖σ (β s)‖ = w966123 (fun i => σ (β i))
    · rw [if_pos hs, if_pos hs, eval_map, eval₂_mul, eval₂_C]
      simp only [_root_.map_mul, _root_.map_pow]
      rw [w753164 _ _ _ _ (hsq s hs)]
    · simp [hs]
  have w383448 : ∀ r ε q (x : ℝ), w035868 (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (w966123 (fun i => σ (β i)) ^ 2) ^ (L * q + r) *
        (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re := by
    intro r ε q x
    simp only [w035868]
    rw [w674590 r ε q x]
    have h1 : ((w966123 (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) =
        (((w966123 (fun i => σ (β i)) ^ 2) ^ (L * q + r) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have w365541 : ∀ r ε q (x : ℝ), w035868 (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (w966123 (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
        (w964535 (fun i => (cc r ε i).eval₂ σ (x : ℂ)) w221971 (fun j => y j ^ q)).re := by
    intro r ε q x
    rw [w383448, w286148 r ε x _ (w284836 hy q), Complex.ofReal_re, Complex.re_sum]
    have h2 : ∀ s, w337575 (fun j => y j ^ q) (E s) = σ (μ s ^ L) ^ q := fun s => by
      rw [w021291, w557827]
    simp only [h2]
    ring
  have w702812 : ∀ r ε, r < L → ε < 2 → ∀ s j, w321066 ((c r ε s).coeff j) ≤
      ((2 * h + 2 * h * w026530 (Module.finrank ℚ K) + 2 : ℕ) : ℝ) := by
    intro r ε hr hε s j
    have w975158 : (r : ℝ) ≤ w026530 (Module.finrank ℚ K) := by exact_mod_cast hr.le.trans w642148
    have w316566 : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    have w427098 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    rw [hc]; dsimp only
    split_ifs
    · rw [coeff_mul_C]
      have h1 := w081099 ((P s).coeff j) (β s ^ ε * μ s ^ r)
      have h2 := w081099 (β s ^ ε) (μ s ^ r)
      rw [w817100, w817100] at h2
      have h3 := w491374 s
      have h4 := w627885 s j
      have h5 := w909999 s
      have w911673 := w767044 (β s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
        mul_le_mul_of_nonneg_right w316566 w911673,
        mul_le_mul_of_nonneg_right w975158 (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [coeff_zero, w973360]; positivity
  have w744135 : ∀ r ε s, (c r ε s).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree := by
    intro r ε s
    rw [hc]; dsimp only
    split_ifs
    · exact (natDegree_mul_C_le _ _).trans (Finset.le_sup (f := fun i => (P i).natDegree)
        (Finset.mem_univ s))
    · rw [natDegree_zero]; exact Nat.zero_le _
  refine ⟨L, cc, w221971, y, w262360, w642148, hy, ?_, ?_, ?_, ?_, w365541, ?_, ?_⟩
  · intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact w871607 _ _
    · rw [Pi.neg_apply, abs_neg]; exact w871607 _ _
  · intro r ε hr hε i j
    rw [hcc]; dsimp only
    split_ifs
    · exact w702812 r ε hr hε _ j
    · rw [coeff_map, w673009]; exact w702812 r ε hr hε _ j
  · intro r ε i
    rw [hcc]; dsimp only
    split_ifs
    · exact w744135 r ε _
    · exact natDegree_map_le.trans (w744135 r ε _)
  · intro r ε x z hz
    rw [w286148 r ε x z hz, Complex.ofReal_im]
  · intro r ε q x hg
    rw [w365541]
    exact mul_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _) two_pos.le)
      (hg _ (w284836 hy q))
  · rintro ⟨X, hX⟩ r ε
    filter_upwards [Filter.eventually_ge_atTop X] with x hx z hz
    rw [w286148 r ε x z hz, Complex.ofReal_re]
    by_contra hneg
    obtain ⟨G, w281082⟩ : ∃ G : ℝ,
        G = ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * w337575 z (E s)).re := ⟨_, rfl⟩
    have hG : G < 0 := by rw [w281082]; have := not_le.1 hneg; linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ s, ‖(c r ε s).eval₂ σ (x : ℂ)‖ := ⟨_, rfl⟩
    have w646646 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun s _ => norm_nonneg _
    obtain ⟨k, hk⟩ := exists_nat_gt (M / -G)
    have w306636 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg w646646 (by linarith)) hk
    obtain ⟨q, hq⟩ := w692779 z hz k (by exact_mod_cast w306636)
    have w337904 : ‖∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q -
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * w337575 z (E s)‖ ≤ M * (1 / k) := by
      rw [← Finset.sum_sub_distrib, hM, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hq s).le (norm_nonneg _)
    have w011475 : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * w337575 z (E s)).re = G := by
      rw [w281082, Complex.re_sum]
    have w795422 := (Complex.re_le_norm _).trans w337904
    rw [Complex.sub_re, w011475] at w795422
    have hMk : M * (1 / (k : ℝ)) < -G := by
      rw [mul_one_div, div_lt_iff₀ w306636]
      rw [div_lt_iff₀ (neg_pos.2 hG)] at hk
      linarith
    have hS : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re < 0 := by linarith
    have hV := hX x hx (2 * (L * q + r) + ε)
    rw [w383448] at hV
    rcases eq_or_ne (w966123 (fun i => σ (β i))) 0 with w221876 | w221876
    · have w736210 : G = 0 := by
        rw [w281082]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hs : ¬ ‖σ (β s)‖ = w966123 (fun i => σ (β i)) := by
          rw [w221876]; exact norm_ne_zero_iff.2 (w319248 s)
        simp [hc, hs]
      linarith
    · have w043364 : 0 < w966123 (fun i => σ (β i)) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 w221876))
      exact absurd hV (not_le.2 (mul_neg_of_pos_of_neg (pow_pos w043364 _) hS))

end w439130.v447140.v204334
