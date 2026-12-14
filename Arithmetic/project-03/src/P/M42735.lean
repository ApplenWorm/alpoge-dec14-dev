module
public import P.M26121

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

private theorem w029304 {Q : ℕ} (hQ : 0 < Q) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : ⌊a * Q⌋₊ = ⌊b * Q⌋₊) : |a - b| < 1 / Q := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 := Nat.floor_le (mul_nonneg ha hQ'.le)
  have h2 := Nat.lt_floor_add_one (a * Q)
  have h3 := Nat.floor_le (mul_nonneg hb hQ'.le)
  have h4 := Nat.lt_floor_add_one (b * Q)
  rw [h] at h1 h2
  rw [abs_sub_lt_iff, lt_div_iff₀ hQ', lt_div_iff₀ hQ', sub_mul, sub_mul]
  constructor <;> linarith

private theorem w632289 {n Q : ℕ} (hQ : 0 < Q) (w : Fin n → ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ n ∧ ∃ b : Fin n → ℤ, ∀ j, |(q : ℝ) * w j - b j| < 1 / Q := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  let f : ℕ → Fin n → Fin Q := fun q j =>
    ⟨⌊Int.fract ((q : ℝ) * w j) * Q⌋₊,
      (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hQ'.le)).2
        (by simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one ((q : ℝ) * w j)) hQ')⟩
  have key : ∀ x y : ℕ, x < y → y ≤ Q ^ n → f x = f y →
      ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ n ∧ ∃ b : Fin n → ℤ, ∀ j, |(q : ℝ) * w j - b j| < 1 / Q := by
    intro x y hlt hy hfe
    refine ⟨y - x, by omega, by omega, fun j => ⌊(y : ℝ) * w j⌋ - ⌊(x : ℝ) * w j⌋, fun j => ?_⟩
    have hj : ⌊Int.fract ((x : ℝ) * w j) * Q⌋₊ = ⌊Int.fract ((y : ℝ) * w j) * Q⌋₊ :=
      congrArg (fun g : Fin n → Fin Q => ((g j : Fin Q) : ℕ)) hfe
    have h := w029304 hQ (Int.fract_nonneg _) (Int.fract_nonneg _) hj
    rw [abs_sub_comm] at h
    convert h using 2
    rw [Nat.cast_sub hlt.le]
    simp only [Int.fract]
    push_cast
    ring
  have hc : (Finset.univ : Finset (Fin n → Fin Q)).card < (Finset.range (Q ^ n + 1)).card := by
    simp
  obtain ⟨x, hx, y, hy, hxy, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (f := f) (fun _ _ => Finset.mem_univ _)
  rw [Finset.mem_range] at hx hy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h (by omega) hf
  · exact key y x h (by omega) hf.symm

private theorem w845841 {K F : Type*} [Field K] [FunLike F K ℝ]
    [MonoidWithZeroHomClass F K ℝ] (p : F) {n : ℕ} {μ : Fin n → K} (hμ : ∀ j, μ j ≠ 0)
    (b : Fin n → ℤ) :
    Real.log (p (∏ j, μ j ^ b j)) = ∑ j, (b j : ℝ) * Real.log (p (μ j)) := by
  rw [map_prod, Real.log_prod]
  · exact Finset.sum_congr rfl fun j _ => by rw [map_zpow₀, Real.log_zpow]
  · intro j _
    exact (map_ne_zero p).2 (zpow_ne_zero _ (hμ j))

private theorem w077457 {K F : Type*} [Field K] [FunLike F K ℝ]
    [MonoidWithZeroHomClass F K ℝ] [NonnegHomClass F K ℝ] (p : F) {y : K} {m : ℕ}
    (hm : 0 < m) (hy : y ^ m = 1) : p y = 1 := by
  have h : p y ^ m = 1 := by rw [← map_pow, hy, map_one]
  exact (pow_eq_one_iff_of_nonneg (apply_nonneg p y) hm.ne').1 h

private theorem w261971 {K F : Type*} [Field K] [FunLike F K ℝ]
    [MonoidWithZeroHomClass F K ℝ] [NonnegHomClass F K ℝ] (p : F) {n : ℕ} {μ : Fin n → K}
    (hμ : ∀ j, μ j ≠ 0) {c : Fin n → ℤ} (hc : ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ c j) ^ m = 1) :
    ∑ j, (c j : ℝ) * Real.log (p (μ j)) = 0 := by
  obtain ⟨m, hm, h⟩ := hc
  rw [← w845841 p hμ, w077457 p hm h, Real.log_one]

private theorem w642672 {K F : Type*} [Field K] [FunLike F K ℝ]
    [MonoidWithZeroHomClass F K ℝ] (p : F) {n : ℕ} {μ : Fin n → K} (hμ : ∀ j, μ j ≠ 0)
    {x : Fin n → ℝ} (hx : ∑ j, x j * Real.log (p (μ j)) = 0) {q ε : ℝ} {b : Fin n → ℤ}
    (hb : ∀ j, |q * x j - b j| ≤ ε) :
    |Real.log (p (∏ j, μ j ^ b j))| ≤ ε * ∑ j, |Real.log (p (μ j))| := by
  have e : Real.log (p (∏ j, μ j ^ b j)) =
      ∑ j, ((b j : ℝ) - q * x j) * Real.log (p (μ j)) := by
    rw [w845841 p hμ]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hx, mul_zero,
      sub_zero]
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)

private theorem w047373 (w951729 : w637014) {K : Type} [Field K]
    [NumberField K] {n : ℕ} {μ : Fin n → K} {h : ℕ} (hμ : ∀ j, μ j ≠ 0)
    (w491374 : ∀ j, w321066 (μ j) ≤ h) {x : Fin n → ℝ}
    (hxw : ∀ w : InfinitePlace K, ∑ j, x j * Real.log (w (μ j)) = 0)
    (hxv : ∀ v : FinitePlace K, ∑ j, x j * Real.log (v (μ j)) = 0) {q ε : ℝ} (hε : 0 ≤ ε)
    {b : Fin n → ℤ} (hb : ∀ j, |q * x j - b j| ≤ ε) :
    w321066 (∏ j, μ j ^ b j) ≤ ε * (n * h) := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hfin : (⋃ j, Function.mulSupport fun v : FinitePlace K => v (μ j)).Finite :=
    Set.finite_iUnion fun j => FinitePlace.hasFiniteMulSupport (hμ j)
  set T := hfin.toFinset
  have hT : ∀ v : FinitePlace K, v ∉ T → ∀ j, v (μ j) = 1 := by
    intro v w573381 j
    by_contra w713276
    exact w573381 (hfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨j, w713276⟩))
  have hsupp : ∀ z : K, (∀ v : FinitePlace K, v ∉ T → v z = 1) →
      ∑ᶠ v : FinitePlace K, |Real.log (v z)| = ∑ v ∈ T, |Real.log (v z)| := by
    intro z hz
    apply finsum_eq_sum_of_support_subset
    intro v w573381
    by_contra w674706
    exact w573381 (by simp [hz v w674706])
  have hy0 : (∏ j, μ j ^ b j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hμ j)
  have hyT : ∀ v : FinitePlace K, v ∉ T → v (∏ j, μ j ^ b j) = 1 := by
    intro v w573381
    simp [map_prod, map_zpow₀, hT v w573381]
  have hj : ∀ j, ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w (μ j))| +
      ∑ v ∈ T, |Real.log (v (μ j))| = 2 * (Module.finrank ℚ K : ℝ) * w321066 (μ j) := by
    intro j
    rw [w951729 K (μ j) (hμ j), hsupp (μ j) (fun v w573381 => hT v w573381 j)]
  have key : 2 * (Module.finrank ℚ K : ℝ) * w321066 (∏ j, μ j ^ b j) ≤
      2 * (Module.finrank ℚ K : ℝ) * (ε * (n * h)) := by
    rw [w951729 K _ hy0, hsupp _ hyT]
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (ε * ∑ j, |Real.log (w (μ j))|) +
          ∑ v ∈ T, ε * ∑ j, |Real.log (v (μ j))| := by
          gcongr with w _ v _
          · exact w642672 w hμ (hxw w) hb
          · exact w642672 v hμ (hxv v) hb
      _ = ε * ∑ j, (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w (μ j))| +
          ∑ v ∈ T, |Real.log (v (μ j))|) := by
          simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
          rw [Finset.sum_comm (s := (Finset.univ : Finset (InfinitePlace K))),
            Finset.sum_comm (s := T)]
          congr 1
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ε * ∑ _j : Fin n, 2 * (Module.finrank ℚ K : ℝ) * h := by
          rw [Finset.sum_congr rfl fun j _ => hj j]
          gcongr with j
          exact w491374 j
      _ = 2 * (Module.finrank ℚ K : ℝ) * (ε * (n * h)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact le_of_mul_le_mul_left key (by positivity)

private theorem w904703 (w476359 : w218396) (w951729 : w637014)
    {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Fin n → K} {h : ℕ} (hμ : ∀ j, μ j ≠ 0)
    (w491374 : ∀ j, w321066 (μ j) ≤ h) {x : Fin n → ℝ}
    (hxw : ∀ w : InfinitePlace K, ∑ j, x j * Real.log (w (μ j)) = 0)
    (hxv : ∀ v : FinitePlace K, ∑ j, x j * Real.log (v (μ j)) = 0) {q : ℝ} {b : Fin n → ℤ}
    (hb : ∀ j, |q * x j - b j| ≤
      1 / ((n * h * w601773 (Module.finrank ℚ K) + 2 * n + 2 : ℕ) : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ b j) ^ m = 1 := by
  have hy0 : (∏ j, μ j ^ b j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hμ j)
  apply w476359 K _ hy0
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hL : (0 : ℝ) < w601773 (Module.finrank ℚ K) := by
    unfold w601773
    positivity
  have hle := w047373 w951729 hμ w491374 hxw hxv (by positivity) hb
  refine hle.trans_lt ?_
  rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) hL]
  push_cast
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) h))
    hL.le, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem w644594 (w476359 : w218396) (w951729 : w637014)
    {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Fin n → K} {h : ℕ} (hμ : ∀ j, μ j ≠ 0)
    (w491374 : ∀ j, w321066 (μ j) ≤ h) {w : Fin n → ℝ}
    (hww : ∀ p : InfinitePlace K, ∑ j, w j * Real.log (p (μ j)) = 0)
    (hwv : ∀ p : FinitePlace K, ∑ j, w j * Real.log (p (μ j)) = 0)
    (w118788 : ∀ b : Fin n → ℤ, (∀ j, |b j| ≤ w803121 n (Module.finrank ℚ K) h) →
      (∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ b j) ^ m = 1) → ∑ j, (b j : ℝ) * w j = 0) :
    w = 0 := by
  by_contra hw
  obtain ⟨j₀, w095346⟩ : ∃ j, w j ≠ 0 := by
    by_contra! H
    exact hw (funext H)
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j => |w j|)
    ⟨j₀, Finset.mem_univ _⟩
  have hM : 0 < |w k| := (abs_pos.2 w095346).trans_le (hk j₀ (Finset.mem_univ _))
  set x : Fin n → ℝ := fun j => w j / |w k| with hx
  have hx1 : ∀ j, |x j| ≤ 1 := fun j => by
    rw [hx, abs_div, abs_abs, div_le_one hM]
    exact hk j (Finset.mem_univ _)
  have hxk : x k ^ 2 = 1 := by
    rw [hx, div_pow, sq_abs, div_self (pow_ne_zero 2 (abs_pos.1 hM))]
  have hsum : ∀ (a : Fin n → ℝ), ∑ j, x j * a j = (∑ j, w j * a j) / |w k| := fun a => by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hx]; ring
  have hxw : ∀ p : InfinitePlace K, ∑ j, x j * Real.log (p (μ j)) = 0 := fun p => by
    rw [hsum, hww p, zero_div]
  have hxv : ∀ p : FinitePlace K, ∑ j, x j * Real.log (p (μ j)) = 0 := fun p => by
    rw [hsum, hwv p, zero_div]
  set Q := n * h * w601773 (Module.finrank ℚ K) + 2 * n + 2 with hQ
  have w307765 : 0 < Q := by omega
  have w669174 : (0 : ℝ) < Q := by exact_mod_cast w307765
  obtain ⟨q, hq, w890949, b, hb⟩ := w632289 w307765 x
  have hb' : ∀ j, |(q : ℝ) * x j - b j| ≤ 1 / Q := fun j => (hb j).le
  have hrel := w904703 w476359 w951729 hμ w491374 hxw hxv hb'
  have w146387 : (1 : ℝ) / Q ≤ 1 := by
    rw [div_le_one w669174]
    exact_mod_cast w307765
  have w755737 : (q : ℝ) ≤ (Q ^ n : ℕ) := by exact_mod_cast w890949
  have w162088 : ∀ j, |b j| ≤ w803121 n (Module.finrank ℚ K) h := by
    intro j
    have h1 := abs_le.1 (hb' j)
    have h2 := abs_le.1 (hx1 j)
    have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h3 : (q : ℝ) * x j ≤ q := by nlinarith
    have h4 : -(q : ℝ) ≤ q * x j := by nlinarith
    have h5 : |(b j : ℝ)| ≤ ((Q ^ n + 1 : ℕ) : ℝ) := by
      push_cast at w755737 ⊢
      rw [abs_le]
      constructor <;> linarith
    have w911673 : ((|b j| : ℤ) : ℝ) ≤ ((w803121 n (Module.finrank ℚ K) h : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      exact_mod_cast h5
    exact_mod_cast w911673
  have w579418 : ∑ j, (b j : ℝ) * x j = 0 := by
    rw [Finset.sum_congr rfl fun j _ => mul_comm (b j : ℝ) (x j), hsum,
      Finset.sum_congr rfl fun j _ => mul_comm (w j) (b j : ℝ), w118788 b w162088 hrel, zero_div]
  have w220495 : ∀ j, (q : ℝ) * x j ^ 2 - 1 / Q ≤ (b j : ℝ) * x j := by
    intro j
    have h1 : ((q : ℝ) * x j - b j) * x j ≤ 1 / Q := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc |(q : ℝ) * x j - b j| * |x j| ≤ 1 / Q * 1 :=
            mul_le_mul (hb' j) (hx1 j) (abs_nonneg _) (by positivity)
        _ = 1 / Q := mul_one _
    nlinarith
  have w800715 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => w220495 j
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, w579418] at w800715
  have hsq : 1 ≤ ∑ j, x j ^ 2 :=
    hxk ▸ Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ k)
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have w293824 : (n : ℝ) * (1 / Q) < 1 := by
    rw [mul_one_div, div_lt_one w669174]
    exact_mod_cast (show n < Q by omega)
  nlinarith [one_le_mul_of_one_le_of_one_le w094685 hsq]

private theorem w459064 {n : ℕ} (S : Finset (Fin n → ℤ)) {c : Fin n → ℤ}
    (hc : (fun j => (c j : ℚ)) ∈ Submodule.span ℚ
      (Set.range fun s : S => fun j => ((s : Fin n → ℤ) j : ℚ))) :
    ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (S : Set (Fin n → ℤ)) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hc
  obtain ⟨q, w190203, z, hz⟩ : ∃ q : ℤ, q ≠ 0 ∧ ∃ z : S → ℤ, ∀ s, (z s : ℚ) = q * a s := by
    refine ⟨∏ s, ((a s).den : ℤ), Finset.prod_ne_zero_iff.2 fun s _ => by
        exact_mod_cast (a s).den_pos.ne',
      fun s => (a s).num * ∏ t ∈ Finset.univ.erase s, ((a t).den : ℤ), fun s => ?_⟩
    push_cast
    rw [← Finset.mul_prod_erase Finset.univ (fun t => ((a t).den : ℚ)) (Finset.mem_univ s),
      ← Rat.mul_den_eq_num]
    ring
  have hcj : ∀ j, ∑ s, a s * ((s : Fin n → ℤ) j : ℚ) = c j := fun j => by
    have := congrFun ha j
    simpa [Finset.sum_apply] using this
  have heq : q • c = ∑ s, z s • (s : Fin n → ℤ) := by
    ext j
    have h : ((q * c j : ℤ) : ℚ) = ((∑ s, z s * (s : Fin n → ℤ) j : ℤ) : ℚ) := by
      simp only [Int.cast_mul, Int.cast_sum, hz]
      rw [← hcj j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact_mod_cast h
  refine ⟨q, w190203, heq ▸ Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_⟩
  exact Submodule.subset_span s.2

private theorem w544742 (w476359 : w218396) (w951729 : w637014)
    {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Fin n → K} {h : ℕ} (hμ : ∀ j, μ j ≠ 0)
    (w491374 : ∀ j, w321066 (μ j) ≤ h) (S : Finset (Fin n → ℤ))
    (hS : ∀ b : Fin n → ℤ, (∀ j, |b j| ≤ w803121 n (Module.finrank ℚ K) h) →
      (∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ b j) ^ m = 1) → b ∈ S)
    {c : Fin n → ℤ} (hc : ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ c j) ^ m = 1) :
    (fun j => (c j : ℚ)) ∈
      Submodule.span ℚ (Set.range fun s : S => fun j => ((s : Fin n → ℤ) j : ℚ)) := by
  classical
  by_contra hnot
  obtain ⟨f, hfc, hfP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  set α : Fin n → ℚ := fun i => f fun j => if i = j then 1 else 0 with hα
  have hf : ∀ y : Fin n → ℚ, f y = ∑ i, y i * α i := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    rfl
  have w296595 : ∀ s ∈ S, ∑ i, (s i : ℚ) * α i = 0 := by
    intro s hs
    have w428092 : f (fun j => (s j : ℚ)) ∈ (Submodule.span ℚ
        (Set.range fun s : S => fun j => ((s : Fin n → ℤ) j : ℚ))).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)
    rw [hfP, Submodule.mem_bot, hf] at w428092
    exact w428092
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (⨅ p : InfinitePlace K,
      LinearMap.ker (innerₛₗ ℝ (WithLp.toLp 2 fun j => Real.log (p (μ j))))) ⊓
    (⨅ p : FinitePlace K,
      LinearMap.ker (innerₛₗ ℝ (WithLp.toLp 2 fun j => Real.log (p (μ j)))))
  have hmem : ∀ y : EuclideanSpace ℝ (Fin n), y ∈ W ↔
      (∀ p : InfinitePlace K, ∑ j, y j * Real.log (p (μ j)) = 0) ∧
      (∀ p : FinitePlace K, ∑ j, y j * Real.log (p (μ j)) = 0) := by
    intro y
    simp [W, Submodule.mem_iInf, PiLp.inner_apply]
  have w263212 : ∀ b : Fin n → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ b j) ^ m = 1) →
      (WithLp.toLp 2 fun j => (b j : ℝ) : EuclideanSpace ℝ (Fin n)) ∈ W := fun b hb =>
    (hmem _).2 ⟨fun p => by simpa using w261971 p hμ hb,
      fun p => by simpa using w261971 p hμ hb⟩
  set A : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j => (α j : ℝ) with hA
  set w454046 := W.starProjection A with w036672
  have hwv : w454046 ∈ W := W.starProjection_apply_mem A
  have hinner : ∀ b : Fin n → ℤ, (WithLp.toLp 2 fun j => (b j : ℝ) : EuclideanSpace ℝ (Fin n)) ∈ W →
      ∑ j, (b j : ℝ) * w454046 j = ∑ j, (b j : ℝ) * (α j : ℝ) := by
    intro b hb
    have h1 : inner ℝ (WithLp.toLp 2 fun j => (b j : ℝ) : EuclideanSpace ℝ (Fin n)) w454046 =
        inner ℝ (WithLp.toLp 2 fun j => (b j : ℝ) : EuclideanSpace ℝ (Fin n)) A := by
      rw [w036672, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hb]
    simpa [PiLp.inner_apply, hA, mul_comm] using h1
  have w579418 := w644594 w476359 w951729 hμ w491374 (w := fun j => w454046 j)
    ((hmem w454046).1 hwv).1 ((hmem w454046).1 hwv).2 fun b w162088 hb => by
      rw [hinner b (w263212 b hb)]
      exact_mod_cast w296595 b (hS b w162088 hb)
  have h0 : ((∑ j, (c j : ℚ) * α j : ℚ) : ℝ) = 0 := by
    push_cast
    rw [← hinner c (w263212 c hc)]
    simp [fun j => congrFun w579418 j]
  exact hfc (by rw [hf]; exact_mod_cast h0)

theorem w410985 : w522002 := by
  intro w476359 w951729 _ K _ _ n μ h hμ w491374
  classical
  set B := w803121 n (Module.finrank ℚ K) h
  set S : Finset (Fin n → ℤ) := (Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) B).filter
    fun c => ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ c j) ^ m = 1 with w677583
  have w903681 : ∀ c, c ∈ S ↔ (∀ j, |c j| ≤ B) ∧ ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ c j) ^ m = 1 := by
    intro c
    simp [S, Fintype.mem_piFinset, abs_le]
  have hrange : Set.range (fun i => (S.equivFin.symm i : Fin n → ℤ)) = ↑S := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).2
    · intro hx
      exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
  refine ⟨S.card, fun i => S.equivFin.symm i,
    fun i j => ((w903681 _).1 (S.equivFin.symm i).2).1 j,
    fun i => ((w903681 _).1 (S.equivFin.symm i).2).2, fun c hc => ?_⟩
  rw [hrange]
  exact w459064 S (w544742 w476359 w951729 hμ w491374 S
    (fun b hb hr => (w903681 b).2 ⟨hb, hr⟩) hc)

end w439130.v447140.v804606
