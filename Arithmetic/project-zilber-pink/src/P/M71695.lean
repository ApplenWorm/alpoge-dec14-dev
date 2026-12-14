import Mathlib
import P.M35830
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open MeasureTheory Metric

theorem w953864 (D : w063846) {x : w295602 D.n ℝ} (hx : x ∈ D.X) : (D.w569409 x).PosDef := by
  have h1 : x ∈ w715738 D.L := connectedComponentIn_subset (w715738 D.L) D.y₀ hx
  simp only [w715738, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem w256878 (D : w063846) {x : w295602 D.n ℝ} (hx : x ∈ D.X) (v : w295602 D.n ℝ) : 0 ≤ w770535 D x v := by
  have h := (w953864 D hx).posSemidef.dotProduct_mulVec_nonneg v
  simpa [w770535] using h

theorem w445956 (D : w063846) (y v : w295602 D.n ℝ) : w770535 D y (-v) = w770535 D y v := by
  simp [w770535, Matrix.mulVec_neg]

theorem w377654 (D : w063846) (y v : w295602 D.n ℝ) (l : ℝ) : v ⬝ᵥ (l • D.w569409 y) *ᵥ v = l * w770535 D y v := by
  have e : (l • D.w569409 y) *ᵥ v = l • (D.w569409 y *ᵥ v) := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [e, dotProduct_smul, smul_eq_mul, w770535]

theorem w438190 (w700616 : w879153) (D : w063846) {x : w295602 D.n ℝ} (hx : x ∈ D.X) (c₀ : ℕ)
    (hcomp : ∀ y ∈ D.X, ∀ v, w770535 D y v ≤ (1 + √(v974390 D x y)) ^ c₀ * w770535 D x v)
    {δ r A : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (hA : 1 ≤ A) (w207605 : (1 + √r) ^ c₀ * r / δ ≤ A)
    (s : Finset (w295602 D.n ℝ)) (hs : ∀ y ∈ s, y ∈ D.X ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ v974390 D y y') :
    ((s.filter (fun y => v974390 D x y ≤ r)).card : ℝ) ≤ (3 * A) ^ D.n := by
  set l : ℝ := (1 + √r) ^ c₀ / δ with hl
  have w308160 : 0 < l := by rw [hl]; positivity
  set s' := (s.filter (fun y => v974390 D x y ≤ r)).image (fun y => y - x) with hs'
  have hcard : s'.card = (s.filter (fun y => v974390 D x y ≤ r)).card :=
    Finset.card_image_of_injective _ sub_left_injective
  have hP : (s'.card : ℝ) ≤ (2 * √(l * r) + 1) ^ D.n := by
    apply w700616 D.n (l • D.w569409 x) (√(l * r)) s' ((w953864 D hx).smul w308160) (Real.sqrt_nonneg _)
    intro v w573381
    simp only [hs', Finset.mem_image, Finset.mem_filter] at w573381
    obtain ⟨y, ⟨hy, hyr⟩, rfl⟩ := w573381
    constructor
    · rw [w377654, Real.sq_sqrt (mul_nonneg w308160.le hr)]
      exact mul_le_mul_of_nonneg_left hyr w308160.le
    · intro w hw hvw
      simp only [hs', Finset.mem_image, Finset.mem_filter] at hw
      obtain ⟨y', ⟨hy', w297888⟩, rfl⟩ := hw
      have w713276 : y ≠ y' := fun h => hvw (by rw [h])
      have hsep : δ ≤ v974390 D y y' := (hs y hy).2 y' hy' w713276
      have w793224 := (hs y hy).1
      have hc := hcomp y w793224 (y' - y)
      have hsub : y - x - (y' - x) = -(y' - y) := by abel
      rw [hsub, w377654, w445956]
      have hmono : (1 + √(v974390 D x y)) ^ c₀ ≤ (1 + √r) ^ c₀ := by
        apply pow_le_pow_left₀ (by positivity)
        have := Real.sqrt_le_sqrt hyr
        linarith
      have w143865 := w256878 D hx (y' - y)
      rw [hl, div_mul_eq_mul_div, le_div_iff₀ hδ, one_mul]
      calc δ ≤ w770535 D y (y' - y) := hsep
        _ ≤ (1 + √(v974390 D x y)) ^ c₀ * w770535 D x (y' - y) := hc
        _ ≤ (1 + √r) ^ c₀ * w770535 D x (y' - y) := mul_le_mul_of_nonneg_right hmono w143865
  rw [← hcard]
  refine hP.trans ?_
  apply pow_le_pow_left₀ (by positivity)
  have h1 : l * r ≤ A := by
    rw [hl]
    calc (1 + √r) ^ c₀ / δ * r = (1 + √r) ^ c₀ * r / δ := by ring
      _ ≤ A := w207605
  have h2 : √(l * r) ≤ A := by
    calc √(l * r) ≤ √(A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = A := Real.sqrt_sq (by linarith)
  linarith

theorem w537967 (m q : ℕ) {u : ℝ} (hu : 0 ≤ u) : (m.choose q : ℝ) * u ^ q ≤ (1 + u) ^ m := by
  by_cases hq : q ≤ m
  · rw [add_comm, add_pow]
    have hmem : q ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have h := Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (m - i) * (m.choose i : ℝ))
      (fun i _ => by positivity) hmem
    calc (m.choose q : ℝ) * u ^ q = u ^ q * 1 ^ (m - q) * (m.choose q : ℝ) := by rw [one_pow, mul_one, mul_comm]
      _ ≤ _ := h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    positivity

theorem w022846 (q c₀ k j : ℕ) (hc₀ : 0 < c₀) (hk : 8 * q ≤ k) (w181692 : 8 ≤ k) :
    ((j : ℝ) + 1) ^ q ≤ 2 ^ (q + 1) * (8 * (c₀ : ℝ)) ^ q * (q.factorial : ℝ) *
      (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ (k / 4) := by
  set m := k / 4 with hm
  set u : ℝ := (j : ℝ) / ((k : ℝ) * c₀) with hu
  have w306636 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have w360354 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have w376869 : k ≤ 8 * (m + 1 - q) := by omega
  have w668075 : (k : ℝ) ≤ 8 * ((m + 1 - q : ℕ) : ℝ) := by exact_mod_cast w376869
  have hch := Nat.pow_le_choose (α := ℝ) q m
  have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  rw [div_le_iff₀ hfac] at hch
  have w649193 : (k : ℝ) ^ q ≤ 8 ^ q * ((m.choose q : ℝ) * q.factorial) := by
    have h1 : (k : ℝ) ^ q ≤ (8 * ((m + 1 - q : ℕ) : ℝ)) ^ q := pow_le_pow_left₀ w306636.le w668075 q
    calc (k : ℝ) ^ q ≤ (8 * ((m + 1 - q : ℕ) : ℝ)) ^ q := h1
      _ = 8 ^ q * ((m + 1 - q : ℕ) : ℝ) ^ q := by rw [mul_pow]
      _ ≤ 8 ^ q * ((m.choose q : ℝ) * q.factorial) := by gcongr
  have w427748 := w537967 m q hu0
  have w313712 : 1 ≤ (1 + u) ^ m := one_le_pow₀ (by linarith)
  have w602861 : (j : ℝ) ^ q = ((k : ℝ) * c₀) ^ q * u ^ q := by
    rw [hu, ← mul_pow]
    congr 1
    field_simp
  have hK0 : (j : ℝ) ^ q ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m := by
    rw [w602861]
    calc ((k : ℝ) * c₀) ^ q * u ^ q = (k : ℝ) ^ q * ((c₀ : ℝ) ^ q * u ^ q) := by ring
      _ ≤ (8 ^ q * ((m.choose q : ℝ) * q.factorial)) * ((c₀ : ℝ) ^ q * u ^ q) :=
          mul_le_mul_of_nonneg_right w649193 (by positivity)
      _ = (8 * (c₀ : ℝ)) ^ q * q.factorial * ((m.choose q : ℝ) * u ^ q) := by ring
      _ ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m :=
          mul_le_mul_of_nonneg_left w427748 (by positivity)
  have hj2 : ((j : ℝ) + 1) ^ q ≤ 2 ^ q * (1 + (j : ℝ) ^ q) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ q := by positivity
      have h2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      simp only [Nat.cast_zero, zero_add, one_pow]
      nlinarith
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h
      calc ((j : ℝ) + 1) ^ q ≤ (2 * (j : ℝ)) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
        _ = 2 ^ q * (j : ℝ) ^ q := by ring
        _ ≤ 2 ^ q * (1 + (j : ℝ) ^ q) := by
          have : (0:ℝ) ≤ 2 ^ q := by positivity
          nlinarith
  have hK1 : (1 : ℝ) ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial := by
    have hc1 : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
    have a : (1 : ℝ) ≤ (8 * (c₀ : ℝ)) ^ q := one_le_pow₀ (by linarith)
    have b : (1 : ℝ) ≤ q.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero q)
    nlinarith
  have hX : 0 ≤ (1 + u) ^ m := by positivity
  have w969836 : (0 : ℝ) ≤ 2 ^ q := by positivity
  have h3 : (1 + u) ^ m ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m := by nlinarith
  have h4 : ((j : ℝ) + 1) ^ q ≤ 2 ^ q * ((1 + u) ^ m + (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m) :=
    hj2.trans (mul_le_mul_of_nonneg_left (by linarith) w969836)
  have h5 := mul_le_mul_of_nonneg_left h3 w969836
  rw [pow_succ]
  nlinarith

theorem w888386 (S : Finset ℕ) : ∑ j ∈ S, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, S ⊆ Finset.range N :=
    ⟨S.sup id + 1, fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  have hS : S.image (fun j : ℕ => j + 1) ⊆ Finset.Ioo 0 (N + 1) := by
    intro i hi
    simp only [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    have := Finset.mem_range.1 (hN hj)
    simp only [Finset.mem_Ioo]
    omega
  have hsum := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have e2 : (2 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 2 := by norm_num
  calc ∑ j ∈ S, 1 / ((j : ℝ) + 1) ^ 2 = ∑ i ∈ S.image (fun j : ℕ => j + 1), ((i : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [one_div]
        push_cast
        ring
    _ ≤ ∑ i ∈ Finset.Ioo 0 (N + 1), ((i : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ ≤ 2 := by linarith

def w671006 (k c₀ m j : ℕ) : ℝ := 1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m

theorem w828440 (w205450 : w738794) (w700616 : w879153) (n c₀ c : ℕ) (hc₀ : 0 < c₀)
    (hN : ∀ D : w063846, D.n ≤ n → ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < w687699 D x y ∧ w687699 D x y * (1 + v974390 D y x / c₀) ≤ 1 ∧
      (∀ v, w770535 D x v ≤ (1 + √(v974390 D y x)) ^ c₀ * w770535 D y v))
    (hc1 : c₀ ≤ c) (w009678 : 8 * ((c₀ + 1) * n + 2) ≤ c) (hc3 : n ≤ c) (w148024 : 8 ≤ c)
    (w377287 : 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n ≤ c) :
    ∀ D : w063846, D.n ≤ n → ∀ (δ R : ℝ) (k : ℕ) (s : Finset (w295602 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
      (∀ y ∈ s, y ∈ D.X ∧ R ≤ v974390 D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ v974390 D y y') →
        ∑ y ∈ s, √(w687699 D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4) := by
  intro D w547519 δ R k s x hx hδ hδ1 hR w960916 hs
  set q := (c₀ + 1) * n + 2 with hq
  set m := k / 4 with hm
  set K : ℝ := 2 ^ (q + 1) * (8 * (c₀ : ℝ)) ^ q * ((q.factorial : ℕ) : ℝ) with hK
  set w465394 : ℝ := (3 : ℝ) * 3 ^ c₀ with w076856
  have w150789 : 2 * K * w465394 ^ n ≤ (c : ℝ) := w377287
  have w181692 : 8 ≤ k := by omega
  have w649193 : 8 * q ≤ k := by omega
  have w306636 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have w163954 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hcc : (c₀ : ℝ) ≤ c := by exact_mod_cast hc1
  have w652731 : (0 : ℝ) < c := by linarith
  set T : ℝ := 1 + 1 / (k * δ) with hT
  have w857782 : 1 ≤ T := by
    have : 0 ≤ 1 / ((k : ℝ) * δ) := by positivity
    rw [hT]; linarith
  set b : ℝ := 1 + R / c with hb
  have hb1 : 1 ≤ b := by
    have : 0 ≤ R / (c : ℝ) := by positivity
    rw [hb]; linarith
  have w055743 : 0 < b := by linarith
  have w563147 : ∀ y ∈ s, √(w687699 D x y ^ k) ≤ 1 / b ^ m * (1 / (1 + v974390 D x y / c₀) ^ m) := by
    intro y hy
    obtain ⟨w793224, w163894, -⟩ := hs y hy
    obtain ⟨w401770, w653026, -⟩ := hN D w547519 x hx y w793224
    have hsym : v974390 D y x = v974390 D x y := ((w205450 D y w793224).2.2.1 x hx).2.2.1
    rw [hsym] at w653026
    have w260074 : 0 ≤ v974390 D x y := w256878 D hx _
    set a : ℝ := 1 + v974390 D x y / c₀ with ha
    have hba : b ≤ a := by
      rw [hb, ha]
      have : R / (c : ℝ) ≤ v974390 D x y / c₀ := by
        calc R / (c : ℝ) ≤ R / c₀ := by gcongr
          _ ≤ v974390 D x y / c₀ := by gcongr
      linarith
    have w350689 : 1 ≤ a := le_trans hb1 hba
    have ha0 : 0 < a := by linarith
    have w462571 : (b ^ m * a ^ m) ^ 2 ≤ a ^ k := by
      calc (b ^ m * a ^ m) ^ 2 ≤ (a ^ m * a ^ m) ^ 2 := by gcongr
        _ = a ^ (4 * m) := by ring
        _ ≤ a ^ k := pow_le_pow_right₀ w350689 (by omega)
    have hP : 0 < (b ^ m * a ^ m) ^ 2 := by positivity
    have hrk : w687699 D x y ^ k ≤ 1 / (b ^ m * a ^ m) ^ 2 := by
      rw [le_div_iff₀ hP]
      calc w687699 D x y ^ k * (b ^ m * a ^ m) ^ 2 ≤ w687699 D x y ^ k * a ^ k := by gcongr
        _ = (w687699 D x y * a) ^ k := (mul_pow _ _ _).symm
        _ ≤ 1 := pow_le_one₀ (by positivity) w653026
    calc √(w687699 D x y ^ k) ≤ √((1 / (b ^ m * a ^ m)) ^ 2) := by
          rw [_root_.one_div_pow]; exact Real.sqrt_le_sqrt hrk
      _ = 1 / (b ^ m * a ^ m) := Real.sqrt_sq (by positivity)
      _ = 1 / b ^ m * (1 / a ^ m) := by rw [one_div_mul_one_div]
  have w866331 : ∀ y ∈ s, 1 / (1 + v974390 D x y / c₀) ^ m ≤ w671006 k c₀ m (⌊(k : ℝ) * v974390 D x y⌋₊) := by
    intro y hy
    have w260074 : 0 ≤ v974390 D x y := w256878 D hx _
    have hfl := Nat.floor_le (mul_nonneg w306636.le w260074)
    unfold w671006
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have : (⌊(k : ℝ) * v974390 D x y⌋₊ : ℝ) / (k * c₀) ≤ v974390 D x y / c₀ := by
      rw [div_le_div_iff₀ (by positivity) w163954]
      nlinarith
    linarith
  have hcomp : ∀ y ∈ D.X, ∀ v, w770535 D y v ≤ (1 + √(v974390 D x y)) ^ c₀ * w770535 D x v :=
    fun y hy v => (hN D w547519 y hy x hx).2.2 v
  have hs' : ∀ y ∈ s, y ∈ D.X ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ v974390 D y y' :=
    fun y hy => ⟨(hs y hy).1, (hs y hy).2.2⟩
  have hper : ∀ j : ℕ, ((s.filter (fun y => ⌊(k : ℝ) * v974390 D x y⌋₊ = j)).card : ℝ) * w671006 k c₀ m j ≤
      w465394 ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    have hw1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hw0 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hr0 : (0 : ℝ) ≤ ((j : ℝ) + 1) / k := by positivity
    have hA1 : (1 : ℝ) ≤ 3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by
      have h1 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (c₀ + 1) := one_le_pow₀ hw1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) w857782
    have w207605 : (1 + √(((j : ℝ) + 1) / k)) ^ c₀ * (((j : ℝ) + 1) / k) / δ ≤
        3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by
      have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hrw : ((j : ℝ) + 1) / k ≤ (j : ℝ) + 1 := by
        rw [div_le_iff₀ w306636]; nlinarith
      set r : ℝ := ((j : ℝ) + 1) / k with hr
      have hsq : √r ≤ 1 + r := by nlinarith [Real.sq_sqrt hr0, Real.sqrt_nonneg r]
      have h1 : 1 + √r ≤ 3 * ((j : ℝ) + 1) := by linarith
      have h2 : (1 + √r) ^ c₀ ≤ 3 ^ c₀ * ((j : ℝ) + 1) ^ c₀ := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 c₀
      have h3 : r / δ ≤ ((j : ℝ) + 1) * T := by
        have e : r / δ = ((j : ℝ) + 1) * (1 / (k * δ)) := by rw [hr, div_div, mul_one_div]
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hw0.le
        rw [hT]; linarith
      rw [mul_div_assoc]
      calc (1 + √r) ^ c₀ * (r / δ) ≤ (3 ^ c₀ * ((j : ℝ) + 1) ^ c₀) * (((j : ℝ) + 1) * T) :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = 3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by ring
    have w810971 := w438190 w700616 D hx c₀ hcomp hδ hr0 hA1 w207605 s hs'
    have hsub : s.filter (fun y => ⌊(k : ℝ) * v974390 D x y⌋₊ = j) ⊆
        s.filter (fun y => v974390 D x y ≤ ((j : ℝ) + 1) / k) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have hlt := Nat.lt_floor_add_one ((k : ℝ) * v974390 D x y)
      rw [hy.2] at hlt
      rw [le_div_iff₀ w306636, mul_comm]
      exact hlt.le
    have w780043 : ((s.filter (fun y => ⌊(k : ℝ) * v974390 D x y⌋₊ = j)).card : ℝ) ≤
        (w465394 * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n := by
      calc ((s.filter (fun y => ⌊(k : ℝ) * v974390 D x y⌋₊ = j)).card : ℝ)
          ≤ ((s.filter (fun y => v974390 D x y ≤ ((j : ℝ) + 1) / k)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (3 * (3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T)) ^ D.n := w810971
        _ ≤ (3 * (3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T)) ^ n := pow_le_pow_right₀ (by linarith) w547519
        _ = (w465394 * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n := by rw [w076856]; ring
    have w724196 := w022846 q c₀ k j hc₀ w649193 w181692
    rw [← hm] at w724196
    have hX : 0 < (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m := by positivity
    have w036682 : ((j : ℝ) + 1) ^ ((c₀ + 1) * n) / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m ≤
        K / ((j : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ hX (by positivity), ← pow_add]
      exact w724196
    unfold w671006
    calc ((s.filter (fun y => ⌊(k : ℝ) * v974390 D x y⌋₊ = j)).card : ℝ) *
          (1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m)
        ≤ (w465394 * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n * (1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m) :=
          mul_le_mul_of_nonneg_right w780043 (by positivity)
      _ = w465394 ^ n * T ^ n * (((j : ℝ) + 1) ^ ((c₀ + 1) * n) / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m) := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ w465394 ^ n * T ^ n * (K / ((j : ℝ) + 1) ^ 2) := by gcongr
      _ = w465394 ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by ring
  have hsum : ∑ y ∈ s, √(w687699 D x y ^ k) ≤ 1 / b ^ m * (w465394 ^ n * T ^ n * K * 2) := by
    have w736210 : ∀ j, 0 ≤ w671006 k c₀ m j := fun j => by unfold w671006; positivity
    calc ∑ y ∈ s, √(w687699 D x y ^ k)
        ≤ ∑ y ∈ s, 1 / b ^ m * w671006 k c₀ m (⌊(k : ℝ) * v974390 D x y⌋₊) :=
          Finset.sum_le_sum (fun y hy => (w563147 y hy).trans
            (mul_le_mul_of_nonneg_left (w866331 y hy) (by positivity)))
      _ = 1 / b ^ m * ∑ y ∈ s, w671006 k c₀ m (⌊(k : ℝ) * v974390 D x y⌋₊) := by rw [Finset.mul_sum]
      _ = 1 / b ^ m * ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * v974390 D x y⌋₊),
            ((s.filter (fun y => ⌊(k : ℝ) * v974390 D x y⌋₊ = j)).card : ℝ) * w671006 k c₀ m j := by
          rw [Finset.sum_comp (w671006 k c₀ m) (fun y => ⌊(k : ℝ) * v974390 D x y⌋₊)]
          simp only [nsmul_eq_mul]
      _ ≤ 1 / b ^ m * ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * v974390 D x y⌋₊),
            w465394 ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun j _ => hper j)
      _ = 1 / b ^ m * (w465394 ^ n * T ^ n * K *
            ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * v974390 D x y⌋₊), 1 / ((j : ℝ) + 1) ^ 2) := by
          simp only [Finset.mul_sum]
      _ ≤ 1 / b ^ m * (w465394 ^ n * T ^ n * K * 2) := by
          have h0 : 0 ≤ w465394 ^ n * T ^ n * K := by positivity
          have h1 := w888386 (s.image (fun y => ⌊(k : ℝ) * v974390 D x y⌋₊))
          gcongr
  calc ∑ y ∈ s, √(w687699 D x y ^ k) ≤ 1 / b ^ m * (w465394 ^ n * T ^ n * K * 2) := hsum
    _ = (2 * K * w465394 ^ n) * T ^ n / b ^ m := by ring
    _ ≤ c * T ^ c / b ^ m := by
        have h2 : T ^ n ≤ T ^ c := pow_le_pow_right₀ w857782 hc3
        gcongr

theorem w738745 : w383423 := by
  intro w205450 w356157 w700616 n
  obtain ⟨c₀, hc₀, hN⟩ := w356157 n
  set w201609 : ℝ := 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n with hCf
  refine ⟨c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈w201609⌉₊, by omega, ?_⟩
  apply w828440 w205450 w700616 n c₀ _ hc₀
    (fun D hD x hx y hy => ⟨(hN D hD x hx y hy).1, (hN D hD x hx y hy).2.1, (hN D hD x hx y hy).2.2.2.1⟩)
    (by omega) (by omega) (by omega) (by omega)
  have h1 := Nat.le_ceil w201609
  have h2 : ((⌈w201609⌉₊ : ℕ) : ℝ) ≤ ((c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈w201609⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith

end w581521.w926680
