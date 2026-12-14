module

public import P.M76324

@[expose] public section

open Finset Real
noncomputable section
namespace w357961.v816579.v601317
open v174784 v174784.w826420
variable {V : Type} [Fintype V] [Nonempty V]

private theorem w217339 (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem w403559 (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n) (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi (le_of_not_ge hij)
  have h1 := w217339 g (Nat.zero_le i)
  have h2 := w217339 g hij
  have h3 := w217339 g hj
  have h4 := abs_sub_le (g i) (g 0) (g j)
  rw [hn] at h3
  rw [abs_sub_comm] at h2
  rw [sum_range_zero] at h1
  linarith

def w518530 (y : V → v297605) (θ : ℝ) (p : v297605) : Prop := p ∈ Set.range y ∧ ∀ v, w295566 θ (y v) ≤ w295566 θ p

omit [Fintype V] [Nonempty V] in
theorem w518530.le {y : V → v297605} {θ θ' : ℝ} {p q : v297605} (hp : w518530 y θ p) (hq : w518530 y θ' q) :
    w295566 θ q ≤ w295566 θ p := by
  obtain ⟨⟨v, rfl⟩, -⟩ := hq
  exact hp.2 v

theorem w518530.v576076 {y : V → v297605} {θ : ℝ} {p : v297605} (hp : w518530 y θ p) : v928440 (Set.range y) θ = w295566 θ p :=
  le_antisymm (w275308 hp.2) (w004513 (v192681 y) hp.1 θ)

theorem w084357 (y : V → v297605) : ∃ P : ℝ → v297605, (∀ θ, w518530 y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose pick w816570 using fun g : v297605 → ℝ => Finite.exists_max fun v => g (y v)
  refine ⟨fun θ => y (pick (w295566 θ)), fun θ => ⟨⟨_, rfl⟩, w816570 _⟩, ?_⟩
  have : w295566 (2 * π) = w295566 0 := by
    funext p
    simp [w295566]
  simp only [this]

private theorem w209716 (φ a b : ℝ) (e : v297605) :
    sin (b - a) * w295566 φ e = sin (b - φ) * w295566 a e - sin (a - φ) * w295566 b e := by
  simp only [w295566, sin_sub]
  ring

omit [Fintype V] [Nonempty V] in
theorem w518530.v034485 {y : V → v297605} {φ a b : ℝ} {p q : v297605} (hp : w518530 y a p) (hq : w518530 y b q) (ha : φ ≤ a) (hab : a < b)
    (hb : b ≤ φ + π) : w295566 φ q ≤ w295566 φ p := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact hp.le hq
  have hpos : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : w295566 a (q - p) ≤ 0 := by rw [w491865]; linarith [hp.le hq]
  have h4 : 0 ≤ w295566 b (q - p) := by rw [w491865]; linarith [hq.le hp]
  have h5 : sin (b - a) * w295566 φ (q - p) ≤ 0 := by
    rw [w209716]
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 h3, mul_nonneg h2 h4]
  have w911673 := nonpos_of_mul_nonpos_right h5 hpos
  rw [w491865] at w911673
  linarith

private def w842031 (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem w769197 {y : V → v297605} {P : ℝ → v297605} (hP : ∀ θ, w518530 y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |w295566 φ (P b) - w295566 φ (P a)| ≤
      w842031 (fun θ => w295566 φ (P θ)) φ (v928440 (Set.range y) φ) (v928440 (Set.range y) (φ + π)) b -
      w842031 (fun θ => w295566 φ (P θ)) φ (v928440 (Set.range y) φ) (v928440 (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, w295566 φ (P θ) ≤ v928440 (Set.range y) φ := fun θ => w004513 (v192681 y) (hP θ).1 φ
  have hm : ∀ θ, -w295566 φ (P θ) ≤ v928440 (Set.range y) (φ + π) := fun θ =>
    w579733 φ (P θ) ▸ w004513 (v192681 y) (hP θ).1 (φ + π)
  have w665068 : b ≤ φ → w295566 φ (P a) ≤ w295566 φ (P b) := fun h => by
    have := (hP a).v034485 (φ := φ - π) (hP b) (by linarith [hφ.2]) hab (by linarith)
    have e := fun p => w579733 (φ - π) p
    rw [sub_add_cancel] at e
    rw [e, e]
    linarith
  have down : φ < a → b ≤ φ + π → w295566 φ (P b) ≤ w295566 φ (P a) := fun h h' => (hP a).v034485 (hP b) h.le hab h'
  have w285731 : φ + π < a → w295566 φ (P a) ≤ w295566 φ (P b) := fun h => by
    have := (hP a).v034485 (φ := φ + π) (hP b) h.le hab (by linarith [hφ.1])
    rw [w579733, w579733] at this
    linarith
  have := hM a; have := hM b; have := hm a; have := hm b
  rw [abs_le]
  simp only [w842031]
  by_cases h1 : b ≤ φ
  · have := w665068 h1
    rw [ite_eq_left h1, ite_eq_left (hab.le.trans h1)]
    constructor <;> linarith
  by_cases h2 : b ≤ φ + π
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (hab.le.trans h2)]
    split_ifs with h3
    · constructor <;> linarith
    · have := down (not_le.1 h3) h2
      constructor <;> linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with h3 h4
  · constructor <;> linarith
  · constructor <;> linarith
  · have := w285731 (not_le.1 h4)
    constructor <;> linarith

omit [Nonempty V] in
theorem w705997 {y : V → v297605} {P : ℝ → v297605} (hP : ∀ θ, w518530 y θ (P θ)) (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |w295566 φ (P (t (i + 1)) - P (t i))| ≤
      2 * (v928440 (Set.range y) φ + v928440 (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => 2 * (v928440 (Set.range y) φ + v928440 (Set.range y) (φ + π)) -
      ∑ i ∈ range n, |w295566 φ (P (t (i + 1)) - P (t i))|) π := fun φ => by
    simp only [w579733, abs_neg]
    rw [add_assoc φ, ← two_mul π, w073624, add_comm (v928440 _ φ)]
  obtain ⟨ψ, hψ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  rw [← sub_nonneg, e, sub_nonneg]
  set G := w842031 (fun θ => w295566 ψ (P θ)) ψ (v928440 (Set.range y) ψ) (v928440 (Set.range y) (ψ + π)) with hG
  calc ∑ i ∈ range n, |w295566 ψ (P (t (i + 1)) - P (t i))|
      ≤ ∑ i ∈ range n, (G (t (i + 1)) - G (t i)) := sum_le_sum fun i hi => by
        rw [w491865]
        exact w769197 hP hψ (h0 ▸ ht.monotone (Nat.zero_le i)) (ht (Nat.lt_succ_self i))
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = G (2 * π) - G 0 := by rw [sum_range_sub fun i => G (t i), h0, hn]
    _ = _ := by
        simp only [hG, w842031]
        rw [ite_eq_left hψ.1, ite_eq_right (by linarith [hψ.2, pi_pos]), ite_eq_right (by linarith [hψ.2]), hP0]
        ring

private theorem w409602 {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hq : 0 ≤ θ / (2 * π / n) := div_nonneg hθ.1 hα.le
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα, mul_div_cancel₀ _ hn'.ne']
    exact hθ.2.le
  · have h1 := (le_div_iff₀ hα).1 (Nat.floor_le hq)
    have h2 := (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one (θ / (2 * π / n)))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem w353478 (y : V → v297605) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → v297605), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |w295566 φ (p (i + 1) - p i)| ≤ 2 * (v928440 (Set.range y) φ + v928440 (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, v928440 (Set.range y) θ ≤ w295566 θ (p i) + η := by
  obtain ⟨P, hP, hP0⟩ := w084357 y
  obtain ⟨R, w221876, hR⟩ := (v192681 y).exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have w890221 : (n : ℝ) * (2 * π / n) = 2 * π := mul_div_cancel₀ _ hn'.ne'
  have w740289 : 4 * R * (2 * π / n) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm η, ← div_le_iff₀ hη]
    exact hn.le
  refine ⟨n, fun i => P (i * (2 * π / n)), by simp [w890221, hP0], ?_, fun θ => ?_⟩
  · exact w705997 hP hP0 (t := fun i => i * (2 * π / n))
      (fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hα) (by simp) w890221
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  have w365541 : ∀ q, w295566 θ q = w295566 (θ - k • (2 * π)) q := fun q => by
    simp only [w295566, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  obtain ⟨i, hi, hd⟩ := w409602 (Nat.cast_pos.1 hn') hk
  have w399197 : ∀ q ∈ Set.range y, 2 * ‖q‖ * dist (θ - k • (2 * π)) (i * (2 * π / n)) ≤ 2 * R * (2 * π / n) :=
    fun q hq => mul_le_mul (by linarith [hR q hq]) hd dist_nonneg (by positivity)
  refine ⟨i, hi, w275308 fun v => ?_⟩
  have h1 := w191981 (θ - k • (2 * π)) (i * (2 * π / n)) (y v)
  have h2 := w191981 (i * (2 * π / n)) (θ - k • (2 * π)) (P (i * (2 * π / n)))
  rw [dist_comm] at h2
  rw [w365541, w365541]
  linarith [(hP (i * (2 * π / n))).2 v, w399197 _ ⟨v, rfl⟩, w399197 _ (hP (i * (2 * π / n))).1]

end w357961.v816579.v601317
