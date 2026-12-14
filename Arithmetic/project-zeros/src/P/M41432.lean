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

theorem w403559 (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n)
    (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]; exact this hj hi (by omega)
  have h1 := w217339 g (Nat.zero_le i)
  have h2 := w217339 g hij
  have h3 := w217339 g hj
  rw [range_zero, sum_empty, sub_zero] at h1
  rw [hn] at h3
  linarith [abs_sub_le (g i) (g 0) (g j), abs_sub_comm (g i) (g j)]

def w518530 (y : V → v297605) (θ : ℝ) (p : v297605) : Prop := p ∈ Set.range y ∧ ∀ v, w295566 θ (y v) ≤ w295566 θ p

omit [Fintype V] [Nonempty V] in
theorem w518530.le {y : V → v297605} {θ θ' : ℝ} {p q : v297605} (hp : w518530 y θ p) (hq : w518530 y θ' q) :
    w295566 θ q ≤ w295566 θ p := by
  obtain ⟨v, rfl⟩ := hq.1
  exact hp.2 v

theorem w518530.v576076 {y : V → v297605} {θ : ℝ} {p : v297605} (hp : w518530 y θ p) :
    v928440 (Set.range y) θ = w295566 θ p := by
  obtain ⟨v, rfl⟩ := hp.1
  exact le_antisymm (w275308 hp.2) (w859311 y v θ)

theorem w084357 (y : V → v297605) : ∃ P : ℝ → v297605, (∀ θ, w518530 y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose v w573381 using fun f : v297605 → ℝ => Finite.exists_max (f ∘ y)
  have h : w295566 (2 * π) = w295566 0 := by funext p; simp [w295566]
  exact ⟨fun θ => y (v (w295566 θ)), fun θ => ⟨⟨_, rfl⟩, w573381 (w295566 θ)⟩, congrArg (y ∘ v) h⟩

omit [Fintype V] [Nonempty V] in
theorem w518530.v034485 {y : V → v297605} {φ a b : ℝ} {p q : v297605} (hp : w518530 y a p) (hq : w518530 y b q) (ha : φ ≤ a)
    (hab : a < b)
    (hb : b ≤ φ + π) : w295566 φ q ≤ w295566 φ p := by
  rcases ha.eq_or_lt with rfl | ha
  · exact hp.le hq
  have h1 := hp.le hq
  have h2 := hq.le hp
  have s1 := sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith)
  have s2 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have w624511 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : sin (b - a) * (w295566 φ q - w295566 φ p) =
      sin (b - φ) * (w295566 a q - w295566 a p) - sin (a - φ) * (w295566 b q - w295566 b p) := by
    simp only [w295566, sin_sub]; ring
  nlinarith [mul_nonneg s2 (sub_nonneg.2 h1), mul_nonneg w624511 (sub_nonneg.2 h2)]

private def w842031 (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem w769197 {y : V → v297605} {P : ℝ → v297605} (hP : ∀ θ, w518530 y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |w295566 φ (P b) - w295566 φ (P a)| ≤
      w842031 (fun θ => w295566 φ (P θ)) φ (v928440 (Set.range y) φ) (v928440 (Set.range y) (φ + π)) b -
      w842031 (fun θ => w295566 φ (P θ)) φ (v928440 (Set.range y) φ) (v928440 (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, w295566 φ (P θ) ≤ v928440 (Set.range y) φ ∧
      -w295566 φ (P θ) ≤ v928440 (Set.range y) (φ + π) := fun θ => by
    obtain ⟨v, w573381⟩ := (hP θ).1
    rw [← w573381, ← w579733]; exact ⟨w859311 y v φ, w859311 y v _⟩
  have hsub : ∀ p, w295566 (φ - π) p = -w295566 φ p := fun p => by
    have := w579733 (φ - π) p; rw [sub_add_cancel] at this; linarith
  have w665068 : b ≤ φ → w295566 φ (P a) ≤ w295566 φ (P b) := fun h => by
    have := w518530.v034485 (φ := φ - π) (hP a) (hP b) (by linarith [hφ.2]) hab (by linarith)
    rw [hsub, hsub] at this; linarith
  have down : φ < a → b ≤ φ + π → w295566 φ (P b) ≤ w295566 φ (P a) := fun h h' =>
    w518530.v034485 (hP a) (hP b) h.le hab h'
  have w285731 : φ + π < a → w295566 φ (P a) ≤ w295566 φ (P b) := fun h => by
    have := w518530.v034485 (φ := φ + π) (hP a) (hP b) h.le hab (by linarith [hφ.1])
    rw [w579733, w579733] at this; linarith
  obtain ⟨w350689, w158765⟩ := hM a
  obtain ⟨hb1, hb2⟩ := hM b
  simp only [w842031]
  rw [abs_le]
  rcases le_or_gt b φ with h1 | h1
  · rw [if_pos h1, if_pos (hab.le.trans h1)]; constructor <;> linarith [w665068 h1]
  rcases le_or_gt a φ with h2 | h2
  · rw [if_neg (not_le.2 h1), if_pos h2]; split_ifs <;> constructor <;> linarith
  rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
  rcases le_or_gt b (φ + π) with h3 | h3
  · rw [if_pos h3, if_pos (hab.le.trans h3)]; constructor <;> linarith [down h2 h3]
  rw [if_neg (not_le.2 h3)]
  rcases le_or_gt a (φ + π) with h4 | h4
  · rw [if_pos h4]; constructor <;> linarith
  · rw [if_neg (not_le.2 h4)]; constructor <;> linarith [w285731 h4]

omit [Nonempty V] in
theorem w705997 {y : V → v297605} {P : ℝ → v297605} (hP : ∀ θ, w518530 y θ (P θ))
    (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |w295566 φ (P (t (i + 1)) - P (t i))| ≤
      2 * (v928440 (Set.range y) φ + v928440 (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => ∑ i ∈ range n, |w295566 φ (P (t (i + 1)) - P (t i))| -
      2 * (v928440 (Set.range y) φ + v928440 (Set.range y) (φ + π))) π := fun φ => by
    simp only [w579733, abs_neg, add_assoc, ← two_mul, w073624 (Set.range y) φ]; ring
  rw [← sub_nonpos]
  obtain ⟨φ, hφ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  refine e.trans_le (sub_nonpos.2 ?_)
  set C := w842031 (fun θ => w295566 φ (P θ)) φ (v928440 (Set.range y) φ) (v928440 (Set.range y) (φ + π))
    with hC
  calc _ ≤ ∑ i ∈ range n, (C (t (i + 1)) - C (t i)) := sum_le_sum fun i hi => by
        rw [w491865]
        exact w769197 hP hφ (h0 ▸ ht.monotone i.zero_le) (ht i.lt_succ_self)
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = C (t n) - C (t 0) := sum_range_sub (fun i => C (t i)) n
    _ = _ := by
        rw [hn, h0, hC]
        simp only [w842031]
        rw [if_neg (show ¬ 2 * π ≤ φ by linarith [hφ.2, pi_pos]),
          if_neg (show ¬ 2 * π ≤ φ + π by linarith [hφ.2]), if_pos hφ.1, hP0]
        ring

private theorem w409602 {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hα : 0 < 2 * π / n := div_pos two_pi_pos (Nat.cast_pos.2 hn)
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα]
    have : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
    linarith [hθ.2]
  have h1 := Nat.floor_le (div_nonneg hθ.1 hα.le)
  have h2 := Nat.lt_floor_add_one (θ / (2 * π / n))
  rw [le_div_iff₀ hα] at h1
  rw [div_lt_iff₀ hα] at h2
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith

theorem w353478 (y : V → v297605) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → v297605), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |w295566 φ (p (i + 1) - p i)| ≤
      2 * (v928440 (Set.range y) φ + v928440 (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, v928440 (Set.range y) θ ≤ w295566 θ (p i) + η := by
  obtain ⟨R, hR, hy⟩ := (v192681 y).exists_pos_norm_le
  obtain ⟨P, hP, hP0⟩ := w084357 y
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have w143865 : (0 : ℝ) < n := (div_pos (by positivity) hη).trans hn
  set α := 2 * π / n with w232351
  have hα : 0 < α := div_pos two_pi_pos w143865
  have hnα : (n : ℝ) * α = 2 * π := by rw [w232351]; field_simp
  have hR' : 4 * R * α < η := by
    rw [div_lt_iff₀ hη] at hn
    have := congrArg (4 * R * ·) hnα
    nlinarith
  refine ⟨n, fun i => P (i * α), by simp [hnα, hP0], fun φ => ?_, fun θ => ?_⟩
  · exact w705997 hP hP0 (t := fun i => i * α)
      (fun a b h => mul_lt_mul_of_pos_right (Nat.cast_lt.2 h) hα) (by simp) hnα φ
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  obtain ⟨i, hi, hd⟩ := w409602 (Nat.cast_pos.1 w143865) hk
  rw [← w232351] at hd
  have e : ∀ q, w295566 θ q = w295566 (θ - k • (2 * π)) q := fun q => by
    simp [w295566, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  refine ⟨i, hi, w275308 fun v => ?_⟩
  simp only [e]
  have h1 := w191981 (θ - k • (2 * π)) (i * α) (y v)
  have h2 := w191981 (i * α) (θ - k • (2 * π)) (P (i * α))
  rw [dist_comm] at h2
  have h3 := (hP (i * α)).2 v
  have w579870 := dist_nonneg (x := θ - k • (2 * π)) (y := (i : ℝ) * α)
  linarith [mul_le_mul (hy _ ⟨v, rfl⟩) hd w579870 hR.le, mul_le_mul (hy _ (hP (i * α)).1) hd w579870 hR.le]

end w357961.v816579.v601317
