module

public import P.M44585
public import P.M71103
public import P.M65838
public import P.M47483

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701
open scoped NNReal

variable {𝔏 : Type*} [w694147 𝔏] {X : Type*} [MetricSpace X]

def w106374 (z : w560912 𝔏) : Prop := z.v463997 = 0

def w636320 (z : w560912 𝔏) : Prop := ∃ a, w032032 z a

structure w907395 (𝔏 : Type*) [w694147 𝔏] (X : Type*) [MetricSpace X] where
  Z : Set X
  w053045 : Set X
  R : X → w560912 𝔏 → X
  b : w560912 𝔏 → X → ℝ
  w270493 : w053045 ⊆ Z
  w107474 : ∀ n ∈ w053045, ∀ z, w106374 z → R n z ∈ Z
  w964012 : ∀ n ∈ w053045, ∀ z, w106374 z → ∀ a, w032032 z a → R n z ∈ w053045
  w779143 : ∀ n ∈ w053045, R n 0 = n
  w450948 : ∀ n ∈ w053045, ∀ z z', w106374 z → w106374 z' → dist (R n z) (R n z') ≤ dist z z'
  w786820 : ∀ n ∈ w053045, ∀ n' ∈ w053045, ∀ z, w106374 z → dist (R n z) (R n' z) ≤ dist n n'
  w399060 : ∀ n ∈ w053045, ∀ z, w106374 z → dist (R n z) n = w225675 z
  w263376 : ∀ n ∈ w053045, ∀ y z, w106374 y → w106374 z → b y n + w530770 y z ≤ b y (R n z)
  cmp : ∀ n ∈ w053045, ∀ m ∈ Z, ∀ y, w106374 y →
    dist m (R n y) ^ 2 ≤ dist m n ^ 2 + w225675 y ^ 2 - 2 * (b y m - b y n)
  w200129 : ∀ m ∈ Z, ∀ m' ∈ Z, ∀ y y', w106374 y → w106374 y' →
    |(b y m - b y' m) - (b y m' - b y' m')| ≤ dist y y' * dist m m'
  w384365 : ∀ m ∈ Z, b 0 m = 0
  w110835 : ∀ m ∈ Z, ∀ (ξ : ℝ≥0) y, w106374 y → b (ξ • y) m = ξ * b y m
  w034263 : ∀ n ∈ w053045, ∀ y z, w106374 y → w106374 z →
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => b y (R n (s.toNNReal • z))

namespace w907395

variable (S : w907395 𝔏 X)

def w464261 (n : X) (y : w560912 𝔏) (m : X) : ℝ := S.b y m - S.b y n

def w316019 (n : X) (y z : w560912 𝔏) : ℝ := S.w464261 n y (S.R n z) - w530770 y z

theorem w721383 {z : w560912 𝔏} (hz : w106374 z) (t : ℝ≥0) : w106374 (t • z) := by
  unfold w106374 at *
  rw [w560912.w064075, hz, mul_zero]

theorem w992500 {n : X} (hn : n ∈ S.w053045) {y z : w560912 𝔏} (hy : w106374 y) (hz : w106374 z) :
    0 ≤ S.w316019 n y z := by
  have := S.w263376 n hn y z hy hz
  unfold w316019 w464261
  linarith

theorem w055374 {n : X} (hn : n ∈ S.w053045) {y z : w560912 𝔏} (hy : w106374 y) (hz : w106374 z)
    {s t : ℝ≥0} (hst : s ≤ t) : S.w316019 n y (s • z) ≤ S.w316019 n y (t • z) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun u : ℝ => S.b y (S.R n (u.toNNReal • z)) := ⟨_, rfl⟩
  have w857340 : ConcaveOn ℝ (Set.Ici 0) f := hf ▸ S.w034263 n hn y z hy hz
  have hD : ∀ u : ℝ≥0, S.w316019 n y (u • z) = f u - S.b y n - u * w530770 y z := by
    intro u
    rw [hf]
    simp only [w316019, w464261, w659468, Real.toNNReal_coe]
  have hpos : ∀ u : ℝ≥0, 0 ≤ f u - S.b y n - u * w530770 y z := fun u =>
    hD u ▸ S.w992500 hn hy (w721383 hz u)
  rw [hD s, hD t]
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  have hst' : (s : ℝ) < t := h
  by_contra hlt
  push_neg at hlt
  have he0 : 0 < (f s - S.b y n - s * w530770 y z) - (f t - S.b y n - t * w530770 y z) := by linarith
  have hDs := hpos s
  obtain ⟨T, w404670, w421401, w706548⟩ : ∃ T : ℝ, 0 ≤ T ∧ (t : ℝ) < T ∧
      ((t : ℝ) - s) * (f s - S.b y n - s * w530770 y z) <
        (T - s) * ((f s - S.b y n - s * w530770 y z) - (f t - S.b y n - t * w530770 y z)) := by
    set w878712 := f s - S.b y n - s * w530770 y z
    set e := (f s - S.b y n - s * w530770 y z) - (f t - S.b y n - t * w530770 y z)
    have hX : 0 ≤ ((t : ℝ) - s) * w878712 / e := div_nonneg (mul_nonneg (by linarith) hDs) he0.le
    have hXe : ((t : ℝ) - s) * w878712 / e * e = ((t : ℝ) - s) * w878712 := div_mul_cancel₀ _ he0.ne'
    have hpe : 0 < ((t : ℝ) - s) * e := mul_pos (by linarith) he0
    refine ⟨t + ((t : ℝ) - s) * w878712 / e + 1, by positivity, by linarith, ?_⟩
    nlinarith
  have hTs : 0 < T - s := by linarith
  have w713276 : T - s ≠ 0 := hTs.ne'
  have key := w857340.2 (Set.mem_Ici.mpr (NNReal.coe_nonneg s)) (Set.mem_Ici.mpr w404670)
    (div_nonneg (by linarith : (0 : ℝ) ≤ T - t) hTs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ t - s) hTs.le)
    (by rw [← add_div, div_eq_one_iff_eq w713276]; ring :
      (T - t) / (T - s) + (t - s) / (T - s) = 1)
  have hmid : (T - t) / (T - s) * (s : ℝ) + (t - s) / (T - s) * T = t := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff w713276]
    ring
  simp only [smul_eq_mul] at key
  replace key := key.trans_eq (congrArg f hmid)
  have w362322 : (T - t) * f s + (t - s) * f T ≤ (T - s) * f t := by
    have h1 := mul_le_mul_of_nonneg_left key hTs.le
    have h2 : (T - s) * ((T - t) / (T - s) * f s + (t - s) / (T - s) * f T) =
        (T - t) * f s + (t - s) * f T := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_div_assoc']
      rw [mul_div_cancel_left₀ _ w713276]
    linarith
  have w860469 : S.b y n + T * w530770 y z ≤ f T := by
    have := hpos T.toNNReal
    rw [Real.coe_toNNReal _ w404670] at this
    linarith
  have w286934 := mul_le_mul_of_nonneg_left w860469 (by linarith : (0 : ℝ) ≤ t - s)
  nlinarith

def w003193 (w668408 : Set (w560912 𝔏)) (n : X) : ℕ → Set X
  | 0 => {n}
  | k + 1 => w003193 w668408 n k ∪ {m | ∃ n' ∈ w003193 w668408 n k, ∃ z ∈ w668408, m = S.R n' z}

theorem w131108 {w668408 : Set (w560912 𝔏)} (w223311 : ∀ z ∈ w668408, w106374 z ∧ w636320 z)
    {n : X} (hn : n ∈ S.w053045) (k : ℕ) : S.w003193 w668408 n k ⊆ S.w053045 := by
  induction k with
  | zero => simpa [w003193] using hn
  | succ k ih =>
    rintro m (hm | ⟨n', hn', z, hz, rfl⟩)
    · exact ih hm
    · obtain ⟨hc, a, ha⟩ := w223311 z hz
      exact S.w964012 n' (ih hn') z hc a ha

end w907395

end w920300.w196431
