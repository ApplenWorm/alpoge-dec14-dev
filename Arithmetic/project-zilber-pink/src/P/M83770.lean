module

public import P.M21364

@[expose] public section

open Finset Filter Topology

namespace w357961

open w080086

namespace w372599

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ}
  {L : Fin 3 → (w651222 → Q) → ℚ} {Y₁ Y₂ : w566519 m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
  {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def w919816 (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem w889903 (hε : 0 ≤ ε) (w041845 : 1 ≤ ϱ) : 0 ≤ w919816 ε m q ϱ := by
  have h1 : (0 : ℝ) ≤ ϱ - 1 := by rw [sub_nonneg]; exact_mod_cast w041845
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) h1) (by positivity)) (by positivity)

def w098372 (ε : ℝ) (q : ℕ) (L : Fin 3 → (w651222 → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : w494574 (2 * m * h) k) (F : v412880 (w566519 m)),
    F.val (w156992 (w188396 q (v108763 L p.1.1)) id) ≤
      v638967 p / (2 * m * h : ℕ) * F.val (w156992 T₁ id) + w423026 ε q p * F.val (w156992 T₂ id)

theorem w045482 (hm : 0 < m) (hh : 0 < h) {ω : Fin j → w494574 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, v638967 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (v638967 (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← Finset.sum_div, ← Nat.cast_sum, hω]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem w418067 (hh : 0 < h) {ω : Fin j → w494574 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, v638967 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, w423026 ε q (ω i) = w919816 ε m q ϱ * (h * k * j : ℕ) := by
  simp only [w423026, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum, hω, w919816]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
    ring
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem w266498 (hL : v265048 L e b) (w032394 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ}
    (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  subst hN
  have h2 : (ρ + 2) * M - ρ * M = 2 * M := by rw [add_mul, Nat.add_sub_cancel_left]
  have he : 0 ≤ e := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have hp : (3 ^ (ρ + 2) * e ^ ρ * b ^ 2) ^ M ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_left₀ (by positivity) w032394 M
  rw [h2, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  rw [one_div_pow] at hp
  linarith [show (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M by ring]

theorem w116552 (hL : v265048 L e b) (w032394 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : w098372 ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      w919816 ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        w118812 θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (w857491 j (w188396 q (v094498 (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (w595371 (w857491 α T₁) (w857491 β T₂)) := by
  obtain ⟨r, hr⟩ := w312417
    (fun p : w494574 (2 * m * h) (k * (ρ + 2)) => w188396 q (v108763 L p.1.1)) T₁ T₂ h₁ h₂ _ _
    (fun _ => by positivity) (w330829 hε) (hB h _ hh)
  refine ⟨r, ?_⟩
  filter_upwards [hr] with j hj α β hα hβ θ
  set M := j * k * (2 * m * h) ^ 2
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by ring
  obtain ⟨θ₁, Z, w512847⟩ :=
    w097213 (m := m) (h := h) (k := k * (ρ + 2)) (j := j) (q := q) hL M (ρ * M) θ
  refine (w161689 (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z
    fun z => (w512847 z).trans (w266498 hL w032394 hN)).mono le_rfl
    ((mul_le_mul_of_nonneg_right (w365618 ..) (Real.exp_pos _).le).trans_eq ?_) le_rfl
  · obtain ⟨ω, w700684, w310437⟩ := w099943 hτ (by linarith)
    simpa only [w700684] using hj ω α β (by simpa only [w045482 hm hh w310437])
      (by simpa only [w418067 hh w310437])
  · rw [← Real.exp_add]
    congr 1
    push_cast
    ring

theorem w967554 {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) :
    (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [div_le_iff₀ (by positivity), ← Real.exp_log (two_pos (α := ℝ)), ← Real.exp_nat_mul,
    ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_gt_d9])

theorem w914725 {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : w > 0)
  have h3 : 2 * (n / w) ≤ w * (n / w) := Nat.mul_le_mul_right _ hw
  rw [Nat.mul_add, mul_one]
  generalize n / w = d at *
  generalize n % w = r at *
  generalize w * d = p at *
  omega

theorem w002938 [Nonempty Q] (hL : v265048 L e b) (w032394 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : w098372 ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m)    {β : ℕ} (hβ : w919816 ε m q (ρ + 2) + 1 ≤ β) :
    w451035 w724855.v233276 (v466245 m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q))
      (w595371 (w857491 (2 * m + 1) T₁) (w857491 β T₂)) := by
  refine w212066 (V := w566519 m) ((h₁.1.w857491 _).w595371 (h₂.1.w857491 _)) fun η hη C hC => ?_
  set h := ⌈2 * C⌉₊
  have w436837 : 2 * C ≤ h := Nat.le_ceil _
  have hh : 0 < h := Nat.ceil_pos.2 (by linarith)
  obtain ⟨k, w053627, hk⟩ := w198398 (3 * ((2 * m * h : ℕ) : ℝ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := w116552 hL w032394 hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := le_mul_of_one_le_of_le hh w053627
  have hR := w889903 (m := m) (q := q) hε (by omega : 1 ≤ ρ + 2)
  have hj : Tendsto (fun n => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_ge_atTop (h * k + 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * ((2 * m + w919816 ε m q (ρ + 2)) * (h * k) + 1)),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos (pow_pos hη 2))).eventually_ge_atTop
      (|r| * (2 * m + 2 + β))] with n hn1 hn2 hn3 w520164 θ
  obtain ⟨w747348, w583709, w462446⟩ := w914725 hw n
  set j := n / (h * k) + 1
  obtain ⟨s, hs⟩ := w589171 (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) w747348
  have w143865 := le_of_add_le_right hn2
  have w999132 := le_of_add_le_left hn2
  have hm1 : 1 ≤ m := hm
  have w383179 : 1 ≤ h := hh
  rify at w747348 w583709 w462446 w143865 w999132 hm1 w383179
  have hhk : (0 : ℝ) ≤ h * k := by positivity
  have hkj : (k * j : ℝ) ≤ 2 * n := by
    linarith [mul_le_mul_of_nonneg_right w383179 (mul_nonneg k.cast_nonneg j.cast_nonneg)]
  refine ((w471865 (hn1 (n * (2 * m + 1)) (n * β) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left w583709 m.cast_nonneg, mul_nonneg hR hhk]) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left w583709 hR, mul_le_mul_of_nonneg_left hβ n.cast_nonneg,
        mul_nonneg m.cast_nonneg hhk]) θ) (fun _ => s) hs).right
    ((((w019502 T₁ n _).1.w595371 (w019502 T₂ n β).1).trans (w186045 _ _ n).2).w273642 le_rfl)).mono ?_
    (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk j.cast_nonneg,
      mul_le_mul_of_nonneg_left hkj hη.le])) ?_
  · rw [neg_mul]
    refine w967554 (by nlinarith) ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left w747348 h.cast_nonneg,
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ h * (h * k * j))
        (one_le_pow₀ hm1 : (1 : ℝ) ≤ m ^ 2),
      mul_le_mul_of_nonneg_right w436837 n.cast_nonneg]
  · rw [mul_one, Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (le_abs_self r)
        (by positivity : (0 : ℝ) ≤ j + n * (2 * m + 1) + n * β),
      mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) ≤ n) (abs_nonneg r),
      mul_le_mul_of_nonneg_right w520164 n.cast_nonneg, mul_nonneg hη.le n.cast_nonneg,
      Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le n.cast_nonneg)]

end w372599

end w357961
