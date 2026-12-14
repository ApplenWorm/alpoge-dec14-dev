module

public import P.M21364

@[expose] public section

open Finset Filter Topology

namespace w357961

open w080086

namespace w372599

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ} {L : Fin 3 → (w651222 → Q) → ℚ}
  {Y₁ Y₂ : w566519 m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def w919816 (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem w889903 (hε : 0 ≤ ε) (w041845 : 1 ≤ ϱ) : 0 ≤ w919816 ε m q ϱ := by
  have : (0 : ℝ) ≤ ϱ - 1 := sub_nonneg.2 (by exact_mod_cast w041845)
  unfold w919816
  positivity

def w098372 (ε : ℝ) (q : ℕ) (L : Fin 3 → (w651222 → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ) (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : w494574 (2 * m * h) k) (F : v412880 (w566519 m)),
    F.val (w156992 (w188396 q (v108763 L p.1.1)) id) ≤
      v638967 p / (2 * m * h : ℕ) * F.val (w156992 T₁ id) + w423026 ε q p * F.val (w156992 T₂ id)

theorem w045482 (hm : 0 < m) (hh : 0 < h) {ω : Fin j → w494574 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, v638967 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (v638967 (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← sum_div, ← Nat.cast_sum, hω]
  push_cast
  field_simp

theorem w418067 (hh : 0 < h) {ω : Fin j → w494574 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, v638967 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, w423026 ε q (ω i) = w919816 ε m q ϱ * (h * k * j : ℕ) := by
  simp only [w423026, w919816, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hω, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem w266498 (hL : v265048 L e b) (w032394 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ} (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  have he : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have h2 : N - ρ * M = 2 * M := by rw [hN, add_mul, Nat.add_sub_cancel_left]
  rw [h2, hN, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  have := pow_le_pow_left₀ (by positivity) w032394 M
  rw [div_pow, one_pow] at this
  have h3 : (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M := by ring
  linarith

theorem w116552 (hL : v265048 L e b) (w032394 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hB : w098372 ε q L T₁ T₂)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      w919816 ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        w118812 θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (w857491 j (w188396 q (v094498 (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (w595371 (w857491 α T₁) (w857491 β T₂)) := by
  obtain ⟨r, hr⟩ := w312417 (fun p : w494574 (2 * m * h) (k * (ρ + 2)) => w188396 q (v108763 L p.1.1)) T₁ T₂ h₁ h₂
    (fun p => v638967 p / (2 * m * h : ℕ)) (w423026 ε q) (fun _ => by positivity) (w330829 hε) (hB h _ hh)
  refine ⟨r, hr.mono fun j hj α β hα hβ θ => ?_⟩
  set M := j * k * (2 * m * h) ^ 2 with hM
  obtain ⟨θ₁, Z, w512847⟩ := w097213 (m := m) (h := h) (k := k * (ρ + 2)) (q := q) (j := j) hL M (ρ * M) θ
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by rw [hM]; ring
  refine (w161689 (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z w512847).mono (w266498 hL w032394 hN) ?_ le_rfl
  · obtain ⟨ω, w943983, hω⟩ := w099943 (M := M) hτ (by rw [hN]; exact le_of_eq (by ring))
    simpa only [w943983] using hj ω α β (by rwa [w045482 hm hh hω]) (by rwa [w418067 hh hω])
  · rw [add_mul, one_mul, Real.exp_add, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (w365618 ..) (Real.exp_pos _).le

theorem w967554 {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) : (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow]
  nlinarith [Real.log_two_gt_d9]

theorem w914725 {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : 0 < w)
  have h3 := Nat.mul_le_mul_right (n / w) hw
  rw [mul_add, mul_add]
  omega

theorem w002938 [Nonempty Q] (hL : v265048 L e b) (w032394 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : w098372 ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m)
    {β : ℕ} (hβ : w919816 ε m q (ρ + 2) + 1 ≤ β) :
    w451035 w724855.v233276 (v466245 m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q)) (w595371 (w857491 (2 * m + 1) T₁) (w857491 β T₂)) := by
  refine w212066 ((h₁.1.w857491 _).w595371 (h₂.1.w857491 _)) fun η hη C hC => ?_
  obtain ⟨h, hh, w436837⟩ : ∃ h : ℕ, 0 < h ∧ 2 * C ≤ h := ⟨⌈2 * C⌉₊, Nat.ceil_pos.2 (by linarith), Nat.le_ceil _⟩
  obtain ⟨k, hk, hΛ⟩ := w198398 (3 * (2 * m * h : ℕ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := w116552 hL w032394 hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := hk.trans (Nat.le_mul_of_pos_left k hh)
  have hR : 0 ≤ w919816 ε m q (ρ + 2) := w889903 hε (by omega)
  have hj : Tendsto (fun n : ℕ => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, w333208 (|r| * (1 + (2 * m + 1) + β)) hη,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ((2 * m + w919816 ε m q (ρ + 2)) * (h * k : ℕ) + 1)),
    eventually_ge_atTop (h * k)] with n hn w244452 w657095 w999132 θ
  obtain ⟨hn₁, hn₂, hn₃⟩ := w914725 hw n
  generalize n / (h * k) + 1 = j at hn hn₁ hn₂ hn₃
  have hn₂' : ((h * k * j : ℕ) : ℝ) ≤ n + (h * k : ℕ) := by exact_mod_cast hn₂
  have w270445 : (2 * j : ℝ) ≤ n + 2 := by exact_mod_cast hn₃
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hw0 : (0 : ℝ) ≤ (h * k : ℕ) := Nat.cast_nonneg _
  have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨s, hs⟩ := w589171 (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) hn₁
  have happ := hn (n * (2 * m + 1)) (n * β)
    (by rw [Nat.cast_mul n]; push_cast at *; nlinarith [mul_nonneg hR hw0])
    (by rw [Nat.cast_mul n]; nlinarith [mul_nonneg hm0 hw0, mul_le_mul_of_nonneg_left hn₂' hR]) θ
  have hres : w356815 (w595371 (w857491 (n * (2 * m + 1)) T₁) (w857491 (n * β) T₂)) (w857491 n (w595371 (w857491 (2 * m + 1) T₁) (w857491 β T₂))) :=
    ((w019502 T₁ n _).1.w595371 (w019502 T₂ n β).1).trans (w186045 _ _ n).2
  refine ((w471865 happ (fun _ => s) hs).right (hres.w273642 le_rfl)).mono ?_ ?_ ?_
  ·
    have hM : 4 * h * n ≤ j * k * (2 * m * h) ^ 2 :=
      calc 4 * h * n ≤ 4 * h * (h * k * j) * m ^ 2 :=
            (Nat.mul_le_mul_left _ hn₁).trans (Nat.le_mul_of_pos_right _ (by positivity))
        _ = _ := by ring
    have hM' : (4 * h * n : ℝ) ≤ (j * k * (2 * m * h) ^ 2 : ℕ) := by exact_mod_cast hM
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    rw [neg_mul]
    exact w967554 (one_le_mul_of_one_le_of_one_le hC hn1)
      (by linarith [mul_le_mul_of_nonneg_right w436837 w143865])
  ·
    have hkj : k * j ≤ 2 * n := by
      have := Nat.mul_le_mul_right j (Nat.le_mul_of_pos_left k hh)
      omega
    have hkj' : (k * j : ℝ) ≤ 2 * n := by exact_mod_cast hkj
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hΛ j.cast_nonneg).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hkj' hη.le]
  ·
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
    rw [mul_one]
    refine Real.exp_le_exp.2 (((mul_le_mul_of_nonneg_right (le_abs_self r) (by positivity)).trans ?_).trans w244452)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    push_cast
    linarith

end w372599

end w357961
