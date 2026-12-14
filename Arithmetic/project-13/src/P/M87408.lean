module

public import P.M27731

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w372599

section
variable {V : Type} {X X' Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {S' : (∀ v, X' v) → ℚ} {T : (∀ v, Y v) → ℚ} {θ acc J H : ℝ}

theorem w471865 (h : w118812 θ acc J H S' T) (g : ∀ v, X v → X' v) (hg : ∀ x, S x = S' fun v => g v (x v)) :
    w118812 θ acc J H S T := by
  obtain ⟨ι, _, R, c, Z, w513829, hR, hx⟩ := h
  refine ⟨ι, inferInstance, fun i x => R i fun v => g v (x v), c, fun x => Z fun v => g v (x v), w513829,
    fun i => ⟨(w356815.sub' g fun _ => rfl).w214213 (hR i).1, fun x => (hR i).2 _⟩, fun x => ?_⟩
  rw [hg]
  exact hx _

def w195935 (J H : ℝ) (P : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ P = ∑ t, R t ∧
    ∀ t, w476846 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

omit [∀ v, Fintype (X v)] in
theorem w161689 {κ : Type} (s : Finset κ) (P : κ → (∀ v, X v) → ℚ) (hP : ∀ τ ∈ s, w195935 J H (P τ) T)
    (θ₁ : ℝ) (Z : (∀ v, X v) → ℤ) (h : ∀ x, |θ * S x - θ₁ * ∑ τ ∈ s, (P τ x : ℝ) - Z x| ≤ acc) :
    w118812 θ acc (#s * J) H S T := by
  choose n R hn hsum hR using fun τ : s => hP τ τ.2
  refine ⟨Σ τ : s, Fin (n τ), inferInstance, fun i => R i.1 i.2, fun _ => θ₁, Z, ?_, fun i => hR i.1 i.2,
    fun x => ?_⟩
  · have : ∑ τ : s, (n τ : ℝ) ≤ ∑ w354584 : s, J := sum_le_sum fun τ _ => hn τ
    simpa using this
  · have : ∑ i : Σ τ : s, Fin (n τ), θ₁ * (R i.1 i.2 x : ℝ) = θ₁ * ∑ τ ∈ s, (P τ x : ℝ) := by
      rw [← mul_sum, Fintype.sum_sigma, ← sum_coe_sort s]
      congr 1
      refine sum_congr rfl fun τ _ => ?_
      rw [hsum τ, Finset.sum_apply]
      push_cast
      rfl
    rw [this]
    exact h x

theorem w212066 [Nonempty V] (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∀ C : ℝ, 1 ≤ C → ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ,
      w118812 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n))) (w857491 n S) (w857491 n T)) :
    w451035 w724855.v233276 S T := by
  refine w451035.w425068 hT fun η hη => ?_
  choose n₀ hn₀ using fun (C : ℝ) (hC : 1 ≤ C) => eventually_atTop.1 (h η hη C hC)
  refine ⟨fun C => if hC : 1 ≤ C then n₀ C hC else 0, trivial, fun C hC n hn => hn₀ C hC n ?_⟩
  simpa [hC] using hn

end

theorem w312417 {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {ι : Type} [Fintype ι]
    {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ) (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0)
    (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i (F : v412880 Λ), F.val (w156992 (B i) id) ≤ a i * F.val (w156992 T₁ id) + c i * F.val (w156992 T₂ id)) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) + j ≤ α → ∑ i, c (ω i) + j ≤ β →
      w195935 (Real.exp j) (Real.exp (r * (j + α + β))) (w127807 (X := fun _ => W) fun i => B (ω i))
        (w595371 (w857491 α T₁) (w857491 β T₂)) := by
  have round : ∀ (e : ι → ℝ), (∀ i, 0 ≤ e i) → ∀ {j : ℕ} (ω : Fin j → ι) (γ : ℕ), ∑ i, e (ω i) + j ≤ γ →
      ∑ i, ⌈e (ω i)⌉₊ ≤ γ := by
    intro e he j ω γ hγ
    have : ∑ i, (⌈e (ω i)⌉₊ : ℝ) ≤ ∑ i, (e (ω i) + 1) :=
      sum_le_sum fun i _ => (Nat.ceil_lt_add_one (he _)).le
    rw [sum_add_distrib] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.trans hγ
  obtain ⟨r, hr⟩ := w159040 B T₁ T₂ h₁ h₂ (fun i => ⌈a i⌉₊) (fun i => ⌈c i⌉₊)
    (fun i F => (h i F).trans (add_le_add
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (F.v479103 _))
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (F.v479103 _)))) one_pos
  refine ⟨r, hr.mono fun j hj ω α β hα hβ => ?_⟩
  obtain ⟨J, R, w513829, hR⟩ := hj ω α β (round a ha ω α hα) (round c hc ω β hβ)
  exact ⟨J, R, by simpa using w513829, hR⟩

theorem w612778 {ι : Type} [Fintype ι] (τ : ι → ℕ) {M : ℕ} (h : M ≤ ∑ i, τ i) :
    ∃ μ : ι → ℕ, (∀ i, μ i ≤ τ i) ∧ ∑ i, μ i = M := by
  classical
  induction M with
  | zero => exact ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ M ih =>
    obtain ⟨μ, hμ, hM⟩ := ih (by omega)
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := μ) (g := τ) (by omega)
    refine ⟨μ + Pi.single i 1, fun i' => ?_, by simp [sum_add_distrib, hM]⟩
    by_cases hi' : i' = i
    · subst hi'
      simpa using hi
    · simpa [hi'] using hμ i'

theorem w333208 (c : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, c * n ≤ Real.exp (η * n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * c / η ^ 2)] with n hn
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 2 * c ≤ n * η ^ 2 := (div_le_iff₀ (by positivity)).1 hn
  have h2 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le h0)
  nlinarith [mul_le_mul_of_nonneg_right h1 h0, mul_nonneg hη.le h0]

theorem w198398 (G : ℝ) (ϱ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 2 ≤ k ∧ G * Real.log (k * ϱ + 1) + 1 ≤ η * k := by
  have hG : 0 < |G| + 1 := by positivity
  have hδ : 0 < η / (2 * (|G| + 1)) := by positivity
  obtain ⟨k, h2, w354342, w313712⟩ := ((eventually_ge_atTop 2).and ((w333208 (ϱ + 1) hδ).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / η)))).exists
  refine ⟨k, h2, ?_⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast one_le_two.trans h2
  have hpos : (0 : ℝ) ≤ k * ϱ := by positivity
  have w463900 : Real.log (k * ϱ + 1) ≤ η / (2 * (|G| + 1)) * k :=
    (Real.log_le_iff_le_exp (by positivity)).2 (le_trans (by nlinarith) w354342)
  have h0 : 0 ≤ Real.log (k * ϱ + 1) := Real.log_nonneg (by linarith)
  have h3 : (|G| + 1) * Real.log (k * ϱ + 1) ≤ η * k / 2 :=
    (mul_le_mul_of_nonneg_left w463900 hG.le).trans_eq (by field_simp)
  have h4 : 2 ≤ k * η := (div_le_iff₀ hη).1 w313712
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self G) h0]

end w372599

end w357961
