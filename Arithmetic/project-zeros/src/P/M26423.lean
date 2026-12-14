module

public import P.M08949

@[expose] public section

namespace w920300.v850939.w750866

open w883580 w883580.Field.v690086 Real

section w597018

variable {G : Type*} [Group G] [Fintype G]

open Classical in
noncomputable def w529722 (f : G → ℝ → ℝ) (w416359 : G) : G → ℝ → ℝ :=
  fun τ u => if τ = w416359 then f w416359 u else 0

theorem w672305 {f : G → ℝ → ℝ} (hf : w733139 f) (w416359 : G) : w733139 (w529722 f w416359) := by
  intro τ
  by_cases h : τ = w416359
  · have e : w529722 f w416359 τ = f w416359 := by funext u; simp [w529722, h]
    rw [e]; exact hf w416359
  · have e : w529722 f w416359 τ = fun _ => 0 := by funext u; simp [w529722, h]
    rw [e]; exact ⟨measurable_const, 0, fun _ =>     by simp⟩

theorem w575087 {f : G → ℝ → ℝ} (hf : w733139 f) {n A w T : ℝ} (hw : 0 ≤ w)
    (hn : ∀ τ u, |f τ u| ≤ n) (hs : ∀ τ u, f τ u ≠ 0 → A ≤ u ∧ u < A + w) :
    |w917169 T f| ≤ Fintype.card G * (n * w * rexp (-A)) ∧
      |v296260 T f| ≤ Fintype.card G * (n * w) := by
  have w143865 : 0 ≤ n := (abs_nonneg _).trans (hn 1 0)
  have key : ∀ w416359 : G, |∫ u in (0 : ℝ)..T, f w416359 u * rexp (-u)| ≤ n * w * rexp (-A) ∧
      |∫ u in (0 : ℝ)..T, f w416359 u| ≤ n * w := by
    intro w416359
    obtain ⟨h1, h2⟩ := w644493 (T := T) (w672305 hf w416359) hw
      (fun τ u => by
        by_cases h : τ = w416359
        · rw [show w529722 f w416359 τ u = f w416359 u by simp [w529722, h]]; exact hn w416359 u
        · rw [show w529722 f w416359 τ u = 0 by simp [w529722, h], abs_zero]; exact w143865)
      w416359 (fun τ h u => by simp [w529722, h])
      (fun u hu => hs w416359 u (by simpa [w529722] using hu))
    have e1 : w917169 T (w529722 f w416359) = ∫ u in (0 : ℝ)..T, f w416359 u * rexp (-u) := by
      rw [w917169, Finset.sum_eq_single w416359 (fun τ _ h => by simp [w529722, h]) (by simp)]
      simp [w529722]
    have e2 : v296260 T (w529722 f w416359) = ∫ u in (0 : ℝ)..T, f w416359 u := by
      rw [v296260, Finset.sum_eq_single w416359 (fun τ _ h => by simp [w529722, h]) (by simp)]
      simp [w529722]
    rw [← e1, ← e2]
    exact ⟨h1, h2⟩
  constructor
  · calc |w917169 T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u * rexp (-u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w354584 : G, n * w * rexp (-A) := Finset.sum_le_sum fun τ _ => (key τ).1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · calc |v296260 T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w354584 : G, n * w := Finset.sum_le_sum fun τ _ => (key τ).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w504958 (T : ℝ) (e : ι → F) (X : ι → F → G → ℝ → ℝ)
    (hX : ∀ i u, w733139 (X i u)) :
    ∑ w085426 : F × F, w917169 T (w399389 e X w085426) =
      (Fintype.card F : ℝ) ^ 2 * w917169 T (∑ i, w129332 (X i)) := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have inner : ∀ i, ∑ w085426 : F × F, w917169 T (X i (w085426.1 * e i + w085426.2)) =
      Fintype.card F * ∑ u, w917169 T (X i u) := by
    intro i
    have h1 : ∀ a : F, ∑ b : F, w917169 T (X i (a * e i + b)) = ∑ u, w917169 T (X i u) :=
      fun a => Fintype.sum_equiv (Equiv.addLeft (a * e i)) _ _ fun b => rfl
    rw [Fintype.sum_prod_type' (fun a b => w917169 T (X i (a * e i + b)))]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : ∀ i, w733139 (w129332 (X i)) := fun i =>
    w733139.smul _ (w504507 _ _ fun u _ => hX i u)
  have rhs : w917169 T (∑ i, w129332 (X i)) =
      ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, w917169 T (X i u) := by
    rw [w737217 T _ _ fun i _ => hm i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w129332, w429581, w737217 T _ _ fun u _ => hX i u]
  calc ∑ w085426 : F × F, w917169 T (w399389 e X w085426)
      = ∑ w085426 : F × F, ∑ i, w917169 T (X i (w085426.1 * e i + w085426.2)) :=
        Finset.sum_congr rfl fun w085426 _ => w737217 T _ _ fun i _ => hX i _
    _ = ∑ i, ∑ w085426 : F × F, w917169 T (X i (w085426.1 * e i + w085426.2)) := Finset.sum_comm
    _ = ∑ i, (Fintype.card F : ℝ) * ∑ u, w917169 T (X i u) :=
        Finset.sum_congr rfl fun i _ => inner i
    _ = _ := by
        rw [rhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]

theorem w170099 (Φ : F × F → ℝ) :
    ∑ w085426, Φ w085426 = (Fintype.card F : ℝ) ^ 2 * w701366 Φ := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [w701366, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

end w597018

section w075803

theorem w945869 {w162143 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (w162143 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < w162143) (j : ℕ) (hj : β₀ < ((j : ℝ) + 1) * η) :
    (v952861 w162143 f j : ℝ) = 0 := by
  by_contra h
  have h' : f ((w162143 : ℤ) - 1 - j) ≠ 0 := fun h0 => h (by simp [v952861, h0])
  obtain ⟨h1, -⟩ := hf _ h'
  have h2 : ((j : ℝ) + 1) ≤ w162143 := by exact_mod_cast (by omega : j + 1 ≤ w162143)
  have := mul_le_mul_of_nonneg_right h2 hη.le
  linarith

theorem w058073 {w162143 m : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (w162143 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < w162143) (hm : ∀ k, f k ≤ m) (s : ℕ) :
    Measurable (w697876 η (fun j => (v952861 w162143 f j : ℝ)) s) ∧
      (∀ u, |w697876 η (fun j => (v952861 w162143 f j : ℝ)) s u| ≤ m) ∧
      (∀ u, 0 ≤ w697876 η (fun j => (v952861 w162143 f j : ℝ)) s u) ∧
      ∀ u, w697876 η (fun j => (v952861 w162143 f j : ℝ)) s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < s * η + β₀ := by
  refine ⟨w052783 _ _ _, fun u => w510285 (Nat.cast_nonneg _) (fun j => ?_) _ _,
    fun u => ?_, fun u hu => w813335 hη (fun j hj => w945869 hη hβ hf j hj) hu⟩
  · show |(v952861 w162143 f j : ℝ)| ≤ m
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hm ((w162143 : ℤ) - 1 - j)
  · unfold w697876
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

theorem w247149 {x η : ℝ} (hx : 0 < x) (hη : 0 < η) {K s w162143 m : ℕ}
    (hK : (K : ℝ) * η = Real.log x) (hs : s + w162143 ≤ K) (d : ℤ → ℕ)
    (hd : ∀ i, d i ≠ 0 → 0 ≤ i ∧ i < w162143) (hdm : ∀ i, d i ≤ m) :
    Real.exp ((((K : ℤ) - s - w162143 : ℤ) : ℝ) * η) * w189047.wt (w189047.w225257 d) η m 0 w162143 =
      x * ∫ u in (0 : ℝ)..Real.log x, w697876 η (fun j => (v952861 w162143 d j : ℝ)) s u * Real.exp (-u) := by
  have h1 := w685391 hx hη hK (s := s) (m := m) (ψ := v952861 w162143 d) (fun j => hdm _)
    (fun j hj => by
      have hj' : d ((w162143 : ℤ) - 1 - j) ≠ 0 := hj
      obtain ⟨h1, -⟩ := hd _ hj'
      omega)
  rw [← h1]
  have h2 : w556788 K s (v952861 w162143 d) = fun i => d (i - ((K : ℤ) - s - w162143)) :=
    w370397 K s w162143 d hd hs
  rw [h2]
  show _ = w189047.wt (fun j k => w189047.w225257 d j (k - ((K : ℤ) - s - w162143))) η m 0 K
  rw [w023050 (fun j k => w189047.w225257 d j (k - ((K : ℤ) - s - w162143))) η m
    (k₀' := 0 + ((K : ℤ) - s - w162143)) (k₁' := (w162143 : ℤ) + ((K : ℤ) - s - w162143)) (fun j k hjk => ?_),
    w513242]
  have w579870 : d (k - ((K : ℤ) - s - w162143)) ≠ 0 := by
    intro h0
    apply hjk
    simp [w189047.w225257, h0]
  obtain ⟨h3, h4⟩ := hd _ w579870
  constructor <;> constructor <;> omega

end w075803

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
theorem w029223 (D : w939313 F) {w162143 : ℕ}
    (w017678 : ∀ n t k, D.g n t k ≤ n) (w003266 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < w162143)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < w162143) (n : ℕ) (τ : L ≃ₐ[ℚ] L)
    (ν : Fin (D.w176945 n) ⊕ Fin (D.w708367 n)) (τ' : L ≃ₐ[ℚ] L) :
    (∀ k, w154273 L (D.g n) (D.g' n) τ ν τ' k ≤ n) ∧
      ∀ k, w154273 L (D.g n) (D.g' n) τ ν τ' k ≠ 0 → 0 ≤ k ∧ k < w162143 := by
  rcases ν with t | t
  · by_cases h : τ' = τ
    · have e : w154273 L (D.g n) (D.g' n) τ (.inl t) τ' = D.g n t := by simp [w154273, h]
      rw [e]; exact ⟨w017678 n t, hg n t⟩
    · have e : w154273 L (D.g n) (D.g' n) τ (.inl t) τ' = fun _ => 0 := by simp [w154273, h]
      rw [e]; exact ⟨fun _ => Nat.zero_le _, fun _ hk => absurd rfl hk⟩
  · exact ⟨w003266 n t _, hg' n t _⟩

open Classical in
theorem w114092 (D : w939313 F) (num : ι → ℕ) (w501155 : ι → (L ≃ₐ[ℚ] L)) (w162143 : ℕ) (k : ι) (a : F)
    (r : Fin (D.Q (num k))) (ν : Fin (D.w176945 (num k)) ⊕ Fin (D.w708367 (num k))) (τ' : L ≃ₐ[ℚ] L) :
    w464526 L D num w501155 w162143 ⟨k, a, r, ν⟩ τ' =
      v952861 w162143 (w154273 L (D.g (num k)) (D.g' (num k)) (w501155 k) ν τ') := by
  rcases ν with t | t
  · funext j
    by_cases h : τ' = w501155 k
    · simp [w464526, w154273, v952861, h]
    · simp [w464526, w154273, v952861, h]
  · rfl

theorem w852986 (D : w939313 F) (num : ι → ℕ) (w501155 : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {w162143 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (w162143 : ℝ) * η ≤ β₀)
    (w017678 : ∀ n t k, D.g n t k ≤ n) (w003266 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < w162143)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < w162143) (n : w351597 D num) (τ : L ≃ₐ[ℚ] L) :
    Measurable (w697876 η (fun j => (w464526 L D num w501155 w162143 n τ j : ℝ)) (start n.1)) ∧
      (∀ u, |w697876 η (fun j => (w464526 L D num w501155 w162143 n τ j : ℝ)) (start n.1) u| ≤ num n.1) ∧
      (∀ u, 0 ≤ w697876 η (fun j => (w464526 L D num w501155 w162143 n τ j : ℝ)) (start n.1) u) ∧
      ∀ u, w697876 η (fun j => (w464526 L D num w501155 w162143 n τ j : ℝ)) (start n.1) u ≠ 0 →
        (start n.1 : ℝ) * η ≤ u ∧ u < start n.1 * η + β₀ := by
  obtain ⟨k, a, r, ν⟩ := n
  obtain ⟨hle, hsupp⟩ := w029223 L D w017678 w003266 hg hg' (num k) (w501155 k) ν τ
  rw [w114092]
  exact w058073 hη hβ hsupp hle (start k)

theorem w402720 (D : w939313 F) (num : ι → ℕ) (w501155 : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {w162143 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (w162143 : ℝ) * η ≤ β₀)
    (w017678 : ∀ n t k, D.g n t k ≤ n) (w003266 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < w162143)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < w162143) (n : w351597 D num) :
    w733139 (fun τ u => w697876 η (fun j => (w464526 L D num w501155 w162143 n τ j : ℝ)) (start n.1) u) := fun τ =>
  let h := w852986 L D num w501155 start hη hβ w017678 w003266 hg hg' n τ
  ⟨h.1, num n.1, h.2.1⟩

open Classical in
theorem w709112 {ν β : Type} [Fintype ν] [Fintype β] (T η : ℝ) (w683382 : ν → β)
    (start : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ)
    (hψ : ∀ n, w733139 (fun τ u => w697876 η (fun j => (ψ n τ j : ℝ)) (start n) u)) :
    ∑ b, w917169 T (w986280 L η w683382 start ψ b) =
      ∑ n, w917169 T (fun τ u => w697876 η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
  calc ∑ b, w917169 T (w986280 L η w683382 start ψ b)
      = ∑ b, ∑ n ∈ Finset.univ.filter (fun n => w683382 n = b),
          w917169 T (fun τ u => w697876 η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← w737217 T _ _ fun n _ => hψ n]
        congr 1
        funext τ u
        simp only [w986280, Finset.sum_apply]
    _ = _ := Finset.sum_fiberwise _ _ _

open Classical in
theorem w064946 (D : w939313 F) (e : ι → F) (w501155 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    {w162143 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (w162143 : ℝ) * η ≤ β₀)
    (w003266 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < w162143) (T : ℝ)
    (x : Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.w708367 (num k))) :
    (0 ≤ T → 0 ≤ w917169 T
        (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inr x))) ∧
      |w917169 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀ * rexp (-((start x.1 : ℝ) * η))) ∧
      |v296260 T (w986280 L η (w275428 D e num) (fun n => start n.1) (w464526 L D num w501155 w162143) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀) := by
  obtain ⟨k, a, r, t⟩ := x
  rw [w222096]
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have fa := fun τ : L ≃ₐ[ℚ] L => w058073 hη hβ (hg' (num k) t (decide (τ = w501155 k)))
    (w003266 (num k) t (decide (τ = w501155 k))) (start k)
  have hf : w733139 (fun τ u => w697876 η
      (fun j => (v952861 w162143 (D.g' (num k) t (decide (τ = w501155 k))) j : ℝ)) (start k) u) :=
    fun τ => ⟨(fa τ).1, num k, (fa τ).2.1⟩
  obtain ⟨h1, h2⟩ := w575087 (T := T) hf hw (fun τ u => (fa τ).2.1 u)
    (fun τ u hu => (fa τ).2.2.2 u hu)
  refine ⟨fun hT => ?_, h1, h2⟩
  exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
    mul_nonneg ((fa τ).2.2.1 u) (Real.exp_pos _).le

open Classical in
theorem w798709 (D : w939313 F) {w162143 : ℕ} {η β₀ : ℝ} (hη : 0 < η)
    (hβ : (w162143 : ℝ) * η ≤ β₀) (w017678 : ∀ n t k, D.g n t k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < w162143) (w501155 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (T : ℝ) (i : ι) :
    (∀ u, w733139 (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start i u)) ∧
      (∀ u τ v, 0 ≤ w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start i u τ v) ∧
      ∑ u, w917169 T (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start i u) *
          v296260 T (w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start i u) ≤
        (D.w176945 (num i) * D.Q (num i) : ℕ) *
          ((num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η))) := by
  set X := w359749 η (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ w501155 num start i with w836095
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have w808703 : ∀ o : Option (Fin (D.w176945 (num i))), (∀ j, |w676364 (w067000 D w162143 (num i)) o j| ≤ num i) ∧
      (∀ j, 0 ≤ w676364 (w067000 D w162143 (num i)) o j) ∧
      ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → w676364 (w067000 D w162143 (num i)) o j = 0 := by
    intro o
    cases o with
    | none => exact ⟨fun _ => by simp [w676364], fun _ => le_rfl, fun _ _ => rfl⟩
    | some t =>
      refine ⟨fun j => ?_, fun j => Nat.cast_nonneg _, fun j hj => w945869 hη hβ (hg _ t) j hj⟩
      show |(v952861 w162143 (D.g (num i) t) j : ℝ)| ≤ num i
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast w017678 (num i) t ((w162143 : ℤ) - 1 - j)
  have hX : ∀ u, w733139 (X u) := by
    intro u τ
    refine ⟨?_, num i, fun v => ?_⟩
    · rw [w836095]; unfold w359749
      split_ifs
      · exact w052783 _ _ _
      · exact measurable_const
    · rw [w836095]; unfold w359749
      split_ifs
      · exact w510285 (Nat.cast_nonneg _) (w808703 _).1 _ _
      · simp
  have hpos : ∀ u τ v, 0 ≤ X u τ v := by
    intro u τ v
    rw [w836095]; unfold w359749
    split_ifs
    · unfold w697876
      split_ifs
      · exact (w808703 _).2.1 _
      · exact le_rfl
    · exact le_rfl
  refine ⟨hX, hpos, ?_⟩
  set b := (num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η)) with hb
  have w055743 : 0 ≤ b := by positivity
  have hP : ∀ u, w917169 T (X u) * v296260 T (X u) ≤ if (∃ p, D.y (num i) p = u) then b else 0 := by
    intro u
    split_ifs with hu
    · obtain ⟨h1, h2⟩ := w644493 (T := T) (hX u) hw (n := num i) (A := (start i : ℝ) * η)
        (fun τ v => by
          rw [w836095]; unfold w359749
          split_ifs
          · exact w510285 (Nat.cast_nonneg _) (w808703 _).1 _ _
          · simp)
        (w501155 i) (fun τ hτ v => by rw [w836095]; simp [w359749, Ne.symm hτ])
        (fun v w573381 => by
          rw [w836095] at w573381; unfold w359749 at w573381
          split_ifs at w573381
          · exact w813335 hη (w808703 _).2.2 w573381
          · exact absurd rfl w573381)
      calc w917169 T (X u) * v296260 T (X u) ≤ |w917169 T (X u) * v296260 T (X u)| := le_abs_self _
        _ = |w917169 T (X u)| * |v296260 T (X u)| := abs_mul _ _
        _ ≤ (num i * β₀ * rexp (-((start i : ℝ) * η))) * (num i * β₀) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = b := by rw [hb]; ring
    · have h0 : X u = 0 := by
        funext τ v
        rw [w836095]
        simp [w359749, w939313.ρ, hu, w676364, w697876]
      simp [h0, w917169, v296260]
  have hcard : (Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card ≤
      D.w176945 (num i) * D.Q (num i) := by
    calc _ ≤ (Finset.univ.image (D.y (num i))).card :=
          Finset.card_le_card fun u hu => by simpa using hu
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = _ := by simp
  calc ∑ u, w917169 T (X u) * v296260 T (X u)
      ≤ ∑ u, (if (∃ p, D.y (num i) p = u) then b else 0) := Finset.sum_le_sum fun u _ => hP u
    _ = ((Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card : ℝ) * b := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) w055743

end Field

end w920300.v850939.w750866
