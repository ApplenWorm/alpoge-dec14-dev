module

public import P.M26907
public import P.M95856

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w117123

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w092863 {η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') : Measurable f := by
  have h : f = (fun j : ℤ => f (j * η)) ∘ (fun u => ⌊u / η⌋) := by
    funext u
    show f u = f (⌊u / η⌋ * η)
    exact hf _ _ (by simp [hη.ne'])
  rw [h]
  exact measurable_from_top.comp ((measurable_id.div_const η).floor)

theorem w757556 {a₀ η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') (d : ℕ) : Measurable (w167969 a₀ f d) := by
  have hg : Measurable fun μ : ℝ => f (Real.log (a₀ / μ)) :=
    (w092863 hη hf).comp (Real.measurable_log.comp (measurable_const.div measurable_id))
  unfold w167969
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_const hg)) measurable_const measurable_const

theorem w683993 (g : w566519) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {i : ℕ}
    {μ : ℝ} (hμ : μ ∈ g.w158275 i) : ⌊Real.log (a₀ / μ) / g.η⌋ = (g.K : ℤ) - i - 1 := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.w751549
  have hη := g.w890138
  have hμ0 : 0 < μ := lt_trans (by positivity) h1
  have hl : Real.log (a₀ / μ) = Real.log g.β + g.K * g.η - Real.log μ := by
    rw [ha, Real.log_div (by positivity) hμ0.ne', Real.log_mul hβ.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have l1 : Real.log g.β + i * g.η < Real.log μ := by
    have := Real.log_lt_log (by positivity) h1
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have w079641 : Real.log μ ≤ Real.log g.β + (i + 1) * g.η := by
    have := Real.log_le_log hμ0 h2
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  rw [Int.floor_eq_iff, hl]
  push_cast
  constructor
  · rw [le_div_iff₀ hη]; nlinarith
  · rw [div_lt_iff₀ hη]; nlinarith

theorem w455320 (g : w566519) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {μ : ℝ} (hμ0 : 0 < μ)
    (hoff : ∀ i < g.K, μ ∉ g.w158275 i) : Real.log (a₀ / μ) < 0 ∨ g.K * g.η ≤ Real.log (a₀ / μ) := by
  by_contra hc
  push_neg at hc
  obtain ⟨hu0, hu1⟩ := hc
  have hβ := g.w751549
  have hη := g.w890138
  have ha0 : 0 < a₀ := by rw [ha]; positivity
  have w354342 : Real.exp (Real.log (a₀ / μ)) = a₀ / μ := Real.exp_log (div_pos ha0 hμ0)
  generalize hu : Real.log (a₀ / μ) = u at hu0 hu1 w354342
  have hj1 : (⌊u / g.η⌋₊ : ℝ) ≤ u / g.η := Nat.floor_le (div_nonneg hu0 hη.le)
  have hj2 : u / g.η < ⌊u / g.η⌋₊ + 1 := Nat.lt_floor_add_one _
  have w706711 : ⌊u / g.η⌋₊ < g.K := by
    rw [Nat.floor_lt (div_nonneg hu0 hη.le), div_lt_iff₀ hη]; exact hu1
  apply hoff (g.K - 1 - ⌊u / g.η⌋₊) (by omega)
  have hμ : μ = g.β * Real.exp (g.K * g.η - u) := by
    rw [Real.exp_sub, ← mul_div_assoc, ← ha, w354342]
    field_simp
  have hcast : ((g.K - 1 - ⌊u / g.η⌋₊ : ℕ) : ℝ) = g.K - 1 - ⌊u / g.η⌋₊ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [le_div_iff₀ hη] at hj1
  rw [div_lt_iff₀ hη] at hj2
  unfold w566519.w158275
  rw [hμ, hcast]
  constructor
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hβ
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem w659304 (g : w566519) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {m : ℕ} {f : ℝ → ℝ}
    (hcell : ∀ u u', ⌊u / g.η⌋ = ⌊u' / g.η⌋ → f u = f u') (hle : ∀ u, f u ≤ m)
    (w579418 : ∀ u, u < 0 ∨ g.K * g.η ≤ u → f u ≤ 0) :
    w849085 m (w167969 a₀ f) ∧ g.w616240 (w167969 a₀ f) ∧ ∀ d μ, w167969 a₀ f d μ ≤ 1 := by
  have h1 : ∀ d μ, w167969 a₀ f d μ ≤ 1 := by
    intro d μ; unfold w167969; split_ifs <;> simp
  refine ⟨⟨fun d => w757556 g.w890138 hcell d, ⟨1, h1⟩, ?_, ?_⟩, ⟨?_, ?_⟩, h1⟩
  · intro d μ
    unfold w167969
    by_cases h2 : 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ))
    · rw [if_pos h2]; split_ifs <;> simp
    · rw [if_neg h2, if_neg]
      rintro ⟨h3, h4⟩
      exact h2 ⟨h3, by push_cast at h4; linarith⟩
  · intro d hd
    funext μ
    unfold w167969
    rw [if_neg]
    · rfl
    rintro ⟨_, h⟩
    have e1 := hle (Real.log (a₀ / μ))
    have e2 : (m : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · intro d i _ μ hμ μ' hμ'
    have hβ := g.w751549
    have hp : 0 < μ := lt_trans (by positivity) hμ.1
    have hp' : 0 < μ' := lt_trans (by positivity) hμ'.1
    unfold w167969
    rw [hcell _ _ ((w683993 g ha hμ).trans (w683993 g ha hμ').symm)]
    simp [hp, hp']
  · intro d μ hoff
    unfold w167969
    rw [if_neg]
    rintro ⟨hp, h⟩
    have e1 := w579418 _ (w455320 g ha hp hoff)
    have e2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith

theorem w957627 {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 0 < M) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / (η / M)⌋ = ⌊u' / (η / M)⌋) : w697876 η ψ s u = w697876 η ψ s u' := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e1 : ∀ v : ℝ, v / (η / M) = v / η * M := fun v => by field_simp
  have key : ∀ v : ℝ, ((s * M : ℕ) : ℤ) ≤ ⌊v / (η / M)⌋ ↔ (s : ℝ) * η ≤ v := by
    intro v
    rw [Int.le_floor, e1]
    push_cast
    constructor
    · intro hh
      have : (s : ℝ) ≤ v / η := le_of_mul_le_mul_right hh hM'
      rwa [le_div_iff₀ hη] at this
    · intro hh
      have : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
      exact mul_le_mul_of_nonneg_right this hM'.le
  have f1 : ∀ v : ℝ, (s : ℝ) * η ≤ v → ⌊(v - s * η) / η⌋₊ = ⌊v / (η / M)⌋.toNat / M - s := by
    intro v w573381
    have w401429 : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
    have e2 : (v - s * η) / η = v / η - s := by rw [sub_div, mul_div_cancel_right₀ _ hη.ne']
    have w694113 : ⌊v / (η / M)⌋.toNat / M = ⌊v / η⌋₊ := by
      rw [Int.floor_toNat, e1, ← Nat.floor_div_natCast, mul_div_cancel_right₀ _ hM'.ne']
    have w033666 := Nat.floor_add_natCast (sub_nonneg.2 w401429) s
    rw [sub_add_cancel] at w033666
    rw [e2, w694113]
    omega
  unfold w697876
  by_cases hs : (s : ℝ) * η ≤ u
  · have hs' : (s : ℝ) * η ≤ u' := (key u').1 (by rw [← h]; exact (key u).2 hs)
    rw [if_pos hs, if_pos hs', f1 u hs, f1 u' hs', h]
  · have hs' : ¬ (s : ℝ) * η ≤ u' := fun hh => hs ((key u).1 (by rw [h]; exact (key u').2 hh))
    rw [if_neg hs, if_neg hs']

theorem w333318 (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) : 0 ≤ w697876 η (fun j => (ψ j : ℝ)) s u := by
  unfold w697876; split_ifs <;> positivity

theorem w181715 {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) {u u' : ℝ} (h : ⌊u / η'⌋ = ⌊u' / η'⌋) : w383082 η' l n F i τ u = w383082 η' l n F i τ u' := by
  simp only [w383082, v758983, h]

theorem w381329 {G : Type*} [Group G] [Fintype G] {η' l : ℝ} (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) (hη : 0 < η') (hl : 0 ≤ l) {u : ℝ} (hu : u < 0 ∨ 2 * l ≤ u) : w383082 η' l n F i τ u = 0 := by
  unfold w383082
  rcases hu with hu | hu
  · rw [if_neg]
    rintro ⟨h1, -⟩
    have a1 : ⌊u / η'⌋ < 0 := Int.floor_lt.2 (by push_cast; exact div_neg_of_neg_of_pos hu hη)
    have a2 : 0 ≤ ⌈l / η'⌉ := Int.ceil_nonneg (div_nonneg hl hη.le)
    omega
  · split_ifs
    · unfold v758983
      rw [if_neg]
      rintro ⟨-, h2⟩
      have e1 := Int.lt_floor_add_one (u / η')
      rw [div_lt_iff₀ hη] at e1
      linarith
    · rfl

theorem w552861 {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) {F : G → ℝ → ℝ} (i : ℕ) (τ : G)
    (hF : ∀ τ u, 0 ≤ F τ u) (u : ℝ) : w383082 η' l n F i τ u ≤ n := by
  unfold w383082 v758983
  split_ifs
  all_goals first
    | positivity
    | linarith [hF τ (⌊u / η'⌋ * η' - l), le_max_left (F τ (⌊u / η'⌋ * η' - l)) (F τ ((⌊u / η'⌋ + 1) * η' - l))]

theorem w050328 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      (∀ k, w733139 w231743.w R.sc' R.w229224 R.B' w231743.w246276 (w342988 w231743.a₀ (R.S k))) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun w402844 _ w908345 w066321 c B => ⟨3, fun w231743 R hx k => ?_⟩⟩
  have hx0 : 0 < w231743.x := by linarith
  have w922451 : 1 ≤ Real.log w231743.x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have w117014 : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297
  have hM : (0 : ℝ) < R.M₀ := by exact_mod_cast R.w309291
  have w018422 : 0 < w231743.η / R.M₀ := div_pos w117014 hM
  have w512847 : 0 < R.Z := by linarith [R.w472339]
  have hh : 0 < w231743.h := lt_of_lt_of_le (pow_pos w512847 _) R.w723118
  have w450647 : R.w390990.η = w231743.η / R.M₀ := R.w607622
  have hK : (R.w390990.K : ℝ) * R.w390990.η = R.w582575 * (w231743.η / R.M₀) + Real.log w231743.x := by
    rw [R.w056567, w450647, ← w231743.w749008]; push_cast; field_simp
  have ha : w231743.a₀ = R.w390990.β * Real.exp (R.w390990.K * R.w390990.η) := by
    show w231743.h * w231743.x = _
    rw [hK, R.w163319, mul_assoc, ← Real.exp_add,
      show -(↑R.w582575 * (w231743.η / ↑R.M₀)) + (↑R.w582575 * (w231743.η / ↑R.M₀) + Real.log w231743.x) = Real.log w231743.x by ring,
      Real.exp_log hx0]
  have w190203 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have w640264 : 2 * Real.log R.q₀ ≤ R.w390990.K * R.w390990.η := by
    have hβ := R.w390990.w751549
    have e1 : R.w390990.β * (R.q₀ : ℝ) ^ 2 ≤ w231743.h * w231743.x := by
      have := R.w365417; rwa [le_div_iff₀ (by positivity)] at this
    have e2 : (R.q₀ : ℝ) ^ 2 ≤ Real.exp (R.w390990.K * R.w390990.η) := by
      have w694113 : w231743.h * w231743.x = R.w390990.β * Real.exp (R.w390990.K * R.w390990.η) := ha
      rw [w694113] at e1
      exact le_of_mul_le_mul_left e1 hβ
    have := Real.log_le_log (by positivity) e2
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    linarith
  have hKs : 0 ≤ (R.w582575 : ℝ) * (w231743.η / R.M₀) := by positivity
  have w984379 : w231743.x ≤ w231743.x * Real.log w231743.x ^ 2 := by
    have w667311 : 1 ≤ Real.log w231743.x ^ 2 := one_le_pow₀ w922451
    have := mul_le_mul_of_nonneg_left w667311 hx0.le
    linarith
  have w097931 : w231743.x * Real.log w231743.x ^ 2 ≤ (w231743.w246276 : ℝ) := Nat.le_ceil _
  have w254087 : 1 ≤ w231743.w246276 := Nat.ceil_pos.2 (lt_of_lt_of_le hx0 w984379)
  have w570746 : w231743.x * Real.log w231743.x ^ 2 ≤ w231743.x ^ (3 : ℝ) := by
    have hl : Real.log w231743.x ≤ w231743.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h0 : 0 ≤ Real.log w231743.x := by linarith
    nlinarith [mul_le_mul hl hl h0 hx0.le]
  have w859824 : w231743.x ^ (3 : ℝ) ≤ R.Z := by
    have e1 : w231743.x ^ (3 : ℝ) ≤ w231743.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [R.w128842])
    have e2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ w190203
    have w694113 : 0 ≤ w231743.x ^ (4 * (a + 30)) := by positivity
    nlinarith [R.w357577]
  have w314907 : w231743.w246276 ≤ R.sc'.n := by
    rw [R.n'_eq]; exact Nat.ceil_mono (by linarith)
  have hn : (w231743.sc.n : ℝ) ≤ w231743.w246276 := by
    rw [w231743.w370779.n_eq]
    exact_mod_cast Nat.ceil_mono w984379
  have hψ : ∀ ν τ j, ((w231743.ψ ν τ j : ℕ) : ℝ) ≤ w231743.w246276 := fun ν τ j => by
    have e1 : ((w231743.ψ ν τ j : ℕ) : ℝ) ≤ w231743.num ν := by exact_mod_cast w231743.w267505 ν τ j
    linarith [w231743.num_le ν]
  have w172889 : ∀ b τ u, 0 ≤ w231743.w664428 b τ u := fun b τ u => by
    unfold w177254.w664428 w738418
    exact Finset.sum_nonneg fun _ _ => w333318 _ _ _ _
  refine ⟨w254087, w314907, R.w390990, R.w767447, R.w154261, fun τ => ?_⟩
  refine w659304 (f := R.S k τ) R.w390990 ha ?_ ?_ ?_
  · intro u u' h
    rw [w450647] at h
    cases k with
    | inl ν =>
      show w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u =
        w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u'
      exact w957627 w117014 R.w309291 _ _ h
    | inr bi =>
      show w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2 τ u = w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2 τ u'
      unfold w497097.w253013
      exact w181715 _ _ _ _ _ _ h
  · intro u
    cases k with
    | inl ν =>
      show w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u ≤ w231743.w246276
      unfold w697876
      split_ifs
      · exact hψ _ _ _
      · positivity
    | inr bi =>
      show w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2 τ u ≤ w231743.w246276
      exact (w552861 _ _ _ _ _ (fun τ u => w172889 _ τ u) u).trans hn
  · intro u hu
    rw [hK] at hu
    cases k with
    | inl ν =>
      show w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u ≤ 0
      unfold w697876
      split_ifs with hs
      · rcases hu with hu | hu
        · have : 0 ≤ (w231743.start ν : ℝ) * w231743.η := by positivity
          linarith
        · have e1 := Nat.lt_floor_add_one ((u - w231743.start ν * w231743.η) / w231743.η)
          rw [div_lt_iff₀ w117014] at e1
          have e2 := w231743.w944765 ν
          have hz := w231743.ψ_zero ν τ ⌊(u - w231743.start ν * w231743.η) / w231743.η⌋₊ (by linarith)
          simp [hz]
      · exact le_rfl
    | inr bi =>
      show w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2 τ u ≤ 0
      unfold w497097.w253013 w497097.w388437
      rw [w381329 _ _ _ _ w018422 (Real.log_nonneg w190203)]
      rcases hu with hu | hu
      · exact Or.inl hu
      · right
        show 2 * Real.log R.q₀ ≤ u
        linarith

end w920300.w117123

