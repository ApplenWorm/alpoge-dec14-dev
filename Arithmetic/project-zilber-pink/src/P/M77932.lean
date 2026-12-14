module
public import P.M90321
public import P.M43166
public import P.M55214
public import P.M14995
public import P.M56492
public import P.M68442
public import P.M55048
public import P.M05123
public import P.M70872
public import P.M64951
public import P.M78089

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field
namespace w467794
open w883580.w467794 (w649386 w388460)
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w785308 {σ : Type} [Fintype σ] [DecidableEq σ] {w : w178017 L} {P : Nat.Primes} {n : ℕ} {τ τ' : ℝ}
    {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} {V : σ → w131897 → 𝓞 L} (h : w.w098394 P n τ E V) (hτ : τ ≤ τ') :
    w.w098394 P n τ' E V :=
  ⟨h.1, fun α => (h.2 α).trans hτ⟩

private theorem w530373 {σ : Type} [Fintype σ] [DecidableEq σ] {w : w178017 L} {P : Nat.Primes} {n : ℕ}
    {τ : ℝ} {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} {V : σ → w131897 → 𝓞 L} (h : w.w098394 P n τ E V)
    (hV : ∀ α, Loc (V α)) (g : w328301) : w.w098394 P n τ (fun α => w205776 g (E α)) (fun α => w205776 g (V α)) := by
  refine ⟨?_, fun α => ?_⟩
  · exact h.1.w205776 g
  · have hloc : Loc fun o => E α o ≠ w.w293067 P n (V α o) :=
      ((h.1.1.comp fun x => x α).v908891 ((hV α).comp fun v => w.w293067 P n v)).comp fun p => p.1 ≠ p.2
    have := w428642 g hloc
    calc v780494 (fun o => w205776 g (E α) o ≠ w.w293067 P n (w205776 g (V α) o)) =
          v780494 (w205776 g fun o => E α o ≠ w.w293067 P n (V α o)) := rfl
      _ = v780494 (fun o => E α o ≠ w.w293067 P n (V α o)) := this
      _ ≤ τ := h.2 α

private theorem w498029 (w : w178017 L) (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) :
    w.v040221 P (t • y) = t • w.v040221 P y := by
  unfold w178017.v040221
  split_ifs with hP
  · exact w883580.Field.w507421.w817772 _ t y
  · exact (w903466.v171606 t).symm

theorem w549986 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ} {V : Fin 2 → w131897 → 𝓞 L}
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.w428852 ω S n V β q) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.w620358 ω S G n V := by
  obtain ⟨hloc, ⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, w895930⟩ := hR
  obtain ⟨w109371, hω, w916902⟩ := id hreg
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, w903318, w817782, hΛ⟩ := id w109371
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have w315607 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans w903318
  have hG : (100 : ℝ) ≤ G := hS.trans w315607
  have w234599 : w.w809109 ≤ S := by
    rcases le_or_gt w.w809109 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1.le (by norm_num : (10 : ℕ) ≠ 0)).trans w916902
  have w344235 : w.w809109 ≤ G := w234599.trans w315607
  have hab : ∀ α, w849085 n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have w700477 : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hcard : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hst : w263960 ω S n (fun _ => ![a, c]) := ⟨fun P _ => ⟨hab, w700477⟩, hcard, hn⟩
  have w169809 : ∀ P ∈ ω.S, ∃ E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n), w.w098394 P n (v918804 S) E V := by
    intro P hP
    obtain ⟨E, hE, -⟩ := w895930 P hP
    exact ⟨E, hE⟩
  choose! E hE using w169809
  have w399197 := w178017.w463243.move hst hω hloc h g
  obtain ⟨y, f, hy, w029106, hfe, hfy⟩ := h
  obtain ⟨y₂, f₂, hy₂, w256999, w935170, w745071⟩ := w399197
  have w117673 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hyh := hy.smul (1 / 2 : ℝ≥0)
  have w700352 := hy₂.smul (1 / 2 : ℝ≥0)
  rw [w117673] at hyh w700352
  have w578794 : S ^ 3 + 1 ≤ S ^ 4 := by
    have h3 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    nlinarith [show S ^ 4 = S * S ^ 3 by ring]
  have w819297 : S ^ 3 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 3 ≤ 50)).trans w903318
  have w827815 : G ^ 10 ≤ ω.Λ :=
    (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ G) (by norm_num : 10 ≤ 1000)).trans hΛ
  obtain ⟨z, hz, -, w172296⟩ := w429240 w ω hω (S := G) (δ := G⁻¹) hG w344235 (by rw [one_div])
    (inv_le_one_of_one_le₀ (by linarith)) (by linarith : 1 / 2 * S ^ 3 ≤ G) (by linarith : 1 / 2 * S ^ 3 ≤ G)
    (by linarith : 1 / 2 * B ≤ G) (by linarith : 1 / 2 * B ≤ G) w827815 hyh w700352
  have hb : w849085 n (w649386 a c) := w388460 ha hc
  have w418262 : ∀ m μ, ((w649386 a c m μ : ℝ≥0) : ℝ) ≤ S := by
    intro m μ
    have h1 := haS m μ
    have h2 : ((c m μ : ℝ≥0) : ℝ) ≤ S := (NNReal.coe_le_coe.2 (hca m μ)).trans h1
    simp only [w649386, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    linarith
  have w123776 : w.w733139 ω S n (fun _ => ![w649386 a c, w649386 a c]) V := by
    refine ⟨hloc, hcard, fun P hP => ⟨?_, ?_, hn P hP, E P, hE P hP⟩⟩
    · intro α
      fin_cases α <;> exact hb
    · intro α m μ
      fin_cases α <;> exact w418262 m μ
  have w551961 : 0 ≤ v918804 S := by unfold v918804; positivity
  have hτ1 : 3 * v918804 S ≤ 1 := by
    have : v918804 S ≤ 1 / 100 := by
      unfold v918804
      have hi : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
      calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
        _ ≤ 1 / 100 := by simpa using hi
    linarith
  have hx0 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have hx1 : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have w756733 : G⁻¹ ≤ S⁻¹ ^ 9 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans w903318)
  have w740289 : S⁻¹ ^ 9 + 1 / 2 * S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := by
    have w750025 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 4 := pow_le_pow_of_le_one hx0 (by linarith) (by norm_num)
    have h42 : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 * (1 / 100) ^ 2 := by
      rw [show S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 by ring]
      gcongr
    nlinarith [pow_nonneg hx0 2]
  have key : ∀ P ∈ ω.S,
      dist (w.v040221 P z) (w.v040221 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.v040221 P ((1 / 2 : ℝ≥0) • y₂)) ≤ G⁻¹ →
      dist (w.v040221 P z) (w.v886128.v896483 P n ![w649386 a c, w649386 a c] (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by
    intro P hP w138866
    have w134757 : 7 ≤ (P : ℕ) := ω.w899016 P hP
    have w203611 := hE P hP
    set E₀ := E P 0 with w636585
    set E₁ := E P 1 with w371426
    have w990749 : E P = ![E₀, E₁] := w883580.w467794.w007468 _
    have w904687 : w369767 fun o α => ![E₀, E₁] α o := by rw [← w990749]; exact w203611.1
    set β : (ZMod ((P : ℕ) ^ n))ˣ := 1 with w499597
    have hβ : (β : ZMod ((P : ℕ) ^ n)) = 1 := Units.val_one
    set w384364 : w131897 → ZMod ((P : ℕ) ^ n) := fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + 1 * E₀ o with w081106
    have d1 : dist (w.v040221 P y) (w.v886128.v896483 P n ![a, c] ![E₀, w384364]) ≤ f P := by
      rw [w883580.w467794.w955507 w.v886128 w134757 ha hc (fun m μ => hca m μ) w904687 β 1, ← w990749]
      exact hfy P hP (E P) w203611
    set G' : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n) := fun α => w205776 g (E P α) with hG'
    have w154073 : w.w098394 P n (v918804 S) G' (fun α => w205776 g (V α)) := w530373 w203611 hloc g
    have w982697 := w745071 P hP G' w154073
    set F' : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n) := ![w384364, fun o => -E₁ o] with hF'
    have w590558 : w369767 fun o α => F' α o := by
      have h1 := w904687.comp (w546029 (w883580.w467794.w495878 β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have hvm : ∀ o, w205776 g (V 0) o = V 0 o + V 1 o := fun o => congrFun hg0 o
    have w291060 : ∀ o, w205776 g (V 1) o = -V 1 o := fun o => congrFun hg1 o
    have hpr : ∀ α, v780494 (fun o => G' α o ≠ F' α o) ≤ 3 * v918804 S := by
      have w961853 := w154073.2 0
      have hv1 := w154073.2 1
      have he0 := w203611.2 0
      have he1 := w203611.2 1
      intro α
      fin_cases α
      · have hsub := (w565168.w268309 (A := fun o => G' 0 o ≠ F' 0 o)
          (B := fun o => G' 0 o ≠ w.w293067 P n (w205776 g (V 0) o))
          (C := fun o => E P 0 o ≠ w.w293067 P n (V 0 o) ∨ E P 1 o ≠ w.w293067 P n (V 1 o)) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h2, h3⟩ := hno
            apply ho
            rw [h1, hvm o, map_add]
            simp only [hF', w081106, Matrix.cons_val_zero, hβ]
            linear_combination -h2 - h3).trans (add_le_add le_rfl (w565168.w268309 fun o ho => ho))
        simp only [Fin.zero_eta, Fin.isValue] at hsub ⊢
        linarith
      · have hsub := (w565168.w268309 (A := fun o => G' 1 o ≠ F' 1 o)
          (B := fun o => G' 1 o ≠ w.w293067 P n (w205776 g (V 1) o))
          (C := fun o => E P 1 o ≠ w.w293067 P n (V 1 o)) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h3⟩ := hno
            apply ho
            rw [h1, w291060 o, map_neg]
            simp only [hF', Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
            linear_combination h3)
        simp only [Fin.mk_one, Fin.isValue] at hsub ⊢
        linarith
    have w549387 : dist (w.v886128.v896483 P n ![a, c] G') (w.v886128.v896483 P n ![a, c] F') ≤ S⁻¹ ^ 4 := by
      have w011886 : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hM := w.v886128.w016761 P hab w700477 w154073.1 w590558 (τ' := 3 * v918804 S) (by linarith) hτ1 hpr
      have hk := w265178 (τ' := 3 * v918804 S) (h := (n : ℝ) * Real.log P) hS (by linarith)
        (by linarith) w011886 (hn P hP)
      have hκ : 0 ≤ w001460 (3 * v918804 S) (n * Real.log P) := Real.sqrt_nonneg _
      have hmul : 4 * S * ((Fintype.card (Fin 2) : ℕ) : ℝ) * w001460 (3 * v918804 S) (n * Real.log P) ≤
          4 * S * S * w001460 (3 * v918804 S) (n * Real.log P) := by
        have h0 : 0 ≤ 4 * S * w001460 (3 * v918804 S) (n * Real.log P) := mul_nonneg (by linarith) hκ
        have w109726 : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by simp; linarith
        nlinarith
      exact hM.trans (hmul.trans hk)
    have w148543 : w.v886128.v896483 P n ![a, c] F' = w.v886128.v896483 P n ![c, a] ![E₀, w384364] := by
      have hs := w883580.w467794.w955507 w.v886128 w134757 ha hc (fun m μ => hca m μ) w590558 β 1
      have w990265 : (fun o => (β : ZMod ((P : ℕ) ^ n)) * (fun o => -E₁ o) o + 1 * w384364 o) = E₀ := by
        funext o
        simp only [w081106]
        ring
      rw [w990265] at hs
      rw [hF', ← hs, w883580.w467794.w327572 w.v886128 w134757]
    have d2 : dist (w.v040221 P y₂) (w.v886128.v896483 P n ![c, a] ![E₀, w384364]) ≤ f₂ P + S⁻¹ ^ 4 := by
      rw [← w148543]
      exact (dist_triangle _ _ _).trans (add_le_add w982697 w549387)
    have w504623 : w369767 fun o α => ![E₀, w384364] α o := by
      have h1 := w904687.comp (w546029 (w883580.w467794.w704119 β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have w850081 := w883580.w467794.w515205 w.v886128 w134757 ha hc w504623
    have hT : w.v886128.v896483 P n ![w649386 a c, w649386 a c] (E P) =
        w.v886128.v896483 P n ![w649386 a c, w649386 a c] ![E₀, w384364] := by
      rw [w990749, w883580.w467794.w955507 w.v886128 w134757 hb hb (fun _ _ => le_rfl) w904687 β 1]
    rw [hT, ← w850081]
    calc dist (w.v040221 P z) ((1 / 2 : ℝ≥0) • w.v886128.v896483 P n ![a, c] ![E₀, w384364] ⊞₂
          (1 / 2 : ℝ≥0) • w.v886128.v896483 P n ![c, a] ![E₀, w384364])
        ≤ dist (w.v040221 P z) (w.v040221 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.v040221 P ((1 / 2 : ℝ≥0) • y₂)) +
          dist (w.v040221 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.v040221 P ((1 / 2 : ℝ≥0) • y₂))
            ((1 / 2 : ℝ≥0) • w.v886128.v896483 P n ![a, c] ![E₀, w384364] ⊞₂
              (1 / 2 : ℝ≥0) • w.v886128.v896483 P n ![c, a] ![E₀, w384364]) :=
          dist_triangle _ _ _
      _ ≤ G⁻¹ + (dist (w.v040221 P ((1 / 2 : ℝ≥0) • y)) ((1 / 2 : ℝ≥0) • w.v886128.v896483 P n ![a, c] ![E₀, w384364]) +
          dist (w.v040221 P ((1 / 2 : ℝ≥0) • y₂)) ((1 / 2 : ℝ≥0) • w.v886128.v896483 P n ![c, a] ![E₀, w384364])) :=
          add_le_add w138866 (w933315 _ _ _ _)
      _ = G⁻¹ + (1 / 2 * dist (w.v040221 P y) (w.v886128.v896483 P n ![a, c] ![E₀, w384364]) +
          1 / 2 * dist (w.v040221 P y₂) (w.v886128.v896483 P n ![c, a] ![E₀, w384364])) := by
          rw [w498029, w498029]
          erw [w903466.v039638, w903466.v039638]
          rw [w117673]
      _ ≤ G⁻¹ + (1 / 2 * f P + 1 / 2 * (f₂ P + S⁻¹ ^ 4)) := by gcongr
      _ ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by linarith
  have w189015 : ∀ P, 0 ≤ (f P + f₂ P) / 2 := fun P => by
    have := w029106 P
    have := w256999 P
    positivity
  have w112245 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) ≤ e := by
    have h1 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) =
        (∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * f₂ P) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [h1]
    linarith
  have w184270 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + G⁻¹ ≤ S ^ 7 := by
    have h1 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have w337904 : ω.w953472 (S⁻¹ ^ 9) fun P =>
      dist (w.v040221 P z) (w.v886128.v896483 P n ((fun _ => ![w649386 a c, w649386 a c]) P) (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 :=
    v052466.w953472.mono ω w172296 w756733 fun P hP w138866 => key P hP w138866.1
  have w138761 : ∀ P ∈ ω.S, w.w098394 P n (4 * v918804 S) (E P) V := fun P hP => w785308 (hE P hP) (by linarith)
  have hfin := w.w890109 hreg w123776 hz w184270 E w138761 w189015 (by linarith) w112245 w337904
  refine hfin.mono ?_ ?_
  · have w823810 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
    have w671926 : 0 ≤ 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 := by positivity
    have hA : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 ≤ S ^ 4 := by linarith
    have h1 : 10 * w.w809109 ≤ S ^ 2 := by nlinarith
    have h2 : 10 * w.w809109 * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G ≤ S ^ 2 * S ^ 4 * S := by
      calc 10 * w.w809109 * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G =
            (10 * w.w809109) * ((1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G) := by ring
        _ ≤ S ^ 2 * ((1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg w671926 w823810)
        _ ≤ S ^ 2 * (S ^ 4 * S) := by
            gcongr
        _ = S ^ 2 * S ^ 4 * S := by ring
    have h4 : S ^ 2 * S ^ 4 * S ≤ S ^ 30 := by
      rw [show S ^ 2 * S ^ 4 * S = S ^ 7 by ring]
      exact pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  · have h1 : 0 ≤ 1 / S := by positivity
    have h2 : (2 : ℝ) / S = 2 * (1 / S) := by ring
    linarith

end w467794
end w883580.Field.v690086
