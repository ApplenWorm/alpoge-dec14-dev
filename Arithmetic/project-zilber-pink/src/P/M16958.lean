module
public import P.M70160
public import P.M87564
public import P.M42796
public import P.M14479
public import P.M92997
public import P.M61563
public import P.M58307
public import P.M29798
public import P.M36015
public import P.M99365
public import P.M36564
public import P.M50435

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w357961.w080701.w063112 w883580.Field

set_option maxHeartbeats 800000 in
theorem w178017.w836834 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    w.w913560 ω S G → w.w809109 ≤ w046264 → 2 ≤ w046264 → Real.log S ≤ w046264 → (∀ P ∈ ω.S, Real.log P ≤ w046264) →
    w046264 ^ c ≤ S → 100 * w046264 ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ w046264 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 U) β (fun _ => q₁) (l * w046264 ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * w891696 η (μ / l)).toNNReal) ∧
      w.v753664 ω S 1 (fun P (_ : Unit) => w710744 (f P)) β (fun _ => q₁) (l * w046264 ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := w178017.w174081 L c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω β S G w046264 l η q₁ _ U hreg w916902 hL w862524 hPL hLc w147088 w285604 w726199 w145009 w802636 hη w807206 w794970 hl hP w467446 w262958 w721042 w819670 h
  have w088852 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have w308160 : (0 : ℝ) < l := by linarith
  have w713276 : ω.S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := ω.w654244
    rw [hemp, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀, w204426⟩ := ω.S.exists_max_image (fun P => (P : ℕ)) w713276
  set w073512 : ℕ := ⌈4 * ((P₀ : ℕ) : ℝ) * S ^ 20⌉₊ with w715305
  have w759416 : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ w073512 := by
    intro P hP'
    have h1 : ((P : ℕ) : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast w204426 P hP'
    have w739633 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h2 : 4 * ((P : ℕ) : ℝ) * S ^ 20 ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 := by
      apply mul_le_mul_of_nonneg_right _ w739633
      linarith
    exact h2.trans (Nat.le_ceil _)
  have w446969 : 0 < w073512 := by
    have := w759416 P₀ hP₀
    have w134757 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hP P₀ hP₀).1
    have : (0 : ℝ) < w073512 := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  haveI : NeZero w073512 := ⟨w446969.ne'⟩
  have w478662 : (w073512 : ℝ) * S ^ 40 ≤ q₁ := by
    have h1 : (w073512 : ℝ) ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := w467446 P₀ hP₀
    have hP1 : (1 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P₀ hP₀).1; omega : 1 ≤ (P₀ : ℕ))
    have w560937 : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
    have w739633 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    calc (w073512 : ℝ) * S ^ 40 ≤ (4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1) * S ^ 40 := by gcongr
      _ = 4 * (((P₀ : ℕ) : ℝ) * S ^ 60) + S ^ 40 := by ring
      _ ≤ 100 * ((P₀ : ℕ) : ℝ) * S ^ 60 := by
        have w264636 : S ^ 40 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have w911673 : S ^ 60 ≤ ((P₀ : ℕ) : ℝ) * S ^ 60 := le_mul_of_one_le_left (by positivity) hP1
        nlinarith
      _ ≤ q₁ := h2
  obtain ⟨X, Y, hXY, w783168⟩ := w381464 (D := w.D) q₁ w073512
  have w736504 : ∀ P ∈ ω.S, ∃ w258151 γ₂ : ℝ → ℝ≥0, Measurable w258151 ∧ Measurable γ₂ ∧ (∀ μ, (w258151 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), w258151 μ - w080701.v384309 η l = w080701.v034202 η l μ) ∧
      ∀ e₁ e₂ : w131897 → ZMod (P : ℕ), w369767 (v908891 e₁ e₂) →
        w512847 (P : ℕ) (fun i => ((w074350 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.v886128.w173384 P U fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.v886128.w558781 P w258151 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.v886128.w558781 P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.v886128.w619619 (hP P hP').1 (w.v886128.w012600.1 P) hη w807206 hl (hP P hP').2 w262958 w721042 w819670
  choose! w258151 γ₂ hγ using w736504
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => v036057 (P : ℕ) (w258151 P) μ / l.toNNReal) else 0
    with w388461
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => v036057 (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with w799495
  have w986558 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (v036057 (P : ℕ) γ) := by
    intro P γ w418518
    unfold v036057
    rw [w.v886128.w012600.1 P]
    exact w418518.indicator measurableSet_Ioo
  have w761118 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, (∀ μ, (γ μ : ℝ) ≤ 3 * l) → ∀ μ,
      ((v036057 (P : ℕ) γ μ / l.toNNReal : ℝ≥0) : ℝ) ≤ 3 := by
    intro P γ w341837 μ
    have hc : (v036057 (P : ℕ) γ μ : ℝ) ≤ 3 * l := by
      unfold v036057
      by_cases h : μ ∈ w357961.w560388.v383305 (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact w341837 μ
      · rw [Set.indicator_of_notMem h]; simp; linarith
    rw [NNReal.coe_div, Real.coe_toNNReal _ w308160.le, div_le_iff₀ w308160]
    linarith
  have hfm : ∀ P, Measurable (f P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [w388461, hP', if_true]
      exact ((w986558 P _ (hγ P hP').1).div_const _)
    · simp only [w388461, hP', if_false]
      exact measurable_const
  have hgm : ∀ P, Measurable (g P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [w799495, hP', if_true]
      exact ((w986558 P _ (hγ P hP').2.1).div_const _)
    · simp only [w799495, hP', if_false]
      exact measurable_const
  have hfb : ∀ P μ, (f P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [w388461, hP', if_true]
      exact w761118 P _ (hγ P hP').2.2.1 μ
    · simp only [w388461, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hgb : ∀ P μ, (g P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [w799495, hP', if_true]
      exact w761118 P _ (hγ P hP').2.2.2.1 μ
    · simp only [w799495, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * w891696 η (μ / l)).toNNReal := by
    intro P hP' μ
    simp only [w388461, hP', if_true]
    exact w337386 (w.v886128.w012600.1 P) hη w807206 hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
  refine ⟨f, hfm, hfb, hf, ?_⟩
  have w054073 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → (∀ μ, (γ μ : ℝ) ≤ 3 * l) →
      w485894 (P : ℕ) γ ∧ w485894 (P : ℕ) (v036057 (P : ℕ) γ) := by
    intro P γ w418518 w341837
    have hb : ∀ μ, γ μ ≤ (3 * l).toNNReal := fun μ => (Real.le_toNNReal_iff_coe_le (by linarith)).2 (w341837 μ)
    have hcb : ∀ μ, v036057 (P : ℕ) γ μ ≤ (3 * l).toNNReal := by
      intro μ
      unfold v036057
      by_cases h : μ ∈ w357961.w560388.v383305 (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact hb μ
      · rw [Set.indicator_of_notMem h]; exact zero_le
    exact ⟨⟨w418518, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩,
      ⟨w986558 P γ w418518, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hcb μ⟩⟩⟩
  have hln : ∀ P : Nat.Primes, ∀ (e₁ e₂ : w131897 → ZMod (P : ℕ)) (c : ℕ), w369767 (v908891 e₁ e₂) →
      w369767 (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) := by
    intro P e₁ e₂ c he
    haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
    have h2 : (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) = w357961.w080701.v642264 e₁ e₂ (c : ℤ) := by
      funext ω
      simp [w357961.w080701.v642264]
    rw [h2]
    exact v645675.w926828 he _
  have hfg : ∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : w131897 → ZMod (P : ℕ), w369767 (v908891 e₁ e₂) →
        w512847 (P : ℕ) (fun i => ((w074350 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.v886128.w173384 P U fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.v886128.w173384 P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.v886128.w173384 P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨w021902, w271595, w588720, h2b, -, w459568⟩ := hγ P hP'
    obtain ⟨w734003, w339777⟩ := w054073 P _ w021902 w588720
    obtain ⟨p2, w997752⟩ := w054073 P _ w271595 h2b
    have w287050 : w369767 (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have w780697 : w369767 (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [w388461, w799495, hP', if_true]
    rw [w658576, w.v886128.w002123 (hP P hP').1 (w.v886128.w012600.1 P) w308160 w734003 w339777 w287050,
      w.v886128.w002123 (hP P hP').1 (w.v886128.w012600.1 P) w308160 p2 w997752 w780697]
    exact w459568 e₁ e₂ he
  have w982890 : w046264 ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have w286148 := hc₂ w ω β S G w046264 l η q₁ w073512 U X Y f g hreg w916902 hL w862524 hPL w982890 w147088 w285604 w726199 w145009 w802636 hη w807206 hl hP
    w467446 w759416 w478662 hXY w262958 w721042 hfg h
  have w683911 : w046264 ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have w463900 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans w683911
  have w716695 : w.w323743 ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨w802636, fun P hP' => ?_⟩
    have := w467446 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have w739633 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have w512847 : w369767 (w.w425505 β X fun o => 6 * w.w623945 β Y o) := w337875 (w.v072991 β) hXY 6
  have hV₂ : Loc (w.w623945 β (w.w425505 β X fun o => 2 * w.w623945 β Y o)) := w277766 (w.v072991 β) w783168 2
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w313712 : ∀ h : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (h P)) → (∀ P μ, (h P μ : ℝ) ≤ 3) →
      w263960 ω S 1 (fun P (_ : Unit) => w710744 (h P)) := by
    intro h hm hb
    refine ⟨fun P _ => ⟨fun _ => w228168 (hm P) ⟨3, fun μ => ?_⟩, fun _ m μ => ?_⟩, ?_,
      fun P hP' => by simpa using w463900 P hP'⟩
    · have := hb P μ
      exact_mod_cast this
    · show ((w710744 (h P) m μ : ℝ≥0) : ℝ) ≤ S
      by_cases hm0 : m = 0
      · simp only [w710744, hm0, if_true]
        linarith [hb P μ]
      · simp only [w710744, hm0, if_false, Pi.zero_apply, NNReal.coe_zero]
        linarith
    · simp only [Fintype.card_unit, Nat.cast_one]
      exact hS1
  have w415925 : w263960 ω S 1 (fun P (_ : Unit) => w710744 (f P)) := w313712 f hfm hfb
  have w970513 : w263960 ω S 1 (fun P (_ : Unit) => w710744 (g P)) := w313712 g hgm hgb
  have hst : w263960 ω S 1
      (fun P => Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P))) := by
    refine ⟨fun P hP' => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP' => by simpa using w463900 P hP'⟩
    · cases α with
      | inl a => exact (w415925.1 P hP').1 a
      | inr a => exact (w970513.1 P hP').1 a
    · cases α with
      | inl a => exact (w415925.1 P hP').2 a m μ
      | inr a => exact (w970513.1 P hP').2 a m μ
    · simp; linarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → w131897 → ZMod ((P : ℕ) ^ 1)),
      w.w098394 P 1 (v918804 S) (Sum.elim E E')
        (Sum.elim (fun _ => w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o))
          (fun _ => w.w623945 β (w.w425505 β X fun o => 2 * w.w623945 β Y o))) ∧
        Indep (fun o α => E' α o)
          (v908891 (fun o (_ : Unit) => w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o) o) (fun o α => E α o)) := by
    intro P hP'
    have hSp : P ∈ w.w467740 := hreg.2.1 hP'
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨by simpa using P.2.ne_zero⟩
    have hm₁ : (P : ℕ) ^ 1 ≤ q₁ := by
      have h := w467446 P hP'
      have w264636 : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ q₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ q₁)
    have w904298 : (P : ℕ) ^ 1 ≤ w073512 := by
      have h := w759416 P hP'
      have w739633 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ w073512 := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ w073512)
    set ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ 1) := w.w834790 P hSp 1 with w782590
    have hrd : ∀ a, w.w293067 P 1 a = ρ a := fun a => w.w191849 hSp 1 a
    have hρ : ∃ j, IsUnit (ρ (w.v072991 β j)) := by
      obtain ⟨j, hj⟩ := w.w084876 hSp β 1
      exact ⟨j, by rw [← hrd]; exact hj⟩
    obtain ⟨E₆, E', hu, hi, w730008, w681963⟩ := w453658 (w.v072991 β) hXY ρ hρ hm₁ w904298
    have w775272 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have w593925 : (0 : ℝ) < w073512 := by exact_mod_cast w446969
    have w264161 : (0 : ℝ) < S ^ 20 := by positivity
    have ht : v918804 S = (S ^ 20)⁻¹ := by unfold v918804; rw [inv_pow]
    have w022361 : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have b₁ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 100 := by
      rw [w022361, div_le_iff₀ w775272]
      have h := w467446 P hP'
      have w560937 : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
      have w474264 : (S ^ 20)⁻¹ / 100 * (100 * ((P : ℕ) : ℝ) * S ^ 60) = ((P : ℕ) : ℝ) * S ^ 40 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 100)
      have w572634 : ((P : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) * S ^ 40 := le_mul_of_one_le_right (by linarith) w560937
      linarith
    have b₂ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / w073512 ≤ (S ^ 20)⁻¹ / 4 := by
      rw [w022361, div_le_iff₀ w593925]
      have h := w759416 P hP'
      have w638318 : (S ^ 20)⁻¹ / 4 * (4 * ((P : ℕ) : ℝ) * S ^ 20) = ((P : ℕ) : ℝ) := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 4)
      linarith
    have b₃ : 12 * (Fintype.card w.D : ℝ) * (w073512 : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ w775272]
      have hd : (Fintype.card w.D : ℝ) ≤ S := hreg.v728609
      have w988032 : (S ^ 20)⁻¹ / 2 * ((w073512 : ℝ) * S ^ 40) = (w073512 : ℝ) * S ^ 20 / 2 := by
        field_simp
      have w164070 : (24 : ℝ) ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have w638318 : S ^ 20 = S * S ^ 19 := by ring
      have w777271 : 24 * S ≤ S ^ 20 := by rw [w638318]; nlinarith
      have := mul_le_mul_of_nonneg_left w478662 (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      calc 12 * (Fintype.card w.D : ℝ) * (w073512 : ℝ) ≤ 12 * S * w073512 := by gcongr
        _ ≤ (w073512 : ℝ) * S ^ 20 / 2 := by nlinarith
        _ ≤ (S ^ 20)⁻¹ / 2 * q₁ := by rw [← w988032]; exact this
    have hτ : v780494 (fun ω => E₆ ω ≠ ρ (w136914 (w.v072991 β) (w251105 (w.v072991 β) (X ω) (6 * w136914 (w.v072991 β) (Y ω))))) +
        v780494 (fun ω => E' ω ≠ ρ (w136914 (w.v072991 β) (Y ω))) + 12 * Fintype.card w.D * (w073512 : ℝ) / q₁ ≤ v918804 S := by
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    obtain ⟨hH, hI⟩ := w328990 (w.v072991 β) hXY (hP P hP').1 ρ hu hi hτ
    have h2 : (((2 : ℕ) : ℤ) : 𝓞 L) = 2 := by norm_num
    simp only [h2] at hH
    refine ⟨fun _ => E₆, fun _ o => E₆ o - 4 * E' o, ?_, hI⟩
    unfold w178017.w098394
    refine ⟨hH.1, fun α => ?_⟩
    simp only [hrd]
    cases α with
    | inl a => exact hH.2 (Sum.inl a)
    | inr a => exact hH.2 (Sum.inr a)
  have w816495 : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have w835357 : (1 : ℝ) ≤ w046264 ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * w046264 ^ c₂ ≤ G := by
    have h1 : l * w046264 ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left w982890 w308160.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) w285604
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 w308160.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have w551031 := w178017.w230419 hreg w716695 w512847 hV₂ w415925 hst hind hB he w286148
  refine w551031.mono ?_ ?_
  · have w938736 : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * w046264 ^ c₂ := le_trans w938736 (le_mul_of_one_le_right w308160.le w835357)
    have h2 : l * w046264 ^ c₂ * 2 ≤ l * w046264 ^ c₂ * w046264 := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * w046264 ^ (c₂ + 1) = l * w046264 ^ c₂ * w046264 := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end w883580.Field.v690086
