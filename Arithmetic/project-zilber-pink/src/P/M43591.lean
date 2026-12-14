module
public import P.M77087
public import P.M29798
public import P.M36015
public import P.M99365
public import P.M36564
public import P.M03986
public import P.M16909
public import P.M81759
public import P.M69371

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 w357961.w080701.w063112

set_option maxHeartbeats 800000 in
theorem w178017.w836834 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : w178017) (ω : v052466) (S G L l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    w913560 ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * w891696 η (μ / l)).toNNReal) ∧
      w.v753664 ω S 1 (fun P (_ : Unit) => w710744 (f P)) (fun _ => q₁) (l * L ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := w178017.w174081 c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω S G L l η q₁ _ U hreg hL w862524 hPL hLc w147088 w285604 w726199 w145009 w802636 hη w807206 w794970 hl hP w467446 w262958 w721042 w819670 h
  have w088852 : (100 : ℝ) ≤ S := hreg.1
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
  obtain ⟨X, hX, -⟩ := w264918 (ZMod q₁) (Z := fun _ : w131897 => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨Y, hY, hYX⟩ := w264918 (ZMod w073512) hX.1
  have hXY : w369767 (v908891 X Y) := w250976.2 ⟨hX, hY, hYX.symm⟩
  have w736504 : ∀ P ∈ ω.S, ∃ w258151 γ₂ : ℝ → ℝ≥0, Measurable w258151 ∧ Measurable γ₂ ∧ (∀ μ, (w258151 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), w258151 μ - w080701.v384309 η l = w080701.v034202 η l μ) ∧
      ∀ e₁ e₂ : w131897 → ZMod (P : ℕ), w369767 (v908891 e₁ e₂) →
        w512847 (P : ℕ) (fun i => ((w074350 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.w173384 P U fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.w558781 P w258151 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.w558781 P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.w619619 (hP P hP').1 (w.w012600.1 P) hη w807206 hl (hP P hP').2 w262958 w721042 w819670
  choose! w258151 γ₂ hγ using w736504
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => v036057 (P : ℕ) (w258151 P) μ / l.toNNReal) else 0
    with w388461
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => v036057 (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with w799495
  have w986558 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (v036057 (P : ℕ) γ) := by
    intro P γ w418518
    unfold v036057
    rw [w.w012600.1 P]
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
    exact w337386 (w.w012600.1 P) hη w807206 hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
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
                 (fun v => l.toNNReal • w.w173384 P U fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.w173384 P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.w173384 P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨w021902, w271595, w588720, h2b, -, w459568⟩ := hγ P hP'
    obtain ⟨w734003, w339777⟩ := w054073 P _ w021902 w588720
    obtain ⟨p2, w997752⟩ := w054073 P _ w271595 h2b
    have w287050 : w369767 (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have w780697 : w369767 (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [w388461, w799495, hP', if_true]
    rw [w658576, w.w002123 (hP P hP').1 (w.w012600.1 P) w308160 w734003 w339777 w287050,
      w.w002123 (hP P hP').1 (w.w012600.1 P) w308160 p2 w997752 w780697]
    exact w459568 e₁ e₂ he
  have w982890 : L ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have w286148 := hc₂ w ω S G L l η q₁ w073512 U X Y f g hreg hL w862524 hPL w982890 w147088 w285604 w726199 w145009 w802636 hη w807206 hl hP w467446
    w759416 w478662 hXY w262958 w721042 hfg h
  have w683911 : L ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have w463900 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans w683911
  have w716695 : w323743 ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨w802636, fun P hP' => ?_⟩
    have := w467446 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have w739633 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  obtain ⟨hX', hY', w157515⟩ := w250976.1 hXY
  have w512847 : w369767 (v156606 X fun ω => 6 * w136914 Y ω) := by
    have h1 := (Indep.w381272 hX' w157515 fun y : ZMod w073512 => Equiv.addRight (((6 * ((y.val : ℕ) : ℤ) : ℤ)) : ZMod q₁)).1
    have e1 : (fun ω => (Equiv.addRight (((6 * (((Y ω).val : ℕ) : ℤ) : ℤ)) : ZMod q₁)) (X ω)) =
        v156606 X fun ω => 6 * w136914 Y ω := by
      funext ω
      simp [v156606, w136914]
    rw [e1] at h1
    exact h1
  have hV₂ : Loc (w136914 (v156606 X fun ω => 2 * w136914 Y ω)) :=
    hXY.1.w966344 fun ω ω' e => by
      simp only [v908891, Prod.mk.injEq] at e
      simp [v156606, w136914, e.1, e.2]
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
      w098394 (v918804 S) (Sum.elim E E')
        (Sum.elim (fun _ => w136914 (v156606 X fun ω => 6 * w136914 Y ω)) (fun _ => w136914 (v156606 X fun ω => 2 * w136914 Y ω))) ∧
        Indep (fun o α => E' α o) (v908891 (fun o (_ : Unit) => w136914 (v156606 X fun ω => 6 * w136914 Y ω) o) (fun o α => E α o)) := by
    intro P hP'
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
    obtain ⟨E₆, E'', hu, hi, w730008, he''⟩ := w316524 hXY ((P : ℕ) ^ 1) hm₁ w904298
    obtain ⟨w680263, hu'', -⟩ := w250976.1 hu
    have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
      rw [pow_one]
      have h7 := (hP P hP').1
      have hnd : ¬ (P : ℕ) ∣ 4 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd)
    set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with w657862
    let e : ℤ × ZMod ((P : ℕ) ^ 1) → ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) := fun w =>
      { toFun := fun b => w.2 - (u : ZMod ((P : ℕ) ^ 1)) * b
        invFun := fun c => ((u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) * (w.2 - c)
        left_inv := fun b => by simp
        right_inv := fun c => by simp }
    have w800729 := Indep.w381272 hu'' hi e
    set E₂ : w131897 → ZMod ((P : ℕ) ^ 1) := fun ω => E₆ ω - (u : ZMod ((P : ℕ) ^ 1)) * E'' ω with w463963
    have w430599 : w369767 E₂ := w800729.1
    have w395875 : Indep E₂ (v908891 (w136914 (v156606 X fun ω => 6 * w136914 Y ω)) E₆) := w800729.2
    have hi₂ : Indep E₆ E₂ := (w395875.mono (w656511 _) (w240671 _ _)).symm
    have hp : w369767 (v908891 E₆ E₂) := w250976.2 ⟨w680263, w430599, hi₂⟩
    let w105579 : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
      { toFun := fun p => Sum.elim (fun _ => p.1) (fun _ => p.2)
        invFun := fun f => (f (Sum.inl ()), f (Sum.inr ()))
        left_inv := fun p => rfl
        right_inv := fun f => by funext x; cases x <;> rfl }
    have w315701 : w369767 (fun o (α : Unit ⊕ Unit) => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) => E₂) α o) := by
      have := w523873 hp w105579
      convert this using 2 with o
      funext α
      cases α <;> rfl
    have w775272 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have w593925 : (0 : ℝ) < w073512 := by exact_mod_cast w446969
    have w264161 : (0 : ℝ) < S ^ 20 := by positivity
    have ht : v918804 S = (S ^ 20)⁻¹ := by unfold v918804; rw [inv_pow]
    have w022361 : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P hP').1; omega : 1 ≤ (P : ℕ))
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
    have b₃ : 12 * (w073512 : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ w775272]
      have w988032 : (S ^ 20)⁻¹ / 2 * ((w073512 : ℝ) * S ^ 40) = (w073512 : ℝ) * S ^ 20 / 2 := by
        field_simp
      have := mul_le_mul_of_nonneg_left w478662 (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      have w777271 : (24 : ℝ) ≤ S ^ 20 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      nlinarith
    have w896076 : v780494 (fun o => E₆ o ≠ w398963 ((P : ℕ) ^ 1) (w136914 (v156606 X fun ω => 6 * w136914 Y ω)) o) ≤ v918804 S := by
      rw [ht]
      have : (S ^ 20)⁻¹ / 100 ≤ (S ^ 20)⁻¹ := by
        have : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
        linarith
      linarith
    have w153590 : v780494 (fun o => E₂ o ≠ w398963 ((P : ℕ) ^ 1) (w136914 (v156606 X fun ω => 2 * w136914 Y ω)) o) ≤ v918804 S := by
      have w667311 := w956275 (E₆ := E₆) (E' := E'') hXY 2 (by norm_num)
      have w265392 : (u : ZMod ((P : ℕ) ^ 1)) = ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) := by
        rw [w657862, ZMod.coe_unitOfCoprime]
      have w445428 : E₂ = fun ω => E₆ ω - ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) * E'' ω := by
        rw [w463963, w265392]
      have w365726 : (v156606 X fun ω => 2 * w136914 Y ω) = v156606 X fun ω => ((2 : ℕ) : ℤ) * w136914 Y ω := by
        simp
      rw [w445428, w365726]
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    refine ⟨fun _ => E₆, fun _ => E₂, ⟨w315701, fun α => ?_⟩, ?_⟩
    · cases α with
      | inl _ => exact w896076
      | inr _ => exact w153590
    · refine w395875.mono ?_ ?_
      · intro o o' h
        funext α
        exact h
      · intro o o' h
        simp only [v908891, Prod.mk.injEq] at h ⊢
        exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩
  have w816495 : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have w835357 : (1 : ℝ) ≤ L ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * L ^ c₂ ≤ G := by
    have h1 : l * L ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left w982890 w308160.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) w285604
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 w308160.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have w551031 := w178017.w230419 hreg w716695 w512847 hV₂ w415925 hst hind hB he w286148
  refine w551031.mono' ?_ ?_
  · have w938736 : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * L ^ c₂ := le_trans w938736 (le_mul_of_one_le_right w308160.le w835357)
    have h2 : l * L ^ c₂ * 2 ≤ l * L ^ c₂ * L := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * L ^ (c₂ + 1) = l * L ^ c₂ * L := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end w883580
