module

public import P.M67794
public import P.M27961
public import P.M89895
public import P.M25329
public import P.M57989
public import P.M73545
public import P.M21420
public import P.M37913
public import P.M08619
public import P.M12788
public import P.M43166
public import P.M42796
public import P.M32419
public import P.M55214
public import P.M03106
public import P.M63118
public import P.M31605

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem w415031 (w₀ : w178017 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : w178017 L, w.tov166225 = w₀.tov166225 →
    ∀ {ω : v052466} {S G : ℝ}, w.w913560 ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, w875043 ω n k f β₀ h η →
    ∀ {q₁ q₂ m : ℕ} [NeZero q₁] [NeZero q₂], q₂ = q₁ * m → C ^ r * S ^ 30 ≤ m → w524132 ω S n q₁ →
    w.w323743 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₁) →
    w.w323743 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    w263960 ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • w599257 (n := k) f h η r h ν.1.1 ν.1.2) →
    ∀ {R B e δ : ℝ}, R ≤ S ^ 6 → B + S ^ 40 ≤ G → 0 ≤ e → e ≤ 1 → δ ≤ S⁻¹ ^ 10 →
    ∀ τ : L ≃ₐ[ℚ] L,
    w623087 w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • w599257 (n := k) f h η r h β i) (fun P _ => w.w293067 P n (τ • ϖ)) R B e δ →
    w996518 w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • w599257 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁) (B + S ^ 40) (e + 1 / S) := by
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨C₁, hC₁, hfr⟩ := w435966.w911203 w₀ ϖ
  obtain ⟨C₂, hC₂, w916552⟩ := w435966.w209726 ϖ hconj
  refine ⟨max (max C₁ C₂) 8, by positivity, ?_⟩
  intro w hw ω S G hreg w528673 n N k M r f h η c₀ hc₀ w351714 hcard w518737 β₀ w054873 q₁ q₂ m _ _ hq hm w619423 w716695 w029252
    hst R B e δ hR w489823 he0 he1 hδ τ w752278
  subst hq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have w114572 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have w462571 : ∀ a b : ℕ, a ≤ b → S⁻¹ ^ b ≤ S⁻¹ ^ a := fun a b hab =>
    pow_le_pow_of_le_one w114572 (by linarith) hab
  have w729437 : ∀ a : ℕ, S * S⁻¹ ^ (a + 1) = S⁻¹ ^ a := fun a => by
    rw [pow_succ, mul_comm (S⁻¹ ^ a), ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hω : w.w231743 ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.v728609
  have w900837 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have w165528 : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have e1 : Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) =
        Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod]; ring
    rw [e1]; exact hcard
  have w220706 : (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) ≤ S := by
    refine le_trans ?_ w165528
    rw [Fintype.card_prod (Fin (r + 1) × (Fin N × Fin k × Fin M))]
    exact_mod_cast Nat.le_mul_of_pos_right _ w900837
  set C := max (max C₁ C₂) 8 with w517777
  have w821773 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have w221389 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have w067852 : (8 : ℝ) ≤ C := le_max_right _ _
  have w050874 : (1 : ℝ) ≤ C ^ r := one_le_pow₀ (by linarith)
  have w906346 : C ^ r * S ^ 30 ≤ (m : ℝ) := hm
  have w938736 : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  haveI : NeZero m := ⟨by intro h0; rw [h0] at hm1; norm_num at hm1⟩
  have hrS : ∀ _ : (Fin N × Fin k × Fin M), ((r : ℝ) + 1) ≤ S := by
    intro w568087
    have hf := (w029252 (w568087, 0)).1
    have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
      have : Nonempty w.D := (w.v072991 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have w094685 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
    have w125084 : (m : ℝ) ≤ ((q₁ * m : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_left (by positivity) w094685
    have w142431 : Real.log m ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_le_log (by linarith) w125084
    have w823810 : 0 ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have w702144 : Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := le_trans (le_mul_of_one_le_left w823810 hD1) hf
    have w554366 : (8 : ℝ) ^ r ≤ m := by
      have h1 : (8 : ℝ) ^ r ≤ C ^ r := pow_le_pow_left₀ (by norm_num) w067852 r
      exact h1.trans (le_trans (le_mul_of_one_le_right (by positivity) w938736) w906346)
    have w496657 : (r : ℝ) * Real.log 8 ≤ Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) w554366
    have w376869 : (2 : ℝ) < Real.log 8 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he := Real.exp_one_lt_d9
      have he0 := Real.exp_pos 1
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have w492960 : (r : ℝ) * 2 ≤ (r : ℝ) * Real.log 8 := mul_le_mul_of_nonneg_left w376869.le hr0
    linarith
  obtain ⟨X₀, T, w760178, J, -, -, hU, -, w561386, hoff⟩ :=
    w712692 (r := r) (ν := (Fin N × Fin k × Fin M)) (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → w778835 w.D m) (Γ := w778835 w.D q₁) ∅
  set a'' : Nat.Primes → (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ x => c₀ • w599257 (n := k) f h η r h x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1) with ha''
  have w006590 : w263960 ω S n a'' := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, w165528, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2)
    · exact (hst.1 P hP).2 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2) j μ
  have hXs : w369767 fun o (y : (Fin N × Fin k × Fin M) × Fin (r + 1)) => X₀ (y.2, y.1) o :=
    w369767.v182645 (E := fun x o => X₀ x o) hU.v206528 (i := fun y : (Fin N × Fin k × Fin M) × Fin (r + 1) => (y.2, y.1))
      (fun y y' w315725 => by
        simp only [Prod.mk.injEq] at w315725
        exact Prod.ext w315725.2 w315725.1)
  have w037698 : w263960 ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • w599257 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)) := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, hcard, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2)
    · exact (hst.1 P hP).2 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2) j μ
  refine w435966.w220493 (X := fun y => X₀ (y.2, y.1)) w037698 hω hXs ?_
  let eqv : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) ≃ ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodComm _ _).prodCongr (Equiv.refl _)
  suffices w137697 : w.w463243 ω S n a'' (w620349 w X₀) (B + S ^ 40) (e + 1 / S) by
    exact w178017.w463243.v182645 w006590 w137697 eqv
  obtain ⟨Z, c, w336062, w780521⟩ := hfr w hw X₀ T hU
  obtain ⟨y, hy, w005232⟩ := w752278 Z (by convert w336062)
  have hH : H (v908891 (fun o x => X₀ x o) T) ≤ S ^ 2 := by
    have w190203 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have hm0 : (0 : ℝ) < m := by linarith
    have hqm : (1 : ℝ) ≤ (q₁ : ℝ) * m := by
      have w094685 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
      nlinarith
    have hcd : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M) → w778835 w.D q₁) ×
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → w778835 w.D m)) : ℝ) =
        (((q₁ : ℝ) * m) ^ Fintype.card w.D) ^ Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) := by
      simp only [Fintype.card_prod, Fintype.card_fun, w.w024311]
      push_cast
      rw [mul_pow, mul_pow]
    rw [w369767.H hU, hcd, Real.log_pow, Real.log_pow]
    rcases Nat.eq_zero_or_pos (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M))) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · obtain ⟨x₀⟩ : Nonempty (Fin (r + 1) × (Fin N × Fin k × Fin M)) := Fintype.card_pos_iff.1 hpos
      have hf : (Fintype.card w.D : ℝ) * Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := (w029252 (x₀.2, 0)).1
      rw [Nat.cast_mul] at hf
      have w308160 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hqm)
      calc (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) *
            ((Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m)) ≤ S * S := mul_le_mul w220706 hf w308160 hS0.le
        _ = S ^ 2 := by ring
  have w051453 : ∀ P : Nat.Primes, ∃ F : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      P ∈ ω.S →
      w.w356504 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.w623945 1 (X₀ x)) ∧
      Indep (fun o i => F i o) T ∧
      ∀ (A : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, w849085 n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ w357961.w560388.v383305 (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (Fin (r + 1) × (Fin N × Fin k × Fin M) → w778835 w.D m) →
          ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') →
        dist (w444045 (w.A.res P) w760178 ϱ (w.v886128.v896483 P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o)))
          (w.v886128.v896483 P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
    intro P
    by_cases hP : P ∈ ω.S
    · haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨F, Q, hF, w133356, w237077⟩ := w144010 w (hω hP) (ω.w899016 P hP) (n := n) (r := r) (ν := (Fin N × Fin k × Fin M))
        (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → w778835 w.D m) (S := S) hS (q₁ := q₁) (w619423 P hP) w165528 X₀ (T := T) hU hH w760178 w561386 hoff
      refine ⟨F, fun _ => ⟨hF, ?_, fun A hA ϱ w041845 w671926 u φ hφ => ?_⟩⟩
      · exact w133356.v255836.mono (w063112.w918754 _ _) (w063112.w656511 T)
      · exact w237077 A hA ϱ w041845 w671926 u (fun i t Y _ => φ i t Y)
          (fun i t Y Y' _ _ hY _ => hφ i t Y Y' hY)
    · exact ⟨fun _ _ => 0, fun h => absurd h hP⟩
  choose F hF using w051453
  have hε₁ : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ S⁻¹ ^ 30 := by
    intro P hP
    have hb := w619423 P hP
    have w773064 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have w190203 : (0 : ℝ) < q₁ := lt_of_lt_of_le (by positivity) hb
    rw [div_le_iff₀ w190203]
    push_cast
    have h31 : S ^ 31 ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
    have hs : S⁻¹ ^ 30 * S ^ 31 = S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := by gcongr
      _ = S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) := by
          rw [show S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) = (S⁻¹ ^ 30 * S ^ 31) * ((P : ℕ) : ℝ) ^ n by ring, hs]
      _ ≤ S⁻¹ ^ 30 * q₁ := by
          gcongr
          exact (mul_le_mul_of_nonneg_left h31 w773064.le).trans hb
  have hε₂ : 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r / m ≤ 4 * S⁻¹ ^ 28 := by
    have hm0 : (0 : ℝ) < m := by linarith
    rw [div_le_iff₀ hm0]
    have w281544 : C₁ ^ r ≤ C ^ r := pow_le_pow_left₀ (by linarith) w821773 r
    have hs : S⁻¹ ^ 28 * S ^ 30 = S * S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r
        ≤ 4 * (S * S) * C ^ r := by gcongr
      _ = 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) := by
          rw [show 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) = 4 * (S⁻¹ ^ 28 * S ^ 30) * C ^ r by ring, hs]
      _ ≤ 4 * S⁻¹ ^ 28 * m := by gcongr
  have w515585 : ∀ P ∈ ω.S, w.w356504 P n (w883580.v918804 S)
      (fun y o => w047857.w786356 (-w.w293067 P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.w293067 P n (y.2 • ((q₁ : 𝓞 L) * w136914 (w.v072991 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      (fun ν => w.w623945 1 (Z ν)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have w203289 : w369767 (fun o i => F P i o) := by convert (hF P hP).1.1
    have w601808 := w250976.2 ⟨w203289, hU.snd, (hF P hP).2.1⟩
    have h1 := w435966.w652448 w (hω hP) ϖ X₀ T Z c w780521 (F P) (hF P hP).1 w601808
    refine ⟨h1.1, fun α τ' => (h1.2 α τ').trans ?_⟩
    have hr : ((r : ℝ) + 1) ≤ S := hrS α.1
    have e1 := hε₁ P hP
    have e2 : ((r : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁) ≤ S⁻¹ ^ 29 := by
      rw [← w729437 29]
      exact mul_le_mul hr e1 (by positivity) hS0.le
    have w694113 : S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 * (1 / 100) := by
      rw [show (28 : ℕ) = 20 + 8 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_left ((w462571 1 8 (by norm_num)).trans (by rw [pow_one]; exact hinv))
        (by positivity)
    have w033666 : S⁻¹ ^ 29 ≤ S⁻¹ ^ 28 := w462571 28 29 (by norm_num)
    have w574061 := hε₂
    refine le_trans (add_le_add w574061 e2) ?_
    have w727708 : (0 : ℝ) ≤ S⁻¹ ^ 20 := by positivity
    unfold w883580.v918804
    linarith
  obtain ⟨w465394, w076856⟩ : ∃ w465394 : ∀ P : Nat.Primes, ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 →
      ZMod ((P : ℕ) ^ n), ∀ P, w465394 P = fun y o => w047857.w786356 (-w.w293067 P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.w293067 P n (y.2 • ((q₁ : 𝓞 L) * w136914 (w.v072991 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2 := ⟨_, fun _ => rfl⟩
  have hc0 := w005232 w465394 (fun P hP => by rw [w076856 P]; exact w515585 P hP)
  have w167635 : ∀ P ∈ ω.S, ∃ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) →
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → w778835 w.D m) →
        ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      w855193 w P n (fun β i => c₀ • w599257 (n := k) f h η r h β i) (fun _ => w.w293067 P n (τ • ϖ)) (w465394 P) =
        w.v886128.v896483 P n (a'' P) (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have w203289 : w369767 (fun o i => F P i o) := by convert (hF P hP).1.1
    have w601808 := w250976.2 ⟨w203289, hU.snd, (hF P hP).2.1⟩
    rw [w076856 P]
    exact w435966.w877538 w (ω.w899016 P hP) (fun β i => c₀ • w599257 (n := k) f h η r h β i)
      (fun κ i => (hst.1 P hP).1 ((κ, i), τ)) (fun κ => w435966.w208742 w054873 c₀ r κ P)
      (fun τ' => w.w293067 P n (τ' • ϖ)) τ
      (fun τ' w713276 => w916552 w P (hω hP) (w221389.trans (w528673 P hP)) n τ τ' (Ne.symm w713276)) (F P) T
      (fun y t => w.w293067 P n (y.2 • ((q₁ : 𝓞 L) * w136914 (w.v072991 1) (t y.1) - ((q₁ * m : ℕ) : 𝓞 L) * c t y.1))) w601808
  have w754179 : S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 * (1 / 100) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have w206190 := w462571 10 11 (by norm_num)
  have w004267 : (0 : ℝ) ≤ S⁻¹ ^ 9 := by positivity
  have h12 := w462571 10 12 (by norm_num)
  have w599647 := w462571 2 9 (by norm_num)
  have w033741 : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0.le]
  have w259586 : (0 : ℝ) ≤ S ^ 40 := by positivity
  have w940425 : S ^ 6 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  obtain ⟨y₂, hy₂, hc₂⟩ : ∃ y₂ : w.W.M.F, w.IsRat y₂ (S ^ 7) (B + S ^ 40) ∧
      w728443 w ω y₂ (fun P => w.v886128.v896483 P n (a'' P) (F P)) e (S⁻¹ ^ 9) := by
    rcases isEmpty_or_nonempty (Fin N × Fin k × Fin M) with hν | ⟨⟨w568087⟩⟩
    · refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono (hR.trans w940425), hy.ht.trans (le_add_of_nonneg_right w259586)⟩,
        w797082.w571700 (η := 0) hc0 (fun P hP => ?_) le_rfl (by linarith)⟩
      obtain ⟨u, φ, -, heq⟩ := w167635 P hP
      have hfe : (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) = F P :=
        funext fun x => isEmptyElim x.1.2
      dsimp only
      rw [heq, hfe]
      exact (dist_self _).le
    · have hr1 : ((r : ℝ) + 1) ≤ S := hrS w568087
      have w229375 : ∀ j, w225675 ((w760178 j).top w.W) ^ 2 ≤ S ^ 2 := fun j =>
        w087973.w583414 w X₀ T hU hH (w760178 j) j (w561386 j)
      have w421561 : ∀ b ∈ (List.finRange (r + 1)).map (fun j => (w760178 j, S.toNNReal)),
          w225675 (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S := by
        intro b hb
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
        exact ⟨w229375 j, w033741⟩
      have hlen : (((List.finRange (r + 1)).map fun j => (w760178 j, S.toNNReal)).length : ℝ) = (r : ℝ) + 1 := by
        simp
      have h31 : ((r : ℝ) + 1) * S ^ 30 ≤ S ^ 40 :=
        calc ((r : ℝ) + 1) * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 31 := by ring
          _ ≤ S ^ 40 := pow_le_pow_right₀ hS1 (by norm_num)
      have h5 : ((r : ℝ) + 1) * S ^ 4 ≤ S ^ 5 :=
        calc ((r : ℝ) + 1) * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 5 := by ring
      have w022138 : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have w296535 : S ^ 6 + S ^ 6 ≤ S ^ 7 := by
        have : S ^ 7 = S * S ^ 6 := by ring
        have w911673 : 0 ≤ S ^ 6 := by positivity
        have h2 : 2 * S ^ 6 ≤ S * S ^ 6 := mul_le_mul_of_nonneg_right (by linarith) w911673
        linarith
      obtain ⟨y', hy', hc'⟩ := w728443.w270365 hreg hy hR (by linarith) hc0
        ((List.finRange (r + 1)).map fun j => (w760178 j, S.toNNReal)) (by rw [hlen]; exact hr1) w421561
        (by rw [hlen]; linarith)
      have h13 : S ^ (-13 : ℝ) = S⁻¹ ^ 13 := by
        rw [Real.rpow_neg hS0.le, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      have w671926 : ∀ P ∈ ω.S, ∀ i, ∀ μ ∈ w357961.w560388.v383305 (P : ℕ), a'' P i 0 μ ≤ S.toNNReal :=
        fun P hP i μ _ => by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0.le]
          exact (w006590.1 P hP).2 i 0 μ
      have w237077 : ∀ P ∈ ω.S, dist (((List.finRange (r + 1)).map fun j => (w760178 j, S.toNNReal)).foldr
            (fun b z => w920300.v493898.v815277 (w.A.res P) b.1 b.2 z)
            (w855193 w P n (fun β i => c₀ • w599257 (n := k) f h η r h β i) (fun _ => w.w293067 P n (τ • ϖ)) (w465394 P)))
          (w.v886128.v896483 P n (a'' P) (F P)) ≤ 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 := by
        intro P hP
        obtain ⟨u, φ, hφ, heq⟩ := w167635 P hP
        rw [heq]
        have h1 := (hF P hP).2.2 (a'' P) (fun i => (w006590.1 P hP).1 i) S.toNNReal w033741 (w671926 P hP) u φ hφ
        have h2 : ∀ z, ((List.finRange (r + 1)).map fun j => (w760178 j, S.toNNReal)).foldr
            (fun b z => w920300.v493898.v815277 (w.A.res P) b.1 b.2 z) z = w444045 (w.A.res P) w760178 S.toNNReal z := by
          intro z
          simp only [w444045, List.foldl_reverse, List.foldr_map]
        have h3 := h2 (w.v886128.v896483 P n (a'' P) fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o)
        refine (le_of_eq (congrArg (fun z => dist z (w.v886128.v896483 P n (a'' P) (F P))) h3)).trans ?_
        refine h1.trans (le_of_eq ?_)
        rw [h13]
      have w940158 : 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 ≤ 6 * S⁻¹ ^ 12 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 13 by positivity)
        rw [w729437 12] at this
        linarith
      have w872473 : ((r : ℝ) + 1) * S⁻¹ ^ 12 ≤ S⁻¹ ^ 11 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 12 by positivity)
        rw [w729437 11] at this
        exact this
      have w622724 : w.IsRat y' (S ^ 7) (B + S ^ 40) := ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩
      · refine ⟨y', w622724, w797082.w571700 hc' w237077 (by positivity) ?_⟩
        rw [hlen]; linarith
      · rw [hlen]; linarith
      · rw [hlen]; linarith
  obtain ⟨g, hg0, w112245, hm⟩ := hc₂
  have hε : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ w883580.v918804 S := fun P hP => by
    unfold w883580.v918804; exact (hε₁ P hP).trans (w462571 20 30 (by norm_num))
  have w820612 : ∀ α, Loc (w620349 w X₀ α) := fun α => (hU.v206528).1.w966344 (fun o o' w882716 => by
    have h' : X₀ α.1 o = X₀ α.1 o' := congrFun w882716 α.1
    simp only [w620349, w178017.w623945, h'])
  have w756927 : ∀ P ∈ ω.S, ∃ E : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w098394 P n (w883580.v918804 S) E (w620349 w X₀) := fun P hP =>
    ⟨F P, by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans (hε P hP)⟩
  have w370334 : ∀ P ∈ ω.S, w.w098394 P n (4 * w883580.v918804 S) (F P) (w620349 w X₀) := fun P hP =>
    ⟨by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans ((hε P hP).trans (by unfold w883580.v918804; linarith [show (0 : ℝ) ≤ S⁻¹ ^ 20 by positivity]))⟩
  exact w.w890109 hreg ⟨w820612, w006590.2.1, fun P hP => ⟨(w006590.1 P hP).1, (w006590.1 P hP).2, w006590.2.2 P hP, w756927 P hP⟩⟩ hy₂ le_rfl F w370334 hg0 (by linarith) w112245
    (v052466.w953472.mono (ω := ω) hm le_rfl fun P _ hd => hd.trans (by linarith))

end w920300.v493898
