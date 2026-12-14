module
public import P.M70160
public import P.M93457
public import P.M88665
public import P.M85277
public import P.M43166
public import P.M23749
public import P.M83547
public import P.M73993
public import P.M55214
public import P.M87564
public import P.M42796
public import P.M32419
public import P.M46585
public import P.M21826
public import P.M51302
public import P.M31879

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field


set_option maxHeartbeats 800000 in
theorem w239302 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 l B e : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (f : ℝ → ℝ≥0),
    w.w913560 ω S G → w.w809109 ≤ w046264 → 2 ≤ w046264 → w046264 ^ c ≤ S → Real.log S ≤ w046264 → (∀ P ∈ ω.S, Real.log P ≤ w046264) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ w046264 ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * w046264 → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → e ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => f μ / l.toNNReal) β (fun _ => q₀) B e →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => w734125 k f μ / l.toNNReal) β (fun _ => q)
      (B + Real.log (Nat.sqrt q) * (2 * (∫ μ, (w734125 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * w046264 ^ c)
      (e + 10 / S) := by
  obtain ⟨w333408, hW⟩ := w893449 L
  refine ⟨w333408 + 1, ?_⟩
  intro w ω β S G w046264 l B e k b q q₀ _ _ f hreg w916902 hL2 hLc w702144 w011886 w917660 w667311 hfm hfl hfμ w596599 hPl w809222 w394241 w523364
    w657298 hbq w142431 hB he hq₀ w070144 L' hL'
  set a₀ : ℝ → ℝ≥0 := fun μ => f μ / l.toNNReal with ha₀
  set a₁ : ℝ → ℝ≥0 := fun μ => w734125 k f μ / l.toNNReal with ha₁
  set a₂ : ℝ → ℝ≥0 := fun μ => (f μ - w734125 k f μ) / l.toNNReal with ha₂
  set Q : ℕ := Nat.sqrt q with hQ
  have hS : 100 ≤ S := hreg.1.1
  have hω : w.w231743 ω := hreg.2.1
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  haveI : Nonempty w.D := Fintype.card_pos_iff.1 w.v598649
  have w110546 : 1 ≤ d := by
    have := w.v598649
    rw [hd]
    exact_mod_cast this
  have w951789 : d ≤ w.w809109 := w.w284840
  have w147088 : w046264 ≤ S := le_trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero w333408)) hLc
  have w317364 : d ≤ S := by linarith
  have w713276 : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.w654244
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := w713276
  have w239942 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) w917660
  have hb2 : 2 ≤ b := by
    have h1 := w523364 P₀ hP₀
    have h2 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have h7 : (7 : ℝ) ≤ P₀ := by
      have h1 := hPl P₀ hP₀
      have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
        calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
          _ ≤ (S ^ 60) ^ 2 := by gcongr
          _ ≤ l ^ 2 := by gcongr
      have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
      linarith
    have h3 : (2 : ℝ) ≤ b := by nlinarith
    exact_mod_cast h3
  have w094685 : 1 ≤ q := le_trans (Nat.one_le_pow _ _ (by omega)) hbq
  have w455764 : 2 ≤ b ∧ 1 ≤ q / Nat.sqrt q := by
    refine ⟨hb2, ?_⟩
    exact Nat.div_pos (Nat.sqrt_le_self q) (Nat.sqrt_pos.2 (by omega))
  haveI : NeZero (q / Nat.sqrt q) := ⟨by have := w455764.2; omega⟩
  have w134757 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := hPl P hP
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    exact_mod_cast (by linarith : (7 : ℝ) ≤ P)
  have w045795 : Measurable a₀ := hfm.div_const _
  have w540988 : ∀ μ, a₀ μ ≤ 1 := fun μ =>
    div_le_one_of_le₀ ((Real.le_toNNReal_iff_coe_le (by linarith)).2 (hfl μ)) bot_le
  set w763331 : w131897 → w778835 w.D q := L' ()
  have w262360 : w369767 w763331 := w523873 hL' (Equiv.funUnique Unit (w778835 w.D q))
  obtain ⟨X, Y, hXY, hm⟩ := w739627 (w.v072991 β) (k := k) (q₀ := q₀) (q' := q / Nat.sqrt q) w455764.1 hbq
    hq₀ rfl w262360
  have w815779 : w369767 fun o (_ : Unit) => X o := w523873 (w812984 hXY) (Equiv.funUnique Unit (w778835 w.D q₀)).symm
  have w674471 := w070144 (fun _ => X) w815779
  obtain ⟨y, f₀, hy, hf₀, w565609, w530002⟩ : ∃ (y : w.W.M.F) (f₀ : Nat.Primes → ℝ), w.IsRat y (100 * w046264 ^ 2) B ∧
      (∀ P, 0 ≤ f₀ P) ∧ ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : w131897 → ZMod ((P : ℕ) ^ 1), w.w625872 P 1 (v918804 S) E (w.w623945 β X) →
        dist (w.v040221 P y) (w.v886128.w173384 P a₀ (w117678 (P : ℕ) 0 ∘ E)) ≤ f₀ P := by
    have w055818 : w263960 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 a₀) := by
      refine ⟨fun P _ => ⟨fun _ => w228168 w045795 ⟨1, w540988⟩, fun _ m μ => ?_⟩, ?_, fun P hP => ?_⟩
      · by_cases hm0 : m = 0
        · simp only [w710744, hm0, if_true]
          have h1 : (a₀ μ : ℝ) ≤ 1 := by exact_mod_cast w540988 μ
          linarith
        · simp only [w710744, hm0, if_false]
          simp; linarith
      · simp; linarith
      · have := w011886 P hP
        simp only [Nat.cast_one, one_mul]
        linarith
    have w287464 : w.w323743 ω S 1 (fun (_ : Unit) => q₀) := by
      have w940513 : b ≤ q₀ := by
        rw [hq₀]
        exact Nat.le_mul_of_pos_left b (Nat.sqrt_pos.2 (by omega))
      have w598480 : q₀ ≤ q * q := by
        rw [hq₀]
        exact Nat.mul_le_mul (Nat.sqrt_le_self q) (le_trans (Nat.le_self_pow (by norm_num) b) hbq)
      intro _
      refine ⟨?_, fun P hP => ?_⟩
      · have w190203 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
        have h1 : Real.log q₀ ≤ Real.log   ((q : ℝ) * q) :=
          Real.log_le_log w190203 (by exact_mod_cast w598480)
        rw [Real.log_mul (by positivity)   (by positivity)] at h1
        have h0 : 0 ≤ Real.log q₀ := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₀))
        have h2 : Real.log q₀ ≤ 2 * S ^    (1 / 4 : ℝ) := by linarith
        have h3 := w761636.w173321         hS (le_trans w110546 w951789) hreg.2.2
        have h4 : d * Real.log q₀ ≤ w.w809109 * (2 * S ^ (1 / 4 : ℝ)) :=
          mul_le_mul w951789 h2 h0 (by linarith)
        rw [← hd]
        linarith
      · have h1 := w523364 P hP
        have h2 : (b : ℝ) ≤ q₀ := by exact_mod_cast w940513
        have h3 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : (0 : ℝ) ≤ P := by positivity
        simp only [pow_one]
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have w404670 := w990789 w (β := β) (by linarith) hω w055818 w287464 w815779
    have w005232 := w178017.w463243.v311397 hreg w404670 (le_trans he (le_trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by norm_num))) w674471 (ν := Real.sqrt w046264)
      (Real.one_le_sqrt.2 (by linarith))
      ((Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 1 ≤ 4)]⟩)
      (fun P hP E hE => by
        rw [w883580.w178017.w343307]
        have w076856 : w369767 (E ()) := w523873 hE (Equiv.funUnique Unit _)
        rw [w.v886128.w782223 (w134757 P hP) w045795 ⟨1, w540988⟩ w076856]
        exact le_trans (w.w107396 P w045795 w540988 (w368836.w143573 w076856 Nat.one_pos))
          (Real.sqrt_le_sqrt (w011886 P hP)))
    obtain ⟨y, f₀, hy, hf₀, w565609, w530002⟩ := w005232.mono (w944858.w374996 hS hL2 w702144) le_rfl le_rfl
    refine ⟨y, f₀, hy, hf₀, w565609, fun P hP E hE => ?_⟩
    have h := w530002 P hP (fun _ => E) (w559891 hE)
    rw [w883580.w178017.w343307] at h
    dsimp only at h
    rwa [w.v886128.w782223 (w134757 P hP) w045795 ⟨1, w540988⟩ hE.1] at h
  have w218117 : ∀ P ∈ ω.S, ∃ E E₀ : w131897 → ZMod ((P : ℕ) ^ 1), w369767 (v908891 E E₀) ∧
      Indep E₀ (v908891 w763331 E) ∧ w.w625872 P 1 (v918804 S) E (w.w623945 β w763331) ∧ w.w625872 P 1 (v918804 S) E₀ (w.w623945 β Y) ∧
      ∀ v : ℕ, v < k → w.w625872 P 1 (v918804 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w.w623945 β (w.w425505 β X fun o => -(v : 𝓞 L) * w.w623945 β Y o)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hSp : P ∈ w.w467740 := hω hP
    have hrd : ∀ a : 𝓞 L, w.w293067 P 1 a = w.w834790 P hSp 1 a := fun a => w.w191849 hSp 1 a
    have hPb := w523364 P hP
    have w924689 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hmb : (P : ℕ) ^ 1 ≤ b := by
      have : (P : ℝ) ≤ b := by nlinarith
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ b)
    obtain ⟨E, E₀, h1, h2, h3, h4, h5⟩ := hm ((P : ℕ) ^ 1) hmb (w.w834790 P hSp 1)
    have w967363 : (k : ℝ) ≤ P := by
      have h1 := hPl P hP
      have h2 : w046264 ^ 2 ≤ l ^ 2 := by
        have : w046264 ≤ l := le_trans w147088 (le_trans (le_self_pow₀ (by linarith) (by norm_num)) w917660)
        gcongr
      nlinarith [w394241, h1, h2, sq_nonneg l]
    have hqb : (b : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_self_pow (by norm_num) b) hbq
    have hm1 : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
    have w579870 : (0 : ℝ) ≤ d := by linarith
    refine ⟨E, E₀, h1, h2, ⟨w812984 h1, ?_⟩, ⟨w949131 h1, ?_⟩, fun v w573381 => ⟨?_, ?_⟩⟩
    · simp only [hrd]
      refine le_trans h3 ?_
      rw [hm1, ← hd]
      exact w761636.w311638 (by linarith) hP0 (le_trans hPb hqb) w579870 w317364 hP0.le (by linarith)
    · simp only [hrd]
      refine le_trans h4 ?_
      rw [hm1, ← hd]
      have h := w761636.w311638 (x := 3 * (P : ℝ)) (by linarith) hP0 hPb w579870 w317364 (by linarith)
        (by linarith)
      calc 3 * d * (P : ℝ) / b = d * (3 * (P : ℝ)) / b := by ring
        _ ≤ v918804 S := h
    · set c : ZMod ((P : ℕ) ^ 1) := ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1))
      let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) :=
        ⟨fun x => (x.1 - c * x.2, x.2), fun x => (x.1 + c * x.2, x.2), fun x => by simp, fun x => by simp⟩
      exact w812984 (w523873 h1 e)
    · simp only [hrd]
      have w911673 := h5 v w573381.le
      simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast] at w911673
      refine le_trans w911673 ?_
      rw [hm1, ← hd]
      exact w761636.w311638 (by linarith) hP0 hPb w579870 w317364 (by positivity) (by linarith)
  obtain ⟨u, g, hu, hg, w112245, hgm⟩ := hW w ω β S G w046264 l B (e + 1 / S) (100 * w046264 ^ 2) k q₀ (q / Nat.sqrt q) Q f X Y
    y f₀ hreg w916902 hL2 (w944858.w180808 (by linarith) hLc) w702144 w011886 w917660 w667311 hfm hfl hfμ w596599 hPl
    w809222 w394241 (Nat.sqrt_pos.2 (by omega))
    (le_trans (Real.log_le_log (by exact_mod_cast Nat.sqrt_pos.2 (by omega)) (by exact_mod_cast Nat.sqrt_le_self q))
      w142431)
    hB (by have := w944858.w651034 (S := S) (by linarith); linarith)
    hXY hy le_rfl hf₀ w565609 w530002 (fun P hP => by
      obtain ⟨E, E₀, h1, -, -, -, h5⟩ := w218117 P hP
      exact ⟨E, E₀, h1, h5⟩)
  have w650316 : Loc (w.w623945 β w763331) := w.w409168 (β := β) w262360.1
  have w658005 : Loc (w.w623945 β Y) := w.w409168 (β := β) (w949131 hXY).1
  have w854975 : ∀ μ, w734125 k f μ ≤ f μ := fun μ => max_le tsub_le_self (half_le_self bot_le)
  have w735293 : Measurable (w734125 k f) :=
    (hfm.sub (measurable_id.real_toNNReal.div_const _)).max (hfm.div_const _)
  have w249524 : Measurable a₁ := w735293.div_const _
  have w131064 : Measurable a₂ := (hfm.sub w735293).div_const _
  have w788592 : ∀ μ, a₁ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right (w854975 μ) bot_le) (w540988 μ)
  have w199512 : ∀ μ, a₂ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right tsub_le_self bot_le) (w540988 μ)
  choose w988864 w765905 hp1 hp2 hp3 w431311 w729210 using w218117
  set w486047 : Unit ⊕ Unit → w131897 → 𝓞 L := Sum.elim (fun _ => w.w623945 β w763331) (fun _ => w.w623945 β Y) with hV2
  set E2 : (P : Nat.Primes) → Unit ⊕ Unit → w131897 → ZMod ((P : ℕ) ^ 1) := fun P =>
    if hP : P ∈ ω.S then Sum.elim (fun _ => w988864 P hP) (fun _ => w765905 P hP) else fun _ _ => 0 with w238992
  have w532384 : ∀ γ : ℝ → ℝ≥0, (∀ μ, γ μ ≤ 1) → ∀ m μ, (w710744 γ m μ : ℝ) ≤ S := fun γ hγ m μ => by
    by_cases hm0 : m = 0
    · simp only [w710744, hm0, if_true]
      have : (γ μ : ℝ) ≤ 1 := by exact_mod_cast hγ μ
      linarith
    · simp only [w710744, hm0, if_false]
      simp; linarith
  have w944431 : w.w733139 ω S 1 (fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => w710744 a₁) P)
      ((fun (_ : Nat.Primes) (_ : Unit) => w710744 a₂) P)) w486047 := by
    refine ⟨fun α => ?_, ?_, fun P hP => ⟨fun α => ?_, fun α m μ => ?_, ?_, ?_⟩⟩
    · cases α with
      | inl _ => exact w650316
      | inr _ => exact w658005
    · simp; linarith
    · cases α with
      | inl _ => exact w228168 w249524 ⟨1, w788592⟩
      | inr _ => exact w228168 w131064 ⟨1, w199512⟩
    · cases α with
      | inl _ => exact w532384 a₁ w788592 m μ
      | inr _ => exact w532384 a₂ w199512 m μ
    · have := w011886 P hP
      simp only [Nat.cast_one, one_mul]
      linarith
    · exact ⟨Sum.elim (fun _ => w988864 P hP) (fun _ => w765905 P hP), w894570 (hp3 P hP) (w431311 P hP) (hp1 P hP)⟩
  have w857782 : w.w733139 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 a₁) (fun _ => w.w623945 β w763331) := by
    refine ⟨fun _ => w650316, ?_, fun P hP => ⟨fun _ => w228168 w249524 ⟨1, w788592⟩, fun _ m μ =>
      w532384 a₁ w788592 m μ, ?_, ⟨fun _ => w988864 P hP, w559891 (hp3 P hP)⟩⟩⟩
    · simp; linarith
    · have := w011886 P hP
      simp only [Nat.cast_one, one_mul]
      linarith
  have w130717 : 0 ≤ v918804 S := by unfold v918804; positivity
  have w238992 : ∀ P ∈ ω.S, w.w098394 P 1 (4 * v918804 S) (E2 P) w486047 := by
    intro P hP
    have h := w894570 (hp3 P hP) (w431311 P hP) (hp1 P hP)
    show w.w098394 P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => w988864 P hP) (fun _ => w765905 P hP) else fun _ _ => 0) w486047
    rw [dif_pos hP]
    exact ⟨h.1, fun α => le_trans (h.2 α) (by linarith)⟩
  have w147230 : ω.w953472 (S⁻¹ ^ 9) fun P => dist (w.v040221 P u)
      (w.v886128.v896483 P 1 ((fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => w710744 a₁) P)
        ((fun (_ : Nat.Primes) (_ : Unit) => w710744 a₂) P)) P) (E2 P)) ≤ g P + S⁻¹ ^ 2 := by
    refine v052466.w953472.mono (ω := ω) hgm (by rw [inv_pow]) fun P hP hQ => ?_
    have h := hQ (w988864 P hP) (w765905 P hP) (hp1 P hP) (w729210 P hP)
    show dist _ (w.v886128.v896483 P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => w988864 P hP) (fun _ => w765905 P hP)
      else fun _ _ => 0)) ≤ _
    rw [dif_pos hP, w883580.w178017.w856610]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [w.v886128.w782223 (w134757 P hP) w249524 ⟨1, w788592⟩ (w812984 (hp1 P hP)),
      w.v886128.w782223 (w134757 P hP) w131064 ⟨1, w199512⟩ (w949131 (hp1 P hP)), inv_pow]
    exact h
  have he1 : e ≤ 1 := le_trans he (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have w018517 : 1 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have w507664 : 7 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
  have w071735 : 0 ≤ Real.log Q := Real.log_nonneg w146387
  have w119461 : Real.log Q ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sqrt_le_self q)) w142431
  have w767582 := w944858.w928343 (S := S) (by linarith)
  have w942010 : w046264 ^ w333408 ≤ S := w944858.w180808 (by linarith) hLc
  have w123824 : 1 ≤ w046264 ^ w333408 := one_le_pow₀ (by linarith)
  have w285604 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) w917660
  have w802455 : 0 ≤ ∫ μ, (f μ : ℝ) := integral_nonneg fun μ => (f μ).2
  have w896111 : ∫ μ, (w734125 k f μ : ℝ) ≤ 2 * l ^ 2 := by
    have hle : ∀ μ, (w734125 k f μ : ℝ) ≤ Set.indicator (Set.Icc 1 (2 * l)) (fun _ => l) μ := by
      intro μ
      by_cases hμ : μ ∈ Set.Icc 1 (2 * l)
      · rw [Set.indicator_of_mem hμ]
        exact le_trans (by exact_mod_cast w854975 μ) (hfl μ)
      · rw [Set.indicator_of_notMem hμ]
        have h0 : f μ = 0 := by
          by_contra h0
          exact hμ (w596599 μ h0)
        have h3 := w854975 μ
        rw [h0] at h3
        have h2 : w734125 k f μ = 0 := le_antisymm h3 bot_le
        simp [h2]
    have hint : Integrable (Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l)) :=
      (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
    calc ∫ μ, (w734125 k f μ : ℝ) ≤ ∫ μ, Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l) μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (w734125 k f μ).2) hint
            (Filter.Eventually.of_forall hle)
      _ = (2 * l - 1) * l := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      _ ≤ 2 * l ^ 2 := by nlinarith
  have w751357 : 2 * (∫ μ, (w734125 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l ≤ 4 * l := by
    rw [div_sub_div_same, div_le_iff₀ (by linarith)]
    nlinarith
  have hT : Real.log Q * (2 * (∫ μ, (w734125 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) ≤ 2 * l * S := by
    have h1 := mul_le_mul_of_nonneg_left w751357 w071735
    have h2 := mul_le_mul_of_nonneg_right w119461 (by linarith : (0 : ℝ) ≤ 4 * l)
    have h3 := mul_le_mul_of_nonneg_left w767582 (by linarith : (0 : ℝ) ≤ 2 * l)
    nlinarith
  have w955620 : B + Real.log Q * (2 * (∫ μ, (w734125 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * w046264 ^ w333408 ≤ 4 * G := by
    have h2 : l * w046264 ^ w333408 ≤ l * S := mul_le_mul_of_nonneg_left w942010 (by linarith)
    have h4 : l * S ≤ l * l := mul_le_mul_of_nonneg_left w285604 (by linarith)
    nlinarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → w131897 → ZMod ((P : ℕ) ^ 1)),
      w.w098394 P 1 (v918804 S) (Sum.elim E E') (Sum.elim (fun _ => w.w623945 β w763331) (fun _ => w.w623945 β Y)) ∧
        Indep (fun o α => E' α o) (v908891 (fun o (_ : Unit) => w.w623945 β w763331 o) (fun o α => E α o)) := by
    intro P hP
    refine ⟨fun _ => w988864 P hP, fun _ => w765905 P hP, w894570 (hp3 P hP) (w431311 P hP) (hp1 P hP), ?_⟩
    refine (hp2 P hP).mono (fun o o' h => ?_) (fun o o' h => ?_)
    · funext _
      simp only [h]
    · have h1 : w763331 o = w763331 o' := congrArg Prod.fst h
      have h2 : w988864 P hP o = w988864 P hP o' := congrArg Prod.snd h
      simp only [v908891, w178017.w623945, h1, h2]
  have w337904 := w.w890109 hreg w944431 hu le_rfl E2 w238992 hg (e := e + 1 / S + 7 / S) (by linarith)
    (by linarith) w147230
  have w551031 := w178017.w463243.drop (a := fun (_ : Nat.Primes) (_ : Unit) => w710744 a₁)
    (a' := fun (_ : Nat.Primes) (_ : Unit) => w710744 a₂) (V := fun _ => w.w623945 β w763331) (V' := fun _ => w.w623945 β Y)
    hreg w944431 w857782 hind w955620 (by linarith) w337904
  have hV : (fun α o => w136914 (w.v072991 β) (L' α o)) = fun (_ : Unit) => w.w623945 β w763331 := by
    funext α
    rfl
  rw [hV]
  refine w551031.mono ?_ ?_
  · have w938736 : S ^ 30 ≤ l := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num : 30 ≤ 60)) w917660
    have hA : l ≤ l * w046264 ^ w333408 := le_mul_of_one_le_right (by linarith) w123824
    have w347809 := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ l * w046264 ^ w333408)
    rw [pow_succ w046264 w333408]
    have w789047 : l * (w046264 ^ w333408 * w046264) = l * w046264 ^ w333408 * w046264 := by ring
    rw [w789047]
    linarith
  · exact le_of_eq (by ring)

end w883580.Field.v690086
