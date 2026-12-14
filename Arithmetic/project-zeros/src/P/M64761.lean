module
public import P.M73409
public import P.M94009
public import P.M61340
public import P.M63204
public import P.M67785
public import P.M17312
public import P.M08108
public import P.M36381
public import P.M12590
public import P.M17824

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w255794 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z : ℝ} {R₀ : ℕ} {Θ w683295 US zc : ℝ} {q₂ : ℕ} [NeZero q₂],
    v037641 h η β r k₀ → w648824.w841544 sc →
    ∀ s : v599355.w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    v477383.w142918 w097933 S₁ w480636 → Real.log q ≤ z → 1 ≤ z →
    w841399 h * w288658 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) + C * Real.sqrt (w021946 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * w288658 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) ≤ S₁ → w288658 β r * (w021946 β r + 1) ^ 2 * D ≤ w097933 / 10 ^ 10 →
    w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc δ δ₁ o e Λ →
    zc ≤ Real.log q₂ → 4 ^ w021946 β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : w386538 Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : w386538 Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc q₂ ((w053920 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ x)) →
      Le w961946 (w655082 h q' R₀ (v640107 (β := β) s.y)) (w889322.v361912 fun x => (ζ x).tow889322)
        ((8 * δ₁ + C * w648824.v670591 sc 8 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (w021946 β r + 1) * o + C * w480636 +
          C * (w021946 β r + 1) * (e + Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (w386538 Φ β r)))

theorem w930080 : w255794 := by
  obtain ⟨w333408, w355463, hW⟩ := w211720.w394808
  obtain ⟨w809109, w473844, hL⟩ := w211720.w933840
  obtain ⟨w441057, w685684, hU⟩ := w540157
  obtain ⟨c, hc₀, w008207⟩ := w211720.w103271 (max 1 (max w333408 (max w809109 w441057)))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |w355463| + |w473844| + |w685684| + 1 := ⟨_, rfl⟩
  have hKW : w355463 ≤ K := by linarith [le_abs_self w355463, abs_nonneg w473844, abs_nonneg w685684]
  have hKL : w473844 ≤ K := by linarith [le_abs_self w473844, abs_nonneg w355463, abs_nonneg w685684]
  have hKU : w685684 ≤ K := by linarith [le_abs_self w685684, abs_nonneg w473844, abs_nonneg w355463]
  have hK1 : 1 ≤ K := by linarith [abs_nonneg w685684, abs_nonneg w473844, abs_nonneg w355463]
  refine ⟨c, max w473844 (8 * K), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ w914655 k₀ D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z R₀ Θ w683295 US zc q₂ _
    hN hT s hq w097701 w181890 hz w922698 hR₀ w939802 hS₁ hD w907243 w100591 hq₂ w271792 w641307 w112554 ζ hζ
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w673740 : w333408 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc₀
  have w916902 : w809109 ≤ c :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hcU : w441057 ≤ c :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc₀
  obtain ⟨w397086, q₁', R', w531548, w937782, w876519, w587753, w062840, w371934, w964907, w461024, w518390⟩ :=
    w008207 hN w907243 (Nat.pos_of_ne_zero (NeZero.ne q₂)) hq₂ w271792
  haveI : NeZero w397086 := ⟨w531548.ne'⟩
  haveI : NeZero q₁' := ⟨w937782.ne'⟩
  have w511750 := w907243.mono w673740
  have w333706 := w907243.mono w916902
  have w696691 := w907243.mono hcU
  have w840436 : w111917 w441057 Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 :=
    { env := w696691.env, w776342 := w696691.w776342, w687568 := w696691.w687568, w419725 := w696691.w419725,
      w146718 := w696691.w146718, r_le := w696691.r_le, w746093 := w696691.w746093, w241194 := w696691.w241194,
      w546014 := w696691.w546014, w211571 := w696691.w211571, w716809 := w696691.w716809, w883062 := w696691.w883062,
      w107826 := w696691.w107826, w898879 := w696691.w898879, card_le := w696691.card_le, w788589 := w696691.w788589,
      w832733 := le_rfl, w983140 := le_rfl, w690389 := le_rfl, w270443 := le_rfl, w715459 := le_rfl }
  have w413325 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have w976105 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr w937782
  have w454340 : (0 : ℝ) < w397086 := Nat.cast_pos.mpr w531548
  have w145757 : (q₁' : ℝ) ≤ q₁ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)) w371934
  have w181936 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)) s.w639505
  have w300832 : (q₁' : ℝ) ≤ q := le_trans w145757 w181936
  have w684457 : (q₁' : ℝ) * sc.T ^ w333408 ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782
      (le_trans (le_max_left _ _) (le_max_right _ _))) (Nat.cast_nonneg _)) w371934
  have w558793 : zc ≤ Real.log q₁' := le_trans w100591 (Real.log_le_log w413325 w964907)
  have w054927 : Real.log q₁' ≤ z := le_trans (Real.log_le_log w976105 w300832) hz
  have w727456 : Real.log q₁' ≤ US := by
    have h1 := w907243.w211571
    have h2 := w907243.w883062
    have h3 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
    have h4 := Real.rpow_nonneg w404670.le (1 / 2000 : ℝ)
    linarith
  have w521530 : ∀ x : w386538 Φ β r,
      ∃ ζ' : w551197 w sc q₁' ((w772776 (β := β) h η k₀ x).w321324 h η), w648824.w464626 ζ' := fun x =>
    (w907243.w746093 (w772776 (β := β) h η k₀ x) (w135500 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).2 q₁' w558793 w727456
  choose w858500 w375782 using w521530
  by_cases w646646 : Fintype.card (w386538 Φ β r) = 0
  · haveI : IsEmpty (w386538 Φ β r) := Fintype.card_eq_zero_iff.mp w646646
    have hsub : ∀ a b : (∀ _x : w386538 Φ β r, ZMod q'), a = b := fun a b => funext fun x => isEmptyElim x
    rw [w646646, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    unfold Le
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X _ => ?_⟩
    have hA : (fun o => w961946 (A o) (X o)) = A := funext fun o => hsub _ _
    simp [hA]
  have w571209 := hW hN s w511750 hz w684457 w558793 w641307 w858500 w375782
  have w642148 := hL (max w473844 (8 * K)) (le_max_left _ _) hN hT s hq w097701 w181890 hz w922698 hR₀ w939802 hS₁ hD w333706 w587753
    w062840 w300832 w641307 w112554 w461024 w518390 w858500 w375782 _ w571209
  have hUle := hU hN w840436 w062840 w876519 w558793 w100591 w054927 w461024 w518390 w858500 w375782 ζ hζ
  have hbij : ∀ d : (∀ _x : w386538 Φ β r, ZMod q₂),
      Function.Bijective fun a : (∀ _x : w386538 Φ β r, ZMod q') => w961946 a d := by
    intro d
    have hf : (fun a : (∀ _x : w386538 Φ β r, ZMod q') => w961946 a d) =
        fun a => a + fun x => ((d x).val : ZMod q') := by
      funext a x
      rfl
    rw [hf]
    exact (Equiv.addRight _).bijective
  have hM1 : (1 : ℝ) ≤ Fintype.card (w386538 Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w646646
  have w625586 : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := w907243.env.w219237
  have w957931 : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg w404670.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have w551961 : (0 : ℝ) ≤ Fintype.card (w386538 Φ β r) * sc.T ^ (-10 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg w404670.le _)
  have hτ1 : (Fintype.card (w386538 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 :=
    calc (Fintype.card (w386538 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)
        ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right w625586 (Real.rpow_nonneg w404670.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + (-10)) := (Real.rpow_add w404670 _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have hsum : (∑ _x : w386538 Φ β r, (q₂ : ℝ) / w397086) ≤ Fintype.card (w386538 Φ β r) * sc.T ^ (-10 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [w957931, div_le_iff₀ w454340, inv_mul_eq_div, le_div_iff₀ (pow_pos w404670 10)]
    exact w876519
  have hs := w211720.w423996 (σ := w386538 Φ β r) (Q := fun _ => q') (q := fun _ => w397086) (p := fun _ => q₂)
  have hMod := w036501 (q' := q') hN.h_pos hN.w879364 R₀ (v640107 (β := β) s.y) w112554
  have hτ : ((Finset.univ.filter fun p : (∀ _x : w386538 Φ β r, ZMod q') × (∀ _x : w386538 Φ β r, ZMod w397086) ×
        (∀ _x : w386538 Φ β r, ZMod q₂) =>
        w961946 (w961946 p.1 p.2.2) p.2.1 ≠ w961946 p.1 (w961946 p.2.1 p.2.2)).card : ℝ) ≤
      ((Fintype.card (w386538 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)) *
        (Fintype.card (∀ _x : w386538 Φ β r, ZMod q') * Fintype.card (∀ _x : w386538 Φ β r, ZMod w397086) *
          Fintype.card (∀ _x : w386538 Φ β r, ZMod q₂)) := by
    have h' := le_trans hs (mul_le_mul_of_nonneg_right hsum (by positivity))
    first
    | exact h'
    | (convert h' using 3 <;> simp)
  have hch := v477383.w544287 (w647265 := w961946) (τ := (Fintype.card (w386538 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ))
    w642148 hUle hbij w551961 hτ1 (by
      convert hτ using 3 <;>
        first
        | exact Finset.filter_congr_decidable _ _ _
        | exact Fintype.card_congr' rfl
        | (congr; done)
        | simp) hMod
  refine v477383.w879698 hch ?_
  have w112154 : sc.T ≤ h := le_trans (le_self_pow₀ w857782 (by omega)) w907243.env.w935568
  have w653026 : (1 : ℝ) ≤ w288658 β r := by
    have : 1 ≤ w288658 β r := by
      unfold w288658
      have := hN.w879364
      omega
    exact_mod_cast this
  have w553500 : sc.T ≤ w841399 h * w288658 β r := by
    have := mul_le_mul_of_nonneg_left w653026 (le_trans w404670.le w112154)
    unfold w841399
    linarith
  have w740289 := w211720.w392250 hT hM1 w625586 w553500
  set m := Real.sqrt (Fintype.card (w386538 Φ β r)) with hm
  have hm1 : 1 ≤ m := by
    rw [hm, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  set a := w648824.v670591 sc 8 with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg w404670.le _
  have w055743 : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.w890138.le (Real.sqrt_nonneg _)
  have w116903 : 0 ≤ Real.sqrt (w021946 β r + 1) * o := mul_nonneg (Real.sqrt_nonneg _) w907243.w690389
  have w579870 : 0 ≤ w480636 := le_trans (by have := w181890.w890057; positivity) w181890.w458423
  have w029106 : 0 ≤ ((w021946 β r : ℝ) + 1) * (e + Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S) :=
    mul_nonneg (by positivity) (add_nonneg w907243.w270443 (mul_nonneg w907243.w715459 (Real.sqrt_nonneg _)))
  have hδ₁ : 0 ≤ δ₁ * m := mul_nonneg w907243.w983140 (by linarith)
  have w563421 : 0 ≤ a * m := mul_nonneg ha0 (by linarith)
  have w144969 : 0 ≤ η * Real.sqrt (r * Θ) * m := mul_nonneg w055743 (by linarith)
  have w269608 : 0 ≤ Real.sqrt (w021946 β r + 1) * o * m := mul_nonneg w116903 (by linarith)
  have w757562 : 0 ≤ w480636 * m := mul_nonneg w579870 (by linarith)
  have w001921 : 0 ≤ ((w021946 β r : ℝ) + 1) * (e + Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S) * m := mul_nonneg w029106 (by linarith)
  have w067852 : 8 * K ≤ max w473844 (8 * K) := le_max_right _ _
  have hX : ∀ X Y t : ℝ, X ≤ Y → 0 ≤ t → X * t ≤ Y * t := fun X Y t h ht => mul_le_mul_of_nonneg_right h ht
  have w387345 : a ≤ a * m := le_mul_of_one_le_right ha0 hm1
  linarith [hX _ _ _ hKW w563421, hX _ _ _ hKW w001921, hX _ _ _ hKL w563421, hX _ _ _ hKL w269608, hX _ _ _ hKL w757562,
    hX _ _ _ hKL w001921, hX _ _ _ hKU w563421, hX _ _ _ hKU w144969, hX _ _ _ w067852 w563421, hX _ _ _ w067852 w144969, hX _ _ _ w067852 w269608,
    hX _ _ _ w067852 w757562, hX _ _ _ w067852 w001921, hX _ _ _ hK1 w563421, hX _ _ _ hK1 w144969, hX _ _ _ hK1 w269608, hX _ _ _ hK1 w757562,
    hX _ _ _ hK1 w001921]

end w920300.v468098
