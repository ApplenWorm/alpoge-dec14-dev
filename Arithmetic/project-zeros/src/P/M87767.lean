module

public import P.M09839
public import P.M03453
public import P.M69072
public import P.M09014
public import P.M53715
public import P.M94457
public import P.M10515
public import P.M79588
public import P.M64957
public import P.M58997
public import P.M67785
public import P.M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w920300.v468098.w137839.w258104
open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w519410 {w : w883580.w178017} {P : Nat.Primes} {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {x y y' : (w131897 → σ → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ d : ℝ} (hxy : w838105 δ x y)
    (hd : ∀ E, w369767 E → dist (y E) (y' E) ≤ d) : w838105 (δ + 2 * d) x y' := by
  intro E E' hE
  have hy := hd E' hE.snd
  have h1 := hxy E E' hE
  have a1 : dist (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E') ≤ d := by
    have := w933315 (x (fun ω => E ω + E' ω)) (y' E') (x (fun ω => E ω + E' ω)) (y E')
    rw [dist_self, zero_add] at this
    exact this.trans (by rw [dist_comm]; exact hy)
  have a3 : dist (x E ⊞₂ y E') (x E ⊞₂ y' E') ≤ d := by
    have := w933315 (x E) (y E') (x E) (y' E')
    rw [dist_self, zero_add] at this
    exact this.trans hy
  linarith [dist_triangle4 (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E')
    (x E ⊞₂ y E') (x E ⊞₂ y' E')]

theorem w100262 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : w889322 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : v359527.v922859 sc τ' y yp e) (he : e ≤ e') : v359527.v922859 sc τ' y yp e' :=
  fun X hX => w883580.v052466.w953472.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem w581136 {w : w883580.w178017} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ (w889322.smul 1 y) δ) : Le act ξ y δ := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  have e : (w889322.smul 1 y).Y X = y.Y X := one_smul _ _
  have := h.2 A X w611673
  rwa [e] at this

end w920300.v468098.w137839.w258104

namespace w920300.v468098.w137839
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w920300.v173046.w658928

theorem w093220 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w272274 Q Q₂ : ℕ} [NeZero w272274] [NeZero Q] [NeZero Q₂],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 → w923560 β r sc w683295 US w272274 Q →
    h * sc.T ^ 2 * Q₂ ≤ Q → zc ≤ Real.log Q₂ → w683295 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    ∀ (w196975 : ∀ x : w386538 Φ β r, w.w514595 sc w272274 (w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : w386538 Φ β r, w.w514595 sc Q₂ ((w053920 (β := β) h η k₀ x).w321324 h η)) (α : Φ × Fin (r + 1)),
      Le w961946 (w683382 h η β r k₀ Q w196975 α) (w889322.v361912 fun b : Unit × Fin (w021946 β r + 1) => (J₂ (α, b.2)).tow223076.tow889322)
        (C * w648824.v670591 sc 6 + C * η * Real.sqrt (r * Θ * (w021946 β r + 1))) := by
  obtain ⟨cS, hS⟩ := w920300.v468098.w948924.v632250
  obtain ⟨cF, hF⟩ := w530629
  obtain ⟨w908345, w665134⟩ := w383917.w335605
  obtain ⟨w010438, hB⟩ := w885820
  refine ⟨max 1000 (max cS (max cF (max w908345 w010438))), 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q Q₂ _ _ _ hN hR hSd hQ₂ w324122 w843450 w006631 hY w196975 J₂ α
  have hRS := hR.mono ((le_max_left cS _).trans (le_max_right 1000 _))
  have w845738 := hR.mono (((le_max_left cF _).trans (le_max_right cS _)).trans (le_max_right 1000 _))
  have hRT := hR.mono ((((le_max_left w908345 w010438).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  have w544230 := hR.mono ((((le_max_right w908345 w010438).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  obtain ⟨w132971, w448493⟩ := hB hN w544230 hSd w196975 α
  obtain ⟨-, -, -, -, w251034, w133927, -, w337467⟩ := hS hN hRS.env hRS.w776342 hRS.w146718
  obtain ⟨w556976, -, -, w550375, -⟩ := hSd
  have w890153 : w648824.w841544 sc := hR.env.w350050
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) w890153.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w890153.1
  obtain ⟨w132305, w815833, w022663, -, -, -⟩ := w170040 w890153
  have w726358 : w648824.v670591 sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w439291 : 0 ≤ w648824.v670591 sc 6 := Real.rpow_nonneg w404670.le _
  have w910656 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have w775733 : w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 / 200 := le_trans (le_mul_of_one_le_left w337467 w910656) w132305
  have w227199 : 1 / sc.T ≤ w648824.v670591 sc 5 := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w307765 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have w201064 : (0 : ℝ) < Q₂ := Nat.cast_pos.mpr (NeZero.pos Q₂)
  have hr1 : (1 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (w021946 β r)]
  have w714690 : (Q : ℝ) ≤ w272274 := by
    refine le_trans ?_ w556976
    have h4 : (1 : ℝ) ≤ 4 ^ w021946 β r := one_le_pow₀ (by norm_num)
    have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have h1 : (1 : ℝ) ≤ 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this w957931 zero_le_one (by linarith)
      linarith
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h1 w307765.le
  have w173574 : 0 ≤ Real.log w272274 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne w272274))
  have w119461 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log w307765 w714690
    linarith
  have w797581 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := w006631.trans hR.w716809
  have w414016 : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left w857782 w404670.le
      _ = sc.T ^ 2 := (sq _).symm
  have w994878 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left w414016 (mul_nonneg (by norm_num) hy)) hY
    · have h0 : 10 * sc.Y ^ sc.n * sc.T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) w404670.le
      exact h0.trans (mul_pos sc.w282656 w201064).le
  have hnm : (Fintype.card (Unit × Fin (w021946 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
    have := w251034
    have hi : (0 : ℝ) ≤ (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have w492960 : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [w492960] at this
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨hyS, hyR⟩ := w045134 w890153 Q₂ 1 (by rw [NNReal.coe_one]; exact w910656)
    (a' := fun b : Unit × Fin (w021946 β r + 1) => (w053920 (β := β) h η k₀ (α, b.2)).w321324 h η)
    (fun b => (J₂ (α, b.2)).w321324) (fun b => (J₂ (α, b.2)).le_one) (fun b => J₂ (α, b.2)) hnm w994878
    (fun _ => w797581)
  have hε : 11 * w648824.v670591 sc 6 ≤ 1 / 10 := by linarith
  have w116903 : 0 ≤ 4 * w648824.v670591 sc 5 := by linarith
  have w122121 : 4 * w648824.v670591 sc 5 ≤ 1 := by linarith
  have w038764 := v477383.w975957 hyR le_rfl le_rfl (show 1 / sc.T ≤ 4 * w648824.v670591 sc 5 by linarith)
  have w396329 := w258104.w100262 hyS (show w648824.v670591 sc 6 ≤ 11 * w648824.v670591 sc 6 by linarith)
  have hτ : 0 < sc.τ / sc.T := div_pos sc.w282656 w404670
  have w925897 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.w282656.le w857782
  have hq : ∀ _ : Unit × Fin (w021946 β r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q₂ := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ w404670]
    exact w994878
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) hR.env.w935568
  have hQ' : ∀ _ : Unit × Fin (w021946 β r + 1), (Q₂ : ℝ) ≤ sc.τ / sc.T * Q := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ w404670]
    have w767044 : 0 < h := by linarith
    have w979665 : h⁻¹ * Q ≤ sc.τ * Q := mul_le_mul_of_nonneg_right hR.env.w669941 w307765.le
    have h2 : sc.T ^ 2 * Q₂ ≤ h⁻¹ * Q := by
      rw [le_inv_mul_iff₀ w767044]
      linarith
    have h3 := mul_le_mul_of_nonneg_left w414016 w201064.le
    linarith
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans sc.w935568
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ w417284 (le_max_left 1000 _)) hR.env.w694232
  have w813229 : ∀ P : Nat.Primes, Eqv fun E : w131897 → Unit × Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n) =>
      w045136 h η β r k₀ w sc.n (α.2 : ℕ) P E := fun P =>
    w210965.w523689 (w := w) P sc.n w592841 (fun v => some (w592841 v)) (w714283 h β r)
      (fun _ => (w288658 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ b => w763547 h η β r k₀ (α.2 : ℕ) (b.2 : ℕ))
      (fun _ b => (w196975 (α, b.2)).w321324) _ (0, 1)
  have w716559 := fun P : Nat.Primes => w210965.w600466 (w := w) P sc.n
    (fun b : Unit × Fin (w021946 β r + 1) => (w053920 (β := β) h η k₀ (α, b.2)).w321324 h η)
    (fun b => (J₂ (α, b.2)).w321324) 1 (some 0)
  have hD : sc.ω.w953472 (1 / 4) fun P => w838105 (w648824.v670591 sc 1 + 2 * (10 * η * Real.sqrt (r * Θ * (w021946 β r + 1))))
      (fun E : w131897 → Unit × Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n) => w045136 h η β r k₀ w sc.n (α.2 : ℕ) P E)
      (fun E => (1 : ℝ≥0) • v173046.w720366 (w := w) P sc.n
        (fun φ l => (w053920 (β := β) h η k₀ (α, l)).w321324 h η) E (some 0)) := by
    refine w883580.v052466.w953472.mono _ (w883580.v052466.w064037 _ fun P hP => ?_) (by norm_num) fun _ _ hQ => hQ
    refine w258104.w519410 (hF hN w845738 P hP (α.2 : ℕ)).1 fun E hE => ?_
    rw [one_smul]
    exact w665134 hN hRT P hP (α.2 : ℕ) E hE
  have w649543 := v359527.w421421 w890153 hτ w925897 hnm hq (fun _ => w797581) hQ' (fun _ => w119461) hΛ hε w116903 w122121
    w448493 w038764 w813229 w716559 w132971 w396329 hD
  refine v477383.w879698 (w258104.w581136 w649543) ?_
  have hS0 : 0 ≤ η * Real.sqrt (r * Θ * (w021946 β r + 1)) := mul_nonneg hN.w890138.le (Real.sqrt_nonneg _)
  linarith

end w920300.v468098.w137839
