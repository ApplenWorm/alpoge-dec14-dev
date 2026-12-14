module

public import P.M22798
public import P.M09036
public import P.M29115
public import P.M41946

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open w920300.v476373.w452559 in
theorem w119144 {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c cH c'' c' : ℕ} {B : ℝ}
    (w702812 : w987030 L (c + 10) cH) (S : v232698 w sc c cH c'' c' B) {ν : Type} [Fintype ν] [DecidableEq ν]
    (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, w131897 → w778835 w.D (q i)) (κ : ν → ℝ≥0)
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ht : ∀ i, w733139 w sc c B m (a i)) (hq : ∀ i, w668408 w sc m (q i))
    (hX : ∀ i, w369767 (X i)) (hκ : ∀ i, κ i ≤ 1) :
    w.w937997 (w816080.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.w623945 1 (X i))
      (w381257 Finset.univ fun i => κ i • w452559.w293067 w702812 S (a i) (q i) (X i)) := by
  classical
  have hT := S.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨w110546, hdc, w251034⟩ := S.v728609
  have w628739 : 0 ≤ w.w809109 := by linarith
  have w926297 : ∀ i, w767388 w sc c B (a i) (q i) := fun i => w531677 (ht i) (hq i)
  have w337014 : ∀ i β, w849085 (w816080.depth sc m).n (a i β) := fun i β => by
    rw [w816080.w495889 (ht i).1 (ht i).2.1]
    obtain ⟨-, -, g, -, -, w408410⟩ := ht i
    exact (w408410 β).1
  have hω : w.w231743 (w816080.depth sc m).ω := S.thin.w131364
  obtain ⟨-, -, -, -, w918447⟩ := w268614.w614177 hT S.w259121 S.hc S.w120835 S.hc' S.w876634
  have w239453 := w268614.w547103 hT S.w259121 w110546 hdc w251034 S.w120835 S.hc' S.w876634
  have w423139 : (0 : ℝ) ≤ (sc.T ^ (c + 10))⁻¹ := by positivity
  have w236722 : (100 : ℝ) ≤ sc.T ^ (c + 10) := hT.trans (le_self_pow₀ w857782 (by omega))
  have w977828 : (sc.T ^ (c + 10))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) w236722
  have w513829 : ∀ p : ν × (L ≃ₐ[ℚ] L), ∃ J : w.w223076 (w816080.depth sc m).ω p.2 (q p.1) (w816080.depth sc m).n
      (κ p.1 • a p.1 p.2) (2 * (sc.T ^ cH + 2))
      (B * sc.T ^ cH + w.w809109 * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (31 * (sc.T ^ (c + 10))⁻¹) (w816080.depth sc m).τ (31 * (sc.T ^ (c + 10))⁻¹),
      ∀ Z, J.Y Z = κ p.1 • (w324956 w702812 S (w926297 p.1) p.2).Y Z := by
    rintro ⟨i, β⟩
    obtain ⟨w585370, hJ1⟩ := w797323.w425415 w (w495018 (w926297 i) β) (v461636 (w926297 i) (ht i) (hq i))
      (w324956 w702812 S (w926297 i) β)
    obtain ⟨w153466, hJ2⟩ := w797323.w252167 w (e₁ := (sc.T ^ (c + 10))⁻¹) w585370 (w337014 i β) (κ i) (hκ i) hω
      w423139 (one_le_pow₀ w857782) (by have := S.w259121; positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ w857782)) (by positivity) w239453
    obtain ⟨w710860, w846345⟩ := w883580.Field.v690086.w178017.w223076.mono w (R' := 2 * (sc.T ^ cH + 2))
      (B' := B * sc.T ^ cH + w.w809109 * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (e' := 31 * (sc.T ^ (c + 10))⁻¹) (τ' := (w816080.depth sc m).τ) (ε' := 31 * (sc.T ^ (c + 10))⁻¹) w153466
      le_rfl le_rfl (by linarith) (by show sc.τ ≤ _; rw [S.τ_eq]; exact w918447) (by linarith)
    exact ⟨w710860, fun Z => by rw [w846345, hJ2 Z, hJ1]⟩
  choose J hJY using w513829
  let a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun p => κ p.1 • a p.1 p.2
  let w381627 : Finset (ν × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun p => a' p ≠ 0
  have ha0 : ∀ p ∉ w381627, a' p = 0 := fun p hp => by simpa [w381627] using hp
  have hs : ∀ p, w849085 (w816080.depth sc m).n (a' p) := fun p => (w337014 p.1 p.2).smul (κ p.1)
  have hN : (w381627.card : ℝ) ≤ sc.T ^ 2 := by
    have h1 : w381627.card ≤ Fintype.card (ν × (L ≃ₐ[ℚ] L)) := Finset.card_le_univ _
    rw [Fintype.card_prod, w831012] at h1
    calc (w381627.card : ℝ) ≤ ((Fintype.card ν * Fintype.card w.D : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Fintype.card ν : ℝ) * Fintype.card w.D := by push_cast; ring
      _ ≤ sc.T * sc.T := mul_le_mul hν (hdc.trans w251034) (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  obtain ⟨hε, he⟩ := w268614.w819187 (c := c) hT S.hc (Nat.cast_nonneg _) hN
  have w379370 : (1 : ℝ) ≤ 2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹ := by
    rw [div_inv_eq_mul]
    have h1 := one_le_pow₀ (n := cH) w857782
    have h2 := one_le_pow₀ (n := c + 10) w857782
    nlinarith
  have hB₀ : 0 ≤ B * sc.T ^ cH + w.w809109 * (sc.T ^ cH + 2) *
      Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹) := by
    have := S.w259121
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg w628739 (by positivity)) (Real.log_nonneg w379370))
  have w592256 := w725528.w236313 w (sc := w816080.depth sc m) hω w381627 ha0 hs (fun p => J p.1)
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) cH; linarith) hB₀ (by positivity) (by linarith)
    (by show _ + sc.e / 2 ≤ _; rw [S.w314360]; exact hε) (by show _ ≤ sc.e; rw [S.w314360]; exact he)
    (fun h1 => by
      show w725528.w108838 _ _ _ _ _ _ sc.e sc.G sc.ω.Λ
      rw [S.w314360, S.w528688]
      exact w268614.w458822 hT S.w259121 w110546 hdc w251034 (by exact_mod_cast h1) hN S.w120835 S.hc' S.w876634)
    X hX
  have w167635 : (w381257 Finset.univ fun i => κ i • w452559.w293067 w702812 S (a i) (q i) (X i)) =
      w381257 Finset.univ fun γ => w381257 Finset.univ fun τ' =>
        if h : (γ, τ') ∈ w381627 then (J (γ, τ')).Y (X γ) else 0 := by
    congr 1
    funext γ
    rw [w191849 w702812 S (w926297 γ), w357961.w080701.w368836.w024786]
    congr 1
    funext τ'
    by_cases hl : (γ, τ') ∈ w381627
    · rw [dif_pos hl, hJY (γ, τ')]
      have w713276 : a γ τ' ≠ 0 := by
        intro h0
        simp only [w381627, a', Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact hl (by rw [h0, _root_.smul_zero])
      rw [if_neg w713276]
    · rw [dif_neg hl]
      have h0 : κ γ = 0 ∨ a γ τ' = 0 := by
        simp only [w381627, a', Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl
        exact smul_eq_zero.1 hl
      rcases h0 with hk | ha
      · rw [hk, w357961.w903466.v720974]
      · rw [if_pos ha, w357961.w903466.v171606]
  rw [w167635]
  exact w592256

open w920300.v476373.w452559 in
def w408265 {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c cH c'' c' : ℕ} {B : ℝ} (w702812 : w987030 L (c + 10) cH)
    (S : v232698 w sc c cH c'' c' B) : v476373 w sc c B where
  w293067 := w452559.w293067 w702812 S
  eqv := by intro m q _ a ht hq; exact w565606 w702812 S ht hq
  w252960 := by intro m q _ a X ht hq hX; exact w613868 w702812 S X ht hq hX
  fix := by intro m q _ a X ht hq hX; exact w449194 w702812 S X ht hq hX
  approx := by intro m q _ a X ht hq hX; exact w980081 w702812 S X ht hq hX
  zero := by intro q _ X; exact w219772 w702812 S q X
  w973593 := by
    intro ν _ _ m a q _ X κ hν ht hq hX hκ
    exact w119144 w702812 S m a q X κ hν ht hq hX hκ

theorem w628808 (hH : w883580.Field.v690086.w416668 L) (c : ℕ) (hc : 1 ≤ c) : ∃ c' : ℕ, c ≤ c' ∧
    ∀ (w : w883580.Field.v690086.w178017 L) (w688360 : w816080) (T' : ℝ) (n' : ℕ) (B : ℝ),
      w.w183439 w688360.ω ⌊w688360.lo⌋₊ (w688360.T ^ c')⁻¹ → w688360.Y ≤ 2 * w688360.lo → w688360.lo = (⌊w688360.lo⌋₊ : ℝ) →
      100 ≤ T' → w.w809109 ^ 10 ≤ T' → T' ^ c' ≤ w688360.T → 1 ≤ n' → (n' : ℝ) * Real.log w688360.Y ≤ T' →
      1 ≤ B → B ^ c' ≤ w688360.lo → (B * T') ^ c' ≤ w688360.ω.Λ →
      ∃ (c'' : ℕ) (sc : w816080), c'' ≤ c' ∧ sc.ω = w688360.ω ∧ sc.lo = w688360.lo ∧ sc.Y = w688360.Y ∧ sc.n = n' ∧
        sc.T = T' ∧ sc.e = (T' ^ c)⁻¹ ∧ sc.τ = (T' ^ c'')⁻¹ ∧ sc.G = B * T' ^ c'' ∧
        Nonempty (v476373 w sc c B) := by
  obtain ⟨cH, w702812⟩ := hH (c + 10)
  refine ⟨21 * ((2 * cH + 5 * c + 50) + c), by omega, ?_⟩
  intro w w688360 T' n' B w223238 hY hlo hT w916902 w414016 hn w981415 hB w531667 hΛ
  have w857782 : (1 : ℝ) ≤ T' := by linarith
  have w404670 : (0 : ℝ) < T' := by linarith
  obtain ⟨hs1, w344415, w874173, w122819, -⟩ := w268614.w614177 (c'' := 2 * cH + 5 * c + 50) hT hB hc le_rfl
    le_rfl hΛ
  let sc : w816080 := ⟨w688360.ω, n', T', (T' ^ c)⁻¹, (T' ^ (2 * cH + 5 * c + 50))⁻¹, B * T' ^ (2 * cH + 5 * c + 50),
    w688360.lo, w688360.Y, w688360.w694196, hn, w981415, hT, w122819, inv_pos.2 (pow_pos w404670 _), hs1, inv_pos.2 (pow_pos w404670 _),
    w344415, w874173⟩
  have w265974 : 1 ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have w861638 : cH ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have w941848 : T' ^ cH ≤ w688360.T ^ (21 * ((2 * cH + 5 * c + 50) + c)) := by
    have h1 : T' ^ cH ≤ T' ^ (21 * ((2 * cH + 5 * c + 50) + c)) := pow_le_pow_right₀ w857782 w861638
    have h2 : (1 : ℝ) ≤ w688360.T := (one_le_pow₀ w857782).trans w414016
    exact (h1.trans w414016).trans (le_self_pow₀ h2 (by omega))
  have S : w452559.v232698 w sc c cH (2 * cH + 5 * c + 50) (21 * ((2 * cH + 5 * c + 50) + c)) B :=
    { hc := hc, w487912 := hT, w490487 := w916902
      thin := w883580.Field.v690086.w178017.w183439.mono w (inv_anti₀ (pow_pos w404670 _) w941848) w223238
      w537392 := hlo, w272391 := hY, w259121 := hB, w489573 := w531667, w876634 := hΛ, w314360 := rfl, τ_eq := rfl, w528688 := rfl
      w120835 := le_rfl, hc' := le_rfl }
  exact ⟨2 * cH + 5 * c + 50, sc, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨w408265 w702812 S⟩⟩

end w920300.v476373
