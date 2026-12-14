module

public import P.M09698
public import P.M50558
public import P.M23067
public import P.M58125
public import P.M48199
public import P.M62856
public import P.M52114
public import P.M72247

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w542741

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

private theorem w319262 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (w386953 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : v052466)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, w889322 w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (w868476 : D ≤ S) (h : ∀ α, v477383.v542217 (F α) R D o) :
    v477383.v542217 (w889322.v361912 F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have w598021 : ∀ α, w369767 fun o => X o α := fun α =>
    ((w834876 (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (w598021 α)
  choose u hu hdu using h'
  obtain ⟨v, w573381, w672845, -⟩ := w529899 w.w727006 ω hS w386953 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => w868476) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at w573381 w672845
  refine ⟨v, w573381, ?_⟩
  have hsum : dist (w381257 Finset.univ u) (w381257 Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (w121177 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have w631905 := dist_triangle v (w381257 Finset.univ u) (w381257 Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (w381257 Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem w907696 {w : w883580.w178017} {sc : w816080} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (st α))
    (wt : σ → ℝ≥0) (K : ℝ) (hK : 1 ≤ K) (hN : (Fintype.card σ : ℝ) ≤ K) (hwt : ∀ α, (wt α : ℝ) ≤ K)
    (c : ℝ≥0) (hc : (c : ℝ) ≤ 4) (g : Γ → ∀ α, ZMod (Q α)) (hg : v527728 g)
    (hG : 10 ^ 12 ≤ sc.G) (hKG : 100 * K ^ 3 ≤ sc.G) (hΛ : sc.G ^ 2240 ≤ sc.ω.Λ) :
    v477383.v542217 (w889322.smul c (v477383.v663963 g hg (w889322.v361912 fun α => w889322.smul (wt α) (J α).tow223076.tow889322)))
      (sc.G ^ 2) (sc.G ^ 20) (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
  set G := sc.G with w281082
  set δ : ℝ := (G ^ 2)⁻¹ with w930953
  have w417284 : 1 ≤ G := by linarith
  have w736210 : 0 < G := by linarith
  have w595136 : 0 ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have he0 : 0 < sc.e := sc.w126749
  have w522544 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w417284)
  have w262360 : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ w417284)
  have hL : Real.log (G ^ 16) ≤ 16 * G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos w736210]
  have w854993 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have hK2 : 100 * K ^ 2 ≤ G := by linarith
  have w168098 : K ≤ G := by nlinarith
  have w462571 : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ w417284 h
  have w424931 : ∀ a b : ℕ, a < b → 10 ^ 12 * G ^ a ≤ G ^ b := fun a b h =>
    calc 10 ^ 12 * G ^ a ≤ G * G ^ a := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = G ^ (a + 1) := by ring
      _ ≤ G ^ b := w462571 _ _ h
  have w688451 : G ≤ G ^ 2 := by simpa using w462571 1 2 (by norm_num)
  have w185450 : 1 ≤ G ^ 2 := one_le_pow₀ w417284
  have w667348 : G ≤ G ^ 16 := by simpa using w462571 1 16 (by norm_num)
  have hr : v477383.w142918 (G ^ 16) (G ^ 2) δ :=
    { w414919 := by linarith
      w890057 := (by linarith : (10 : ℝ) ^ 9 ≤ G).trans w688451
      w163366 := w462571 2 16 (by norm_num)
      w252365 := by  rw [← pow_mul]
      w458423 := le_of_eq (one_div _)
      w922889 := hδ1
      w644784 := ⟨sc.ω, by rw [← pow_mul]; exact (w462571 _ _ (by norm_num)).trans hΛ⟩ }
  have w378007 : G ≤ G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have := w424931 1 16 (by norm_num)
    simp only [pow_one] at this
    linarith
  have h1 : ∀ α, v477383.v542217 (w889322.smul (wt α) (J α).tow223076.tow889322) (K * G + 1)
      (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) (K * sc.e + δ) := by
    intro α
    have hw := hwt α
    refine v477383.w975957 (v477383.w949402 hr (wt α) (by linarith) w688451 w378007
      (fun X hX => (J α).tow223076.approx X hX)) ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_right hw w736210.le; linarith
    · have := mul_le_mul_of_nonneg_right hw w736210.le; linarith
    · have := mul_le_mul_of_nonneg_right hw he0.le; linarith
  have w932139 : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 :=
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 16 * G ^ 13 := by ring
  have w243086 : K * G ≤ G ^ 2 := by nlinarith
  have hR1 : K * G + 1 ≤ G ^ 16 := by linarith [w424931 2 16 (by norm_num)]
  have hD1 : K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 := by
    linarith [w424931 2 16 (by norm_num), w424931 13 16 (by norm_num)]
  have h2 := w319262 (S := G ^ 16) (δ := δ) hr.w414919
    (by rw [one_div]; exact inv_anti₀ (by positivity) (w462571 2 16 (by norm_num))) hδ1 sc.ω
    (by rw [← pow_mul]; exact (w462571 _ _ (by norm_num)).trans hΛ) (by linarith) hR1 hD1 h1
  have h3 := v477383.w272972 hg h2

  have hK0 : 0 ≤ K := by linarith
  have w225111 : 0 ≤ K * G := mul_nonneg hK0 w736210.le
  have w129781 : 10 ^ 12 * G ≤ G ^ 2 := by simpa using w424931 1 2 (by norm_num)
  have w035351 : (10 : ℝ) ^ 12 ≤ G ^ 2 := by simpa using w424931 0 2 (by norm_num)
  have w073006 : 100 * (K ^ 2 * G) ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hK2 w736210.le]
  have w751008 : (Fintype.card σ : ℝ) * (K * G + 1) ≤ K * (K * G + 1) := mul_le_mul_of_nonneg_right hN (by linarith)
  have w043364 : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 / 100 + G + 1 := by linarith
  have w026283 : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 := by linarith
  have w538143 : 0 ≤ (G ^ 2) ^ 6 * Real.log (G ^ 16) := mul_nonneg (by positivity) w262360
  have hA : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) ≤ K * (K * G + 16 * G ^ 13) :=
    mul_le_mul hN (by linarith) (by linarith) hK0
  have w472393 : 0 ≤ (Fintype.card σ : ℝ) * (K * G + 1) + 1 := by
    have := mul_nonneg w595136 (by linarith : (0 : ℝ) ≤ K * G + 1); linarith
  have hB0 : (Fintype.card σ : ℝ) * (K * G + 1) + 1 ≤ G ^ 2 := by linarith
  have hB : 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * K * G ^ 2 * (16 * G) :=
    mul_le_mul (mul_le_mul (by linarith) hB0 w472393 (mul_nonneg (by norm_num) hK0)) hL w262360
      (mul_nonneg (mul_nonneg (by norm_num) hK0) (by positivity))
  have w295613 : K * G ^ 13 ≤ G ^ 14 := by
    have := mul_le_mul_of_nonneg_right w168098 (by positivity : (0 : ℝ) ≤ G ^ 13); linarith
  have w959521 : K * G ^ 3 ≤ G ^ 4 := by
    have := mul_le_mul_of_nonneg_right w168098 (by positivity : (0 : ℝ) ≤ G ^ 3); linarith
  have w750152 : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤
      G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [w424931 14 16 (by norm_num), w424931 4 14 (by norm_num), w424931 2 14 (by norm_num)]
  have w546814 : 0 ≤ (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) := by
    have := mul_nonneg w595136 (by linarith : (0 : ℝ) ≤ K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16))
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 5) w595136) w472393) w262360
    linarith
  have h4 := v477383.w949402 hr c (by linarith) w026283 w750152 h3
  refine v477383.w975957 h4 ?_ ?_ ?_
  · have := mul_nonneg w595136 (by linarith : (0 : ℝ) ≤ K * G + 1)
    have := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * (K * G + 1) + δ)
    linarith
  · have := mul_le_mul_of_nonneg_right hc w546814
    linarith [w424931 16 20 (by norm_num), w424931 13 20 (by norm_num)]
  · have w121756 : 0 ≤ K * sc.e + δ := by have := mul_nonneg hK0 he0.le; linarith
    have hO : (Fintype.card σ : ℝ) * (K    * sc.e + δ) ≤ K * (K * sc.e + δ) := mul_le_mul_of_nonneg_right hN w121756
    have w594065 : 0 ≤ (Fintype.card σ : ℝ) * (K * sc.e + δ) + δ := by have := mul_nonneg w595136 w121756; linarith
    have := mul_le_mul_of_nonneg_right     hc w594065
    have w861530 : K ≤ K ^ 2 := by nlinarith
    have h1K : 1 ≤ K ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right     w861530 w522544.le
    have := mul_le_mul_of_nonneg_right     h1K w522544.le
    have := mul_nonneg (by positivity :    (0 : ℝ) ≤ K ^ 2) he0.le
    linarith

theorem w941044 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], w518834 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.w514595 sc (Q i) a) (v : v617641),
      v477383.v542217 (w889322.smul (w364621 v) (w117314 (κ := κ) J v)) (R / ϖ) (sc.G ^ 20) (w648824.v670591 sc 2) := by
  refine ⟨3000, ?_⟩
  intro w sc g hE Θ hΘ w671688 κ m hm w394628 w263410 ϖ R w428888 _ hR _ Q _ _ _ a J v
  have hT : 100 ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w404670 : 0 < sc.T := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have w264404 : ∀ k : ℕ, k ≤ 3000 → Θ ^ k ≤ sc.G := fun k hk =>
    ((pow_le_pow_right₀ w650868 hk).trans w671688).trans w743664
  set K : ℝ := 2 * Θ ^ 2 with w423438
  have hK1 : 1 ≤ K := by nlinarith
  have hG : 10 ^ 12 ≤ sc.G := by
    have w911673 : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
    have := w264404 6 (by norm_num)
    norm_num at w911673 ⊢
    linarith
  have hKG : 100 * K ^ 3 ≤ sc.G := by
    have w155282 : 800 ≤ Θ ^ 2 := by nlinarith
    calc 100 * K ^ 3 = 800 * Θ ^ 6 := by rw [w423438]; ring
      _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right w155282 (by positivity)
      _ = Θ ^ 8 := by ring
      _ ≤ sc.G := w264404 8 (by norm_num)
  have w417284 : 1 ≤ sc.G := by linarith
  have hΛ : sc.G ^ 2240 ≤ sc.ω.Λ := (pow_le_pow_right₀ w417284 (by norm_num)).trans hE.w659948
  have hcard : (Fintype.card (w536022 κ m) : ℝ) ≤ K := by
    have e : (Fintype.card (w536022 κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
      simp [w536022, Fintype.card_prod, Fintype.card_fin]
    rw [e, w423438]
    have := mul_le_mul w263410 (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    nlinarith
  have hwt : ∀ α : w536022 κ m, ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ K := by
    intro α
    have h1 : ((m : ℝ≥0) - (α.2 : ℕ)) ≤ (m : ℝ≥0) := tsub_le_self
    have h2 : ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    nlinarith
  have w351557 : (w364621 v : ℝ) ≤ 4 := by cases v <;> norm_num [w364621]
  have key : v477383.v542217 (w889322.smul (w364621 v) (w117314 (κ := κ) J v)) (sc.G ^ 2) (sc.G ^ 20)
      (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
    cases v with
    | none =>
      exact w907696 (Γ := w231710 (κ := κ) Q) (fun α : w536022 κ m => J (Fin.rev α.2)) _ K hK1 hcard hwt _
        w351557 w907778 (w322240 w565681) hG hKG hΛ
    | some b =>
      exact w907696 (Γ := w231710 (κ := κ) Q) (fun α : w536022 κ m => J α.2) _ K hK1 hcard hwt _
        w351557 (v516095 b) (w322240 (w958524 b)) hG hKG hΛ
  have w845218 : (0 : ℝ) < ϖ := by linarith
  have w967377 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ w845218]; linarith
  have he : sc.e ≤ 1 / sc.T := sc.w174030
  have w903400 : (sc.G ^ 2)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ w404670 (by nlinarith)
  have hsum : 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 72 * Θ ^ 4 / sc.T := by
    have h1 : sc.e + (sc.G ^ 2)⁻¹ ≤ 2 / sc.T := by
      rw [show (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T by ring]; linarith
    calc 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 9 * K ^ 2 * (2 / sc.T) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 72 * Θ ^ 4 / sc.T := by rw [w423438]; ring
  have w032394 : 72 * Θ ^ 4 / sc.T ≤ w648824.v670591 sc 2 := by
    unfold w648824.v670591
    set y : ℝ := sc.T ^ ((1 / 3 : ℝ) ^ 2) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos w404670 _
    have w885306 : y ^ 9 = sc.T := by
      rw [hy, ← Real.rpow_mul_natCast w404670.le]; norm_num
    have w791381 : Θ ≤ y := by
      have w004267 : Θ ^ 9 ≤ y ^ 9 := by rw [w885306]; exact (pow_le_pow_right₀ w650868 (by norm_num)).trans w671688
      exact (pow_le_pow_iff_left₀ (by linarith) hy0.le (by norm_num)).1 w004267
    rw [Real.rpow_neg w404670.le, ← hy, div_le_iff₀ w404670, ← w885306]
    have w376869 : Θ ^ 8 ≤ y ^ 8 := pow_le_pow_left₀ (by linarith) w791381 8
    have h4 : 72 * Θ ^ 4 ≤ Θ ^ 8 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    calc 72 * Θ ^ 4 ≤ y ^ 8 := h4.trans w376869
      _ = y⁻¹ * y ^ 9 := by rw [show y ^ 9 = y * y ^ 8 by ring, ← mul_assoc, inv_mul_cancel₀ hy0.ne', one_mul]
  exact v477383.w975957 key w967377 le_rfl (hsum.trans w032394)

end w920300.Filter.w542741
