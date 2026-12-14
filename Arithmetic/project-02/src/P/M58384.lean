import P.M45309
import P.M95348

noncomputable section

namespace w439130.w705092.w494574.w209264

open w541206.w676963
open w541206.w676963 Set Cone w541206
open scoped LaurentSeries

open Filter Topology Metric

namespace w000038

section Maps

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem w919503 (M : v296206 R g n) (ρ : R →+* R') : (M.map ρ).v493246 = ρ ∘ M.v493246 := by
  funext p
  cases p <;> rfl

theorem w011185 {S₀ : Finset ℕ} {C : w569116 R g} (hC : C.w232148 S₀) (ρ : R →+* R')
    (hV : (C.map ρ).v225906) : (C.map ρ).w232148 S₀ := by
  refine ⟨hV, ?_, ⟨?_, ?_⟩, hC.2.2.2⟩
  · intro j w hw
    show ρ (C.c j w) = 0
    rw [hC.2.1 j w hw, map_zero]
  · ext n
    show ρ ((C.f (2 * g)).coeff n) = _
    rw [hC.2.2.1.1, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  · intro h hh hgp
    show ρ ((C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))) = 0
    rw [hC.2.2.1.2 h hh hgp, map_zero]

end Maps

theorem w748343 {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem w936442 {R : Type} [CommRing R] [Algebra ℚ R] (g : ℕ) :
    IsUnit (small g : R) := by
  have h := (w748343 (K := ℚ) g).map (algebraMap ℚ R)
  rwa [map_natCast] at h

section Values

variable {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)

theorem v722519 (n : ℤ) : O.valuation ((s ^ n : Kˣ) : K) = O.valuation (s : K) ^ n := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

theorem w987527 : 0 < O.valuation (s : K) :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 s.ne_zero)

variable {O s}

theorem w549944 (hs : O.valuation (s : K) < 1) (a b : ℤ) :
    O.valuation (s : K) ^ a ≤ O.valuation (s : K) ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (w987527 O s) hs

theorem w032715 (hs : O.valuation (s : K) < 1) {a b : ℤ}
    (h : O.valuation (s : K) ^ a = O.valuation (s : K) ^ b) : a = b :=
  le_antisymm ((w549944 hs b a).1 h.ge) ((w549944 hs a b).1 h.le)

theorem v381339 (hs : O.valuation (s : K) < 1) {ι ι' : Type} {a : ι → K} {b : ι' → K}
    {n n' : ℤ} (ha : w537804 O s a n) (hb : w537804 O s b n')
    (h : ∀ l, ∃ l', O.valuation (a l) ≤ O.valuation (b l')) : n' ≤ n := by
  obtain ⟨l, hl⟩ := ha.2
  obtain ⟨l', hl'⟩ := h l
  have h1 := (hl.symm.le.trans hl').trans (hb.1 l')
  rw [v722519, v722519] at h1
  exact (w549944 hs n n').1 h1

theorem w528871 (hs : O.valuation (s : K) < 1) {ι₀ ι₁ : Type} {a₀ : ι₀ → K} {a₁ : ι₁ → K}
    {n₀ n₁ : ℤ} (h₀ : w537804 O s a₀ n₀) (h₁ : w537804 O s a₁ n₁) (j : ℤ) (m : ℕ) :
    (∀ l', ∃ l, O.valuation (((s ^ j : Kˣ) : K) ^ m * a₁ l') ≤ O.valuation (a₀ l)) ↔
      n₀ ≤ j * m + n₁ := by
  have w573381 : ∀ x, O.valuation (((s ^ j : Kˣ) : K) ^ m * x) =
      O.valuation (s : K) ^ (j * m) * O.valuation x := by
    intro x
    rw [map_mul, map_pow, v722519, ← zpow_natCast, ← zpow_mul]
  rw [← w549944 hs (j * m + n₁) n₀, zpow_add₀ (w987527 O s).ne']
  constructor
  · intro h
    obtain ⟨l', hl'⟩ := h₁.2
    obtain ⟨l, hl⟩ := h l'
    rw [w573381, hl', v722519] at hl
    exact hl.trans ((h₀.1 l).trans_eq (v722519 O s n₀))
  · intro h l'
    obtain ⟨l, hl⟩ := h₀.2
    refine ⟨l, ?_⟩
    rw [w573381, hl, v722519]
    refine le_trans ?_ h
    have h2 := h₁.1 l'
    rw [v722519] at h2
    exact mul_le_mul_right h2 _

theorem w933064 (hs : O.valuation (s : K) < 1) {τ : K →+* K} {M : ℕ}
    (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ M)
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    {ι : Type} {b : ι → K} {n : ℤ} (h : w537804 O s (τ ∘ b) n) : (M : ℤ) ∣ n := by
  obtain ⟨l, hl⟩ := h.2
  simp only [Function.comp_apply] at hl
  have hb : b l ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero, v722519] at hl
    exact (zpow_ne_zero n (w987527 O s).ne') hl.symm
  obtain ⟨k, hk⟩ := hd (b l) hb
  rw [hτ, hk, v722519, v722519, ← zpow_natCast, ← zpow_mul] at hl
  exact ⟨k, by rw [← w032715 hs hl]; ring⟩

theorem w202599 {τ : K →+* K} {m q : ℕ} (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ (m * q))
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    (c : K) (hc : τ c ≠ 0) :
    ∃ n : ℤ, O.valuation (τ c) = O.valuation ((s ^ n : Kˣ) : K) ^ q := by
  have hc' : c ≠ 0 := by
    rintro rfl
    exact hc (map_zero τ)
  obtain ⟨k, hk⟩ := hd c hc'
  refine ⟨k * m, ?_⟩
  rw [hτ, hk, v722519, v722519, zpow_mul, zpow_natCast, ← pow_mul]

end Values

section w930170

variable {X : Type} {σ : ℂ → X} {φ φ' : X → ℝ} {a b : ℝ}

theorem w194239 (h : w253765 σ φ a) (h' : w253765 σ φ' b) :
    w253765 σ (φ - φ') (a - b) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with s h1 h2
  have e : (φ - φ') (σ s) - (a - b) * Real.log (‖s‖ ^ 2) =
      (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (φ' (σ s) - b * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.sub_apply]; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem w604737 (k : ℝ) (h : w253765 σ φ a) : w253765 σ (k • φ) (k * a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨|k| * c, ?_⟩
  filter_upwards [hc] with s h1
  have e : (k • φ) (σ s) - k * a * Real.log (‖s‖ ^ 2) =
      k * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg k)

theorem w893158 (B : ℝ) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Real.log (‖s‖ ^ 2) < B := by
  have hr : 0 < min 1 (Real.exp B) := lt_min one_pos (Real.exp_pos B)
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) (min 1 (Real.exp B)) :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
  rw [mem_ball, dist_zero_right] at hs
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 (by simpa using hs0)
  have w242314 : ‖s‖ < 1 := hs.trans_le (min_le_left _ _)
  have w859240 : ‖s‖ < Real.exp B := hs.trans_le (min_le_right _ _)
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  nlinarith

theorem w814942 (h : w253765 σ φ a) (h' : w253765 σ φ b) : a = b := by
  by_contra hab
  obtain ⟨c, hc⟩ := w194239 h h'
  have hd : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨s, hs1, w344415⟩ := (hc.and (w893158 (-((|c| + 1) / |a - b|)))).exists
  simp only [Pi.sub_apply, sub_self, zero_sub, abs_neg, abs_mul] at hs1
  have hq : 0 < (|c| + 1) / |a - b| := div_pos (by positivity) hd
  have hneg : Real.log (‖s‖ ^ 2) < 0 := by linarith
  rw [abs_of_neg hneg] at hs1
  have h3 : (|c| + 1) / |a - b| * |a - b| = |c| + 1 := div_mul_cancel₀ _ hd.ne'
  nlinarith [le_abs_self c]

end w930170

end w000038

open w000038

theorem w000038 : w128153 := by
  intro hG w121071 w247499 w908336 w147088 w944725 w571516 g n S₀ Q co cell hg hD R _ _ _ M len m k w X _ U ρ hM hm hR
    hU w245098 σ hσ
  obtain ⟨G⟩ := hG.w213674
  obtain ⟨w842082, hs1, hdisc, w462571, w926604⟩ := hG.w474288 G
  obtain ⟨w873201, w401770⟩ := w926604 R (ρ ∘ σ) fun a => ((hG.w586938 k X U hU).1 σ hσ).1 _ (w245098 a)
  have w387345 : 0 < m * small g := Nat.mul_pos hm (Nat.pos_of_ne_zero (Nat.factorial_ne_zero _))
  obtain ⟨w565506, hτ1, w589462⟩ := w462571 (m * small g) w387345
  have w819175 : (M.map w873201).v225906 :=
    (w247499 g n R G.K Unit w873201 M hg (w936442 g) hM.2).1
  obtain ⟨w314287, w595136, w416359, r, C', w551961, w847809⟩ := (hG.w643968 g hg).2 G (M.map w873201).tow569116 w819175.1
  have w821773 : ((M.map w873201).map w416359).v225906 :=
    (w247499 g n G.K G.K Unit w416359 (M.map w873201) hg (w748343 g) w819175).1
  obtain ⟨p, hp⟩ := hG.w308791.1 G.K (Fin r) g n ((M.map w873201).map w416359) C' hg (w748343 g)
    w821773 w847809
  set ρ' : R →+* G.K := w565506.comp (w416359.comp w873201) with w694965
  have hN : 0 < m * small g * w314287 := Nat.mul_pos w387345 w595136
  have w678242 : G.w788159 (ρ ∘ σ) (m * small g * w314287) ρ' := by
    intro a
    show G.ι (w565506 (w416359 (w873201 a))) = _
    rw [hτ1 _ _ (w551961 _ _ (w401770 a))]
    congr 1
    funext s
    simp only [Function.comp, pow_one, ← pow_mul]
  have w792586 := w247499 g n G.K G.K (Fin r) w565506 ((M.map w873201).map w416359) hg (w748343 g) w821773
  have hV' : (M.map ρ').v225906 := w792586.1
  have w285604 : (M.map ρ').w220208 fun a => (⟨C' a, p a⟩ : v296206 G.K g n).map w565506 := w792586.2.2 _ hp
  have w115941 : (M.map ρ').w232148 S₀ := ⟨w011185 hM.1 ρ' hV'.1, hV'⟩
  have hx : (M.map ρ').v493246 ∘ co = ρ' ∘ (M.v493246 ∘ co) := by
    rw [w919503]; rfl
  obtain ⟨w462405, w713276, w298347⟩ := hR G.K ρ'
  have w276842 : Q.w884527 ((M.map ρ').v493246 ∘ co) := by rw [hx]; exact w462405
  obtain ⟨w772228, -, -, -⟩ := w908336 g n S₀ Q co cell hg hD G.K r (M.map ρ') _ w115941 w276842 w285604
  rw [hx] at w772228
  obtain ⟨e, w619103, hS1, hS2⟩ := w147088 g n S₀ Q co cell hg hD G.K r (M.map ρ') _ w115941 w276842 w285604
    G.O G.s hs1 fun a q h => by
      simp only [w919503, Function.comp_apply] at h ⊢
      exact w202599 w589462 hdisc _ h
  rw [hx] at w619103
  obtain ⟨n0, w262360, w121756⟩ := hG.w393748 G R X ρ σ _ len ρ' (w 0) hN w678242 (w713276 0)
  obtain ⟨n1, w831488, w594065⟩ := hG.w393748 G R X ρ σ _ len ρ' (w 1) hN w678242 (w713276 1)
  obtain ⟨w570428, hL2, w087399⟩ := hG.w393748 G R X ρ σ _ len ρ' (w 2) hN w678242 (w713276 2)
  obtain ⟨w074350, w643367, w499744⟩ := hG.w393748 G R X ρ σ _ len ρ' (w 3) hN w678242 (w713276 3)
  have w672845 : ∀ {k : ℤ} {i : Fin 5}, w537804 G.O G.s (ρ' ∘ w i) k → (m : ℤ) ∣ k := by
    intro k i h
    have h' := w933064 (b := fun l => w416359 (w873201 (w i l))) hs1 w589462 hdisc h
    exact dvd_trans ⟨(small g : ℤ), by push_cast; ring⟩ h'
  have w544230 := ((w298347 G.O).2 w772228).1
  have key : ∀ j : ℤ, -e ≤ j ↔ n0 ≤ j * m + n1 := fun j =>
    (w619103 j).symm.trans ((w544230 _).trans (w528871 hs1 w262360 w831488 j m))
  have w578897 := (key (-e)).1 le_rfl
  have w053627 : ¬ n0 ≤ (-e - 1) * m + n1 := fun h => by
    have := (key _).2 h
    omega
  obtain ⟨a0, rfl⟩ := w672845 w262360
  obtain ⟨a1, rfl⟩ := w672845 w831488
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have t1 : a0 - a1 + e ≤ 0 := by
    by_contra hc
    have : (m : ℤ) * 1 ≤ m * (a0 - a1 + e) := mul_le_mul_of_nonneg_left (by omega) hm'.le
    nlinarith
  have t2 : 0 ≤ a0 - a1 + e := by
    by_contra hc
    have : (m : ℤ) * (a0 - a1 + e + 1) ≤ m * 0 := mul_le_mul_of_nonneg_left (by omega) hm'.le
    apply w053627
    nlinarith
  have hdiff : (m : ℤ) * a0 - m * a1 = -e * m := by
    have : a0 - a1 = -e := by omega
    linear_combination (m : ℤ) * this
  have hψ : w253765 σ ((m : ℝ)⁻¹ • (v668546 ρ (w 0) - v668546 ρ (w 1)))
      ((m : ℝ)⁻¹ * (((m : ℤ) * a0 : ℤ) / ((m * small g * w314287 : ℕ) : ℝ) -
        ((m : ℤ) * a1 : ℤ) / ((m * small g * w314287 : ℕ) : ℝ))) :=
    w604737 _ (w194239 w121756 w594065)
  refine ⟨?_, ?_⟩
  · obtain ⟨D, Φ, w675665, w547519, w668883, w967068, w452762⟩ := w944725 g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      w115941 w276842 w285604 G.O G.ev (G.s ^ e) w842082 hS1 hS2
    obtain ⟨M', hMod, h0⟩ := w121071 G g n _ e R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 w678242 w675665 w547519 w668883
    refine ⟨_, e, M', hMod, by rw [h0]; exact w967068, ?_, ?_⟩
    · convert hψ using 1
      have hd' : ((m : ℤ) * a0 : ℝ) - (m : ℤ) * a1 = -e * m := by exact_mod_cast hdiff
      rw [← sub_div]
      push_cast at hd' ⊢
      rw [hd']
      field_simp
    · intro he w140992
      subst he
      have w779249 := w452762 (zpow_zero _) (h0 ▸ w140992)
      rw [hx] at w779249
      obtain ⟨l', hl'⟩ := ((w298347 G.O).2 w772228).2.1 w779249
      have h23 : w570428 = w074350 :=
        le_antisymm (v381339 hs1 w643367 hL2 (w298347 G.O).1) (v381339 hs1 hL2 w643367 fun l => ⟨l', hl' l⟩)
      have h := w194239 w087399 w499744
      rw [h23, sub_self] at h
      exact h
  · intro hθ
    have h23 : w570428 = w074350 := by
      have h := w814942 (w194239 w087399 w499744) hθ
      rw [← sub_div, div_eq_zero_iff] at h
      rcases h with h | h
      · exact_mod_cast sub_eq_zero.1 h
      · exact absurd h (Nat.cast_ne_zero.2 hN.ne')
    have w779249 : Q.w767388 ((M.map ρ').v493246 ∘ co) G.O := by
      rw [hx]
      apply ((w298347 G.O).2 w772228).2.2
      obtain ⟨l', hl'⟩ := w643367.2
      exact ⟨l', fun l => (hL2.1 l).trans (le_of_eq (by rw [h23]; exact hl'.symm))⟩
    obtain ⟨D, Φ, w675665, w547519, w668883, w140992⟩ := w571516 g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      w115941 w276842 w285604 G.O G.ev w842082 w779249
    have w352378 : (M.map ρ').v463352 (D.map G.O.subtype) (G.s ^ (0 : ℤ)) Φ := by
      rw [zpow_zero]; exact w668883
    obtain ⟨M', hMod, h0⟩ := w121071 G g n _ 0 R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 w678242 w675665 w547519 w352378
    exact ⟨_, M', hMod, by rw [h0]; exact w140992⟩

end w439130.w705092.w494574.w209264
