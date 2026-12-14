module
public import P.M57101

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

private lemma w483737 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (w573381 : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w573381 _ _).trans (max_le ih (by simp))

private lemma w628446 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (w573381 : IsNonarchimedean v) {a b : K} (h : v b < v a) : v (a + b) = v a := by
  refine le_antisymm ((w573381 a b).trans (max_le le_rfl h.le)) ?_
  have h1 := w573381 (a + b) (-b)
  rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h1
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.mpr h)

private lemma w193146 {F K : Type} [Field F] [Field K] [Algebra F K] (j : F) :
    (w937355 j).baseChange K = w937355 (algebraMap F K j) := by
  ext <;> simp [w937355, WeierstrassCurve.baseChange, map_div₀, map_ofNat]

private lemma w448590 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (w573381 : IsNonarchimedean v) {t : K} (ht : 1 < v t) :
    w689465 v (w937355 t) ∧ v (w937355 t).b₈ = (v t)⁻¹ := by
  have hd : v (t - 1728) = v t := by
    rw [sub_eq_add_neg]
    refine w628446 w573381 ?_
    rw [AbsoluteValue.map_neg]
    exact lt_of_le_of_lt (by exact_mod_cast w483737 w573381 1728) ht
  have hvt : 0 < v t := one_pos.trans ht
  have w579870 : t - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact hvt.ne hd
  have hd' : v (t - 1728 + 1296) = v t := by
    rw [w628446 w573381, hd]
    rw [hd]
    exact lt_of_le_of_lt (by exact_mod_cast w483737 w573381 1296) ht
  have w960011 : (w937355 t).b₈ = -(t - 1728 + 1296) / (t - 1728) ^ 2 := by
    simp only [w937355, WeierstrassCurve.b₈]
    field_simp
    ring
  have w484597 : v (w937355 t).b₈ = (v t)⁻¹ := by
    rw [w960011, map_div₀, AbsoluteValue.map_neg, map_pow, hd', hd]
    field_simp
  have w552430 : v (72 : K) ≤ 1 := by exact_mod_cast w483737 w573381 72
  have h4 : v (4 : K) ≤ 1 := by exact_mod_cast w483737 w573381 4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, w484597⟩
  · simp [w937355, WeierstrassCurve.b₂]
  · have : (w937355 t).b₄ = -72 / (t - 1728) := by
      simp only [w937355, WeierstrassCurve.b₄]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, w484597, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) w552430
  · have : (w937355 t).b₆ = -4 / (t - 1728) := by
      simp only [w937355, WeierstrassCurve.b₆]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, w484597, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) h4
  · rw [w484597]
    exact inv_lt_one_of_one_lt₀ ht
  · intro h
    rw [h, map_zero] at w484597
    exact (inv_pos.mpr hvt).ne w484597

private lemma w364095 {F : Type} [Field F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ x, v (σ x) = v x) (Q : w316265 W) :
    w824528 v (W.baseChange (AlgebraicClosure F)) (w465311 W σ Q) =
      w824528 v (W.baseChange (AlgebraicClosure F)) Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    simp only [w824528, w465311, Affine.Point.map_some, Affine.Point.xRep_some]
    simp [hσ]

private lemma w577321 {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) {s : ℤ} (hs : s = 1 ∨ s = -1) (P : W.toAffine.Point) :
    w824528 v W (s • P) = w824528 v W P := by
  rcases hs with rfl | rfl
  · rw [one_smul]
  · simp [w824528]

private lemma w062973 {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (u : Fin 2 → ZMod p)
    (h : ∀ a, (∃ c : ZMod p, G a - a = c • u) ∨ ∃ c : ZMod p, G a + a = c • u) :
    ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧ ∀ a, ∃ c : ZMod p, G a = s • a + c • u := by
  set S := Submodule.span (ZMod p) {u}
  have hmem : ∀ x, x ∈ S ↔ ∃ c : ZMod p, x = c • u := fun x => by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have h' : ∀ a, G a - a ∈ S ∨ G a + a ∈ S := fun a => by
    rcases h a with hc | hc
    · exact Or.inl ((hmem _).2 hc)
    · exact Or.inr ((hmem _).2 hc)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have w446195 : ∀ x, (2 : ZMod p) • x ∈ S → x ∈ S := fun x hx => by
    have := S.smul_mem (2 : ZMod p)⁻¹ hx
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∉ S := by
    by_contra w264725
    push Not at w264725
    obtain ⟨c₀, h₀⟩ := (hmem _).1 (w264725 (Pi.single 0 1))
    obtain ⟨c₁, h₁⟩ := (hmem _).1 (w264725 (Pi.single 1 1))
    have w614099 := congrFun h₀ 0
    have w704676 := congrFun h₀ 1
    have w341140 := congrFun h₁ 1
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at w614099 w704676 w341140
    rw [Pi.single_eq_of_ne (by decide)] at w704676
    have hc₀ : c₀ ≠ 0 := by
      rintro rfl
      simp at w614099
    have hu1 : u 1 = 0 := (mul_eq_zero.mp w704676.symm).resolve_left hc₀
    rw [hu1, mul_zero] at w341140
    exact one_ne_zero w341140
  have w690464 : G u ∈ S := by
    rcases h' u with hu | hu
    · have := S.add_mem hu (Submodule.mem_span_singleton_self u)
      rwa [sub_add_cancel] at this
    · have := S.sub_mem hu (Submodule.mem_span_singleton_self u)
      rwa [add_sub_cancel_right] at this
  have w707638 : ∀ x ∈ S, G x ∈ S := fun x hx => by
    obtain ⟨c, rfl⟩ := (hmem _).1 hx
    rw [show G (c • u) = c • G u from ZMod.map_smul G c u]
    exact S.smul_mem c w690464
  rcases h' a₀ with h0 | h0
  · refine ⟨1, Or.inl rfl, fun a => ?_⟩
    suffices hs : G a - a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.sub_mem (w707638 a ha) ha
    rcases h' a with h1 | h1
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha
      apply w446195
      have : (2 : ZMod p) • a = (G a + a) + (G a₀ - a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha₀
      apply w446195
      have : (2 : ZMod p) • a₀ = (G (a + a₀) + (a + a₀)) - (G a + a) - (G a₀ - a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0
  · refine ⟨-1, Or.inr rfl, fun a => ?_⟩
    suffices hs : G a + a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [neg_one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.add_mem (w707638 a ha) ha
    rcases h' a with h1 | h1
    swap
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha₀
      apply w446195
      have : (2 : ZMod p) • a₀ = (G a - a) + (G a₀ + a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha
      apply w446195
      have : (2 : ZMod p) • a = (G (a + a₀) + (a + a₀)) - (G a - a) - (G a₀ + a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0

private lemma w747659 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) : p • a = 0 := by
  ext i
  simp [nsmul_eq_mul]

private lemma w555949 {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ w316265 W}
    (he₀ : w900482 W p e₀)
    (he : w900482 W p e) :
    (Finset.univ.erase 0).image e₀ = (Finset.univ.erase 0).image e := by
  have key : ∀ e' : (Fin 2 → ZMod p) →+ w316265 W, w900482 W p e' →
      ∀ T, T ∈ (Finset.univ.erase 0).image e' ↔ T ≠ 0 ∧ p • T = 0 := by
    intro e' w681963 T
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun h => ha (w681963.1 (by rw [h, map_zero])), ?_⟩
      rw [← map_nsmul, w747659, map_zero]
    · rintro ⟨hT, hpT⟩
      obtain ⟨a, rfl⟩ := w681963.2 T hpT
      exact ⟨a, fun h => hT (by rw [h, map_zero]), rfl⟩
  ext T
  rw [key e₀ he₀, key e he]

private lemma w340919 {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ w316265 W}
    (he₀ : w900482 W p e₀)
    (he : w900482 W p e) (f : w316265 W → AlgebraicClosure F) :
    ∏ a ∈ Finset.univ.erase 0, f (e₀ a) = ∏ a ∈ Finset.univ.erase 0, f (e a) := by
  rw [← Finset.prod_image (f := f) (g := e₀) (by intro x _ y _ hxy; exact he₀.1 hxy),
    ← Finset.prod_image (f := f) (g := e) (by intro x _ y _ hxy; exact he.1 hxy),
    w555949 he₀ he]

private lemma v142292 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (show 1 < Ideal.absNorm w.asIdeal by omega)

theorem w127077 : w813965 := by
  intro w431674 w465796 w629000 w570446 w338584 w703352 F _ _ W p _ w e hΔ w729210 hwp he w937357
  obtain ⟨v, D, w889214⟩ := w431674 F w
  obtain ⟨hna, -, w498977, w232496, -⟩ := id w889214
  have hp : p.Prime := Fact.out
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have w365514 : 0 < w698702 w (p : F) := by
    have h0 : w.valuation F (p : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
    have h1 : WithZero.log (w.valuation F (p : F)) <
        WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
      (WithZero.log_lt_log h0 one_ne_zero).mpr hwp
    simp only [WithZero.log_one] at h1
    simp only [w698702]
    omega
  have hP : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (5 : ℤ) ≤ p := by exact_mod_cast w729210
    nlinarith
  have w151207 : w698702 w (w420111 W) < 0 := by
    by_contra h
    push Not at h
    nlinarith
  have hj0 : w420111 W ≠ 0 := by
    intro h
    rw [h] at w151207
    simp [w698702] at w151207
  set q : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with w603913
  have hq : 1 < q := v142292 w
  have w361038 : v (algebraMap F _ (w420111 W)) = q ^ (-w698702 w (w420111 W)) := w498977 _ hj0
  have w249587 : 1 < v (algebraMap F _ (w420111 W)) := by
    rw [w361038]
    exact one_lt_zpow₀ hq (by omega)
  have hvp : v (p : AlgebraicClosure F) = q ^ (-w698702 w (p : F)) := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
    exact w498977 _ hp0
  have w764748 : v (p : AlgebraicClosure F) < 1 := by
    rw [hvp]
    exact zpow_lt_one_of_neg₀ hq (by omega)
  have w548562 : w420111 W ≠ 1728 := by
    intro h
    have h1 := w483737 hna 1728
    rw [h, map_ofNat] at w249587
    push_cast at h1
    linarith
  obtain ⟨-, -, φ, w483415, w782070⟩ := w629000 F W hΔ hj0 w548562
  have w925635 : w689465 v ((w937355 (w420111 W)).baseChange (AlgebraicClosure F)) ∧
      v ((w937355 (w420111 W)).baseChange (AlgebraicClosure F)).b₈ =
        (v (algebraMap F _ (w420111 W)))⁻¹ := by
    rw [w193146]
    exact w448590 hna w249587
  set e' : (Fin 2 → ZMod p) →+ w316265 (w937355 (w420111 W)) :=
    φ.toAddMonoidHom.comp e with w142786
  have w681963 : Function.Injective e' := φ.injective.comp he.1
  have w800681 : ∀ a, a ≠ 0 → addOrderOf (e a) = p := fun a ha => by
    rw [addOrderOf_injective e he.1 a]
    exact addOrderOf_eq_prime (w747659 a) ha
  have w502249 : ∀ a, a ≠ 0 →
      (∀ c : ZMod p,
        w824528 v ((w937355 (w420111 W)).baseChange (AlgebraicClosure F)) (e' (c • a)) = 1) →
      v (algebraMap F _ (w420111 W)) ^ (p - 1) ≤
        v (w546650 (W.baseChange (AlgebraicClosure F)) p (e a)) := by
    intro a ha hpos
    have w472461 : addOrderOf (e' a) = p := by
      rw [addOrderOf_injective e' w681963 a]
      exact addOrderOf_eq_prime (w747659 a) ha
    have h := w338584 (AlgebraicClosure F) v
      ((w937355 (w420111 W)).baseChange (AlgebraicClosure F)) p (e' a) hna
      w925635.1 hp w729210 w764748 w472461 (fun k => by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact hpos _)
    rw [w782070 p (e a) (w800681 a ha)]
    rw [w925635.2, inv_pow] at h
    have w842435 : 0 < v (algebraMap F _ (w420111 W)) ^ (p - 1) := by positivity
    rw [le_mul_inv_iff₀ w842435, one_mul] at h
    exact h
  rcases w570446 (AlgebraicClosure F) v ((w937355 (w420111 W)).baseChange (AlgebraicClosure F)) p e'
    hna w925635.1
    (by omega) w681963 with w264725 | ⟨u, hu, w706694, w789555⟩
  · exfalso
    obtain ⟨e₀, he₀, w728137⟩ := w703352 F W p hΔ (by omega)
    rw [w340919 he₀ he] at w728137
    have w573381 := congrArg v w728137
    rw [map_one, map_mul, map_pow, map_prod] at w573381
    have hb : ∀ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
        v (algebraMap F _ (w420111 W)) ^ (p - 1) ≤
          v (w546650 (W.baseChange (AlgebraicClosure F)) p (e a)) :=
      fun a ha => w502249 a (Finset.ne_of_mem_erase ha) (fun c => w264725 _)
    have hle := Finset.prod_le_prod₀ (fun a _ => by positivity) hb
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
    have w400025 := mul_le_mul_of_nonneg_left hle
      (by positivity : (0 : ℝ) ≤ v (p : AlgebraicClosure F) ^ (12 * (p - 1)))
    rw [w573381, hvp, w361038, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (by positivity)] at w400025
    have w354342 : 0 < -w698702 w (p : F) * ((12 * (p - 1) : ℕ) : ℤ) +
        -w698702 w (w420111 W) * (((p - 1) * (p ^ 2 - 1) : ℕ) : ℤ) := by
      have h1 : 1 ≤ p := by omega
      have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      have h3 : (0 : ℤ) < (p : ℤ) - 1 := by
        have : (5 : ℤ) ≤ p := by exact_mod_cast w729210
        omega
      nlinarith
    exact absurd w400025 (not_le.mpr (one_lt_zpow₀ hq w354342))
  · refine ⟨v, D, u, w889214, hu, w502249 u hu w706694, ?_,
      fun ζ hζ => w465796 F w p v D ζ hp w889214 hwp hζ⟩
    intro σ hσ
    have w346909 := w232496 σ hσ
    obtain ⟨s, hs, w398641⟩ := w483415 σ
    have w796801 : ∀ a, ∃ b, e b = w465311 W σ (e a) := fun a => by
      obtain ⟨b, hb⟩ := he.2 (w465311 W σ (e a)) (by
        rw [← map_nsmul, ← map_nsmul, w747659, map_zero, map_zero])
      exact ⟨b, hb⟩
    choose g hg using w796801
    let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := g
        map_zero' := he.1 (by rw [hg, map_zero, map_zero])
        map_add' := fun a b => he.1 (by rw [map_add, hg, hg, hg, map_add, map_add]) }
    have hpos : ∀ a,
        w824528 v ((w937355 (w420111 W)).baseChange (AlgebraicClosure F)) (e' (g a)) =
        w824528 v ((w937355 (w420111 W)).baseChange (AlgebraicClosure F)) (e' a) := fun a => by
      change w824528 _ _ (φ (e (g a))) = w824528 _ _ (φ (e a))
      rw [hg, w398641, w577321 _ _ hs, w364095 (w937355 (w420111 W)) v σ w346909]
    obtain ⟨s', hs', hG⟩ := w062973 (by omega) G u (fun a => w789555 (g a) a (hpos a))
    refine ⟨s', hs', fun a => ?_⟩
    obtain ⟨c, hc⟩ := hG a
    exact ⟨c, by rw [← hg]; exact congrArg e hc⟩

end w387988
