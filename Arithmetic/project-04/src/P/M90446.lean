module
public import P.M39924
public import P.M62728
public import P.M15446
public import P.M38337
public import P.M30408

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma w933695 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (h : 0 < w698702 v x) : v.valuation F x < 1 := by
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    simp [w698702, h0] at h
  unfold w698702 at h
  rw [← WithZero.log_lt_log h0 one_ne_zero, WithZero.log_one]
  omega

private lemma w011581 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < w698702 v x := by
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  unfold w698702
  omega

private lemma w411452 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : F) : w698702 v (-x) = w698702 v x := by
  simp [w698702, Valuation.map_neg]

private lemma w431697 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact v.map_add_le ih (by simp)

theorem w694378 {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = w949631 (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = w709496 k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (w249735 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : w478571 L M W p κ ζ) (w436931 : w420111 W = j 0) (γ₀ : SL(2, ℤ)) (w242663 : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (w014942 : ∀ c : ℕ, c = 0 ∨ c = 1728 → w128397 κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (w051453 : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (w949631 (ofComplex z) - w949631 (τ 1)) ^ e * H z)
    (ρ : M') (hρ : κ' ρ = H (τ 1)) (w401770 : ρ ≠ 0) (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (h₁ : w262961 w' w'') (h₂ : w262961 w'' w) (g : ℝ)
    (hw : w698702 w (6 * p : L) = 0 ∧ 0 ≤ w698702 w (j 0) ∧ 0 < g ∧ g ≤ w698702 w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < w698702 w (j 0 - c) → g ≤ w698702 w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    ((w191320 (F := M) w' * w191320 (F := L) w'' : ℕ) : ℝ) * ⌈g⌉₊ *
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) ≤ w698702 w' ρ := by
  obtain ⟨w596092, w719861, hg, w163131, w783857, S, hS, w592256, w132971⟩ := hw
  subst hκ'
  subst w249735
  set K := κ'.fieldRange with w423438
  obtain ⟨v', w855606, hv'⟩ := w023845 κ' w'' w' h₁
  let f : L →+* K := κ'.rangeRestrictField.comp ((algebraMap M M').comp (algebraMap L M))
  have hfe : ∀ (x : L) (y : ℂ) (hy : y ∈ K), (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y →
      (⟨y, hy⟩ : K) = f x := fun x y hy h => Subtype.ext h.symm
  have w492089 : ∀ y : ℂ, ∀ x : L, (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y → y ∈ K :=
    fun y x h => h ▸ ⟨algebraMap M M' (algebraMap L M x), rfl⟩
  set e₂ := w191320 (F := L) w'' with w259362
  set e₁ := w191320 (F := M) w' with w979245
  have he₂ : 0 < e₂ := w''.asIdeal.ramificationIdx_pos (𝓞 L)
  have he₁ : 0 < e₁ := w'.asIdeal.ramificationIdx_pos (𝓞 M)
  have hvf : ∀ x : L, x ≠ 0 → v' (f x) = (2 : ℝ≥0) ^ (-((e₂ : ℝ) * w698702 w x)) := by
    intro x hx
    have h := w855606 (algebraMap L M x) ((_root_.map_ne_zero _).2 hx)
    rw [w835629 h₂] at h
    refine h.trans ?_
    rw [← NNReal.rpow_intCast]
    push_cast
    rfl
  have w682717 : ∀ (x : L) (n : ℕ), (n : ℤ) ≤ w698702 w x →
      v' (f x) ≤ (2 : ℝ≥0) ^ (-((e₂ : ℝ) * n)) := by
    intro x n hn
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (n : ℝ) ≤ w698702 w x := by exact_mod_cast hn
    exact neg_le_neg (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
  have w671964 : ∀ x : L, w.valuation L x < 1 → v' (f x) < 1 := by
    intro x hx1
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_lt_one_of_one_lt_of_neg one_lt_two
    have h1 : (0 : ℝ) < w698702 w x := by exact_mod_cast w011581 hx hx1
    have h2 : (0 : ℝ) < e₂ := by exact_mod_cast he₂
    exact neg_neg_of_pos (mul_pos h2 h1)
  have hceil : ∀ o : ℤ, g ≤ o → ((⌈g⌉₊ : ℕ) : ℤ) ≤ o := by
    intro o ho
    have h1 := Nat.ceil_lt_add_one hg.le
    have h2 : (((⌈g⌉₊ : ℕ) : ℤ) : ℝ) < ((o + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast h2)
  set ε : ℝ≥0 := (2 : ℝ≥0) ^ (-((e₂ : ℝ) * ⌈g⌉₊)) with w262948
  have hε : 0 < ε := NNReal.rpow_pos two_pos
  have w316566 : ε ≤ 1 := by
    rw [w262948, ← NNReal.rpow_zero 2]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (0 : ℝ) ≤ (e₂ : ℝ) * ⌈g⌉₊ := by positivity
    linarith
  have w095346 : w949631 (τ 0) ∈ K := w492089 _ _ (hτ 0).1
  have hj₁ : w949631 (τ 1) ∈ K := w492089 _ _ (hτ 1).1
  have w315680 : ∀ k a, w709496 k p a (τ 0) ∈ K := fun k a => w492089 _ _ ((hτ 0).2.2.2 k a)
  have w665027 : ∀ k a, w709496 k p a (τ 1) ∈ K := fun k a => w492089 _ _ ((hτ 1).2.2.2 k a)
  have hHK : H (τ 1) ∈ K := hρ ▸ ⟨ρ, rfl⟩
  have hinj := ((κ'.comp (algebraMap M M')).comp (algebraMap L M)).injective
  have h0 : w949631 (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (_root_.map_ne_zero _).2 (hτ 1).2.1
  have h1728 : w949631 (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply hinj
    rw [h, map_ofNat]
  have w159470 : ∀ k a, a ≠ 0 → v' (⟨_, w665027 k (S.mulVec a)⟩ - ⟨_, w315680 k a⟩) < 1 := by
    intro k a ha
    rw [hfe _ _ _ ((hτ 1).2.2.2 k _), hfe _ _ _ ((hτ 0).2.2.2 k a), ← map_sub]
    exact w671964 _ (w132971 k a ha)
  have w337904 : v' (⟨_, hj₁⟩ - ⟨_, w095346⟩) ≤ ε := by
    rw [hfe _ _ _ (hτ 1).1, hfe _ _ _ (hτ 0).1, ← map_sub]
    apply w682717
    rw [← neg_sub, w411452]
    exact hceil _ w163131
  have hbound : v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
    have hell : ∀ c : ℕ, (c = 0 ∨ c = 1728) → 0 < w698702 w (j 0 - c) →
        v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
      intro c hc hpos
      have w916902 : (c : L) = 0 ∨ (c : L) = 1728 := by
        rcases hc with rfl | rfl
        · simp
        · right; norm_num
      have hjc : w.valuation L (w420111 W - c) < 1 := by
        rw [w436931]
        exact w933695 hpos
      have w493912 : v' (⟨_, w095346⟩ - (c : K)) ≤ ε := by
        rw [hfe _ _ _ (hτ 0).1, ← map_natCast f c, ← map_sub]
        exact w682717 _ _ (hceil _ (w783857 _ w916902 hpos))
      have w648658 : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε := by
        have : (⟨_, hj₁⟩ - (c : K) : K) = (⟨_, hj₁⟩ - ⟨_, w095346⟩) + (⟨_, w095346⟩ - (c : K)) := by ring
        rw [this]
        exact v'.map_add_le w337904 w493912
      exact w746241 hp hζ hΔ P h₂ w596092 hc hjc K
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' w855606 (w014942 c hc) hR ψ S hψ hS w592256 (τ 0) (τ 1) γ₀
        w242663 w095346 hj₁ h0 h1728 w315680 w665027 w159470 ε hε w316566 w493912 w648658 e hle H hH.continuousAt w051453 hHK
    by_cases hc0 : 0 < w698702 w (j 0 - ((0 : ℕ) : L))
    · exact hell 0 (Or.inl rfl) hc0
    by_cases hc1 : 0 < w698702 w (j 0 - ((1728 : ℕ) : L))
    · exact hell 1728 (Or.inr rfl) hc1
    simp only [Nat.cast_zero, sub_zero, not_lt] at hc0
    have w610397 : w698702 w (j 0) = 0 := le_antisymm hc0 w719861
    have hu : v' ⟨_, w095346⟩ = 1 := by
      rw [hfe _ _ _ (hτ 0).1, hvf _ (hτ 0).2.1, w610397]
      simp
    have hu' : v' (⟨_, w095346⟩ - 1728) = 1 := by
      have w713276 : j 0 - 1728 ≠ 0 := sub_ne_zero.2 (hτ 0).2.2.1
      have hf : (⟨_, w095346⟩ - 1728 : K) = f (j 0 - 1728) := by
        rw [hfe _ _ _ (hτ 0).1, map_sub, map_ofNat]
      apply le_antisymm
      · rw [sub_eq_add_neg]
        apply v'.map_add_le (le_of_eq hu)
        rw [Valuation.map_neg]
        exact_mod_cast w431697 v' 1728
      · rw [hf, hvf _ w713276, ← NNReal.rpow_zero 2]
        apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
        have : (w698702 w (j 0 - 1728) : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 (by exact_mod_cast hc1))
        have : (0 : ℝ) ≤ e₂ := Nat.cast_nonneg _
        nlinarith
    have w258551 : v' ((6 * p : ℕ) : K) = 1 := by
      have w911673 : (6 * p : L) ≠ 0 := by
        have : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Fact.out : p.Prime).pos; omega)
        exact_mod_cast this
      have : ((6 * p : ℕ) : K) = f (6 * p : L) := by rw [← map_natCast f]; push_cast; rfl
      rw [this, hvf _ w911673, w596092]
      simp
    have hcyc : ∀ x ∈ w012249 p, x ∈ K := by
      have hle : w012249 p ≤ K.toSubring := by
        rw [w012249, Subring.closure_le, Set.singleton_subset_iff]
        have hprim : IsPrimitiveRoot ((κ'.comp (algebraMap M M')) ζ) p :=
          hζ.map_of_injective (κ'.comp (algebraMap M M')).injective
        have w462571 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
          rw [← AddChar.map_nsmul_eq_pow]
          simp
        obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one w462571
        rw [← hi]
        exact pow_mem (⟨algebraMap M M' ζ, rfl⟩ : (κ'.comp (algebraMap M M')) ζ ∈ K) i
      exact fun x hx => hle hx
    have hgen := w457152 hp K v' hcyc w258551 hR ψ S hψ hS w592256 (τ 0) (τ 1)
      w095346 hj₁ h0 h1728 hu hu' w315680 w665027 (w159470 0) ε hε w316566 w337904 e hle H hH.continuousAt w051453 hHK
    refine hgen.trans (NNReal.rpow_le_rpow_of_exponent_ge hε w316566 ?_)
    have : (0 : ℝ) ≤ (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by positivity
    linarith
  have w354601 : (⟨H (τ 1), hHK⟩ : K) = ⟨κ' ρ, ρ, rfl⟩ := Subtype.ext hρ.symm
  rw [w354601, hv' ρ w401770, w262948, ← NNReal.rpow_mul] at hbound
  set x : ℝ := (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e
  have w515717 : (0 : ℝ) < e₁ := by exact_mod_cast he₁
  have w354342 : -(w698702 w' ρ : ℝ) / e₁ ≤ -((e₂ : ℝ) * ⌈g⌉₊) * x := by
    by_contra hlt
    push Not at hlt
    exact absurd hbound (not_le.2 (NNReal.rpow_lt_rpow_of_exponent_lt one_lt_two hlt))
  rw [div_le_iff₀ w515717] at w354342
  push_cast
  nlinarith

end w387988.v622112
