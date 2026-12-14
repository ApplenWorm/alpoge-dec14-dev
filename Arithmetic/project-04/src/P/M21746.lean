module
public import P.M34104
public import P.M11253
public import P.M90333
public import P.M98743
import P.M34984
import P.M37368
import P.M43686
import P.M17096
import P.M60395
import P.M22354
import P.M29293
import P.M09011
import P.M94054
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section w872074

private theorem w386170 : w039463 :=
  w603236 w017905

private theorem w391429 : w207341 := w579555.2.2.2

private lemma w137344 {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

private lemma w999907 {p : ℕ} (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
  rw [← w137344, mul_inv_cancel]
  simp

private lemma w454886 {p : ℕ} (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
  rw [← w137344, inv_mul_cancel]
  simp

private lemma w640495 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ b ≠ 0 := by
  intro h
  apply hb
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, w454886, one_mulVec, mulVec_zero] using this

private lemma w168400 (k : Fin 3) {p : ℕ} [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 2 → ZMod p) (τ : ℍ) :
    w709496 k p b (g • τ) = w709496 k p ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ := by
  have h := w445416 k p g ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ
  rwa [mulVec_mulVec, w999907, one_mulVec] at h

end w872074

section w687158

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma w830758 (x : L) : 0 ≤ w698702 w x ↔ w.valuation L x ≤ 1 := by
  unfold w698702
  by_cases hx : w.valuation L x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma w714523 {x : L} (hx : x ≠ 0) : 0 < w698702 w x ↔ w.valuation L x < 1 := by
  have w713276 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold w698702
  rw [neg_pos, WithZero.log_lt_iff_lt_exp w713276, WithZero.exp_zero]

private lemma w732905 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma w431697 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (n : 𝓞 L)

theorem w082743 {p : ℕ} (hp : p ≠ 0) (w596092 : w698702 w (6 * p : L) = 0) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have w713276 : w.valuation L (6 * p : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp))
  have w911673 : w.valuation L (6 * p : L) = 1 := by
    unfold w698702 at w596092
    rw [← WithZero.exp_log w713276, neg_eq_zero.1 w596092, WithZero.exp_zero]
  have h2 : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast w431697 w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast w431697 w 3
  have w444877 : w.valuation L (3 * p : L) ≤ 1 := by exact_mod_cast w431697 w (3 * p)
  have h2' : w.valuation L (2 : L) = 1 :=
    w732905 h2 w444877 (by rw [← map_mul, show (2 : L) * (3 * p) = 6 * p by ring, w911673])
  have w718733 : w.valuation L (3 * p : L) = 1 :=
    w732905 w444877 h2 (by rw [← map_mul, show (3 * p : L) * 2 = 6 * p by ring, w911673])
  rw [map_mul] at w718733
  exact ⟨h2', w732905 h3 (w431697 w p) w718733,
    w732905 (w431697 w p) h3 (by rw [mul_comm]; exact w718733)⟩

end w687158

theorem w267442 {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ}
    {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} [Fact p.Prime] {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    w012249 p ≤ (w.valuation L).integer.map ι := by
  unfold w012249
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hι := hζ.map_of_injective ι.injective
  have w462571 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one w462571
  refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
  change w.valuation L (ζ ^ i) ≤ 1
  rw [map_pow]
  refine pow_le_one' (not_lt.1 fun h => ?_) _
  have h1 := one_lt_pow' h (Fact.out : p.Prime).ne_zero
  rw [← map_pow, hζ.pow_eq_one, map_one] at h1
  exact lt_irrefl _ h1

section w024565

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v' : Valuation K ℝ≥0}

private lemma w352353 (w855606 : w026095 ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [w855606 x hx, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos, w830758]

private lemma w436622 (w855606 : w026095 ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ < 1 ↔ w.valuation L x < 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [w855606 x hx, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos, w714523 w hx]

private lemma w598749 (w855606 : w026095 ι w K hK v') {x : L} (hx : w.valuation L x = 1) :
    v' ⟨ι x, hK x⟩ = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [w855606 x hx0]
  simp [w698702, hx]

private lemma w080688 (w855606 : w026095 ι w K hK v') {p : ℕ} [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∀ z ∈ w012249 p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (w267442 (ι := ι) (w := w) hζ hz)
  exact ⟨hK y, (w352353 w855606 y).2 hy⟩

private lemma w420745 (w855606 : w026095 ι w K hK v') {p : ℕ} [Fact p.Prime]
    (w596092 : w698702 w (6 * p : L) = 0) (k : Fin 3) : v' (w258430 k p : K) = 1 := by
  obtain ⟨h2, h3, hp⟩ := w082743 w (Fact.out : p.Prime).ne_zero w596092
  have h12 : w.valuation L (12 : L) = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, h2, h3]
    simp
  have hm : w.valuation L (w258430 k p : L) = 1 := by
    simp [w258430, h12, hp]
  have e : (w258430 k p : K) = ⟨ι (w258430 k p : L), hK _⟩ :=
    Subtype.ext (by simp)
  rw [e]
  exact w598749 w855606 hm

end w024565

variable {L : Type} [Field L] [NumberField L]

theorem w314488 (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), w026095 ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → w128397 K p c := by
  have w328628 := w902043 w386170 w202222
  obtain ⟨S₀, w209012, w535596, w009021⟩ := w084695 w445416
    w880639 w328628 w386170 w991363 w391429 p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, w574983, w836371⟩ := w084695 w445416
    w880639 w328628 w386170 w991363 w391429 p (c := 1728)
    (Or.inr rfl)
  have w873088 : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [w535596 s hs, w574983 s hs]
  obtain ⟨K, hK, v', hSK, w855606⟩ := w763244 ι w (S₀ ∪ S₁) (w209012.union hS₁) w873088
  refine ⟨K, hK, v', w855606, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (w009021 γ k a b).1), hSK (Set.mem_union_left _ (w009021 γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (w836371 γ k a b).1),
      hSK (Set.mem_union_right _ (w836371 γ k a b).2)⟩

variable {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {w289135 : L}
  {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

theorem w654559 (hζ : IsPrimitiveRoot ζ p) (w596092 : w698702 w (6 * p : L) = 0)
    (w610478 : ι w289135 = w949631 τ) (w462557 : w.valuation L w289135 ≤ 1) (hξ : ∀ k b, ι (ξ k b) = w709496 k p b τ)
    (k : Fin 3) {b : Fin 2 → ZMod p} (hb : b ≠ 0) : w.valuation L (ξ k b) ≤ 1 := by
  obtain ⟨K, hK, v', w855606, -⟩ := w314488 ι w p
  have h₁ : ∀ b, w709496 k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, w709496 k p b (g • τ) ∈ K := fun g b => by
    rw [w168400]
    exact h₁ _
  have hj : w949631 τ ∈ K := by
    rw [← w610478]
    exact hK _
  have w573381 : v' ⟨_, hj⟩ ≤ 1 := by
    have e : (⟨_, hj⟩ : K) = ⟨ι w289135, hK w289135⟩ := Subtype.ext w610478.symm
    rw [e]
    exact (w352353 w855606 w289135).2 w462557
  obtain ⟨g, hg⟩ := w087711 w445416 w880639 w386170 k K v'
    (w080688 w855606 hζ) (w420745 w855606 w596092 k) h₁ h₀ hj hj w573381 w573381 (by simp)
  have h := (hg _ (w640495 g hb)).1
  have e : (⟨_, h₀ g _⟩ : K) = ⟨ι (ξ k b), hK _⟩ :=
    Subtype.ext (by
      change w709496 k p _ (g • τ) = ι (ξ k b)
      rw [hξ]
      exact w445416 k p g b τ)
  rw [e] at h
  exact (w352353 w855606 _).1 h

private lemma w973950 {c : ℕ} (hc : c = 0 ∨ c = 1728) : w949631 (w130661 c) = c := by
  rcases hc with rfl | rfl
  · rw [w362515, w002640, Nat.cast_zero]
  · have e : w130661 1728 = UpperHalfPlane.I := by simp [w130661]
    rw [e, w308344, Nat.cast_ofNat]

private lemma w398225 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) {A : Subring ℂ}
    (hA : ∀ z ∈ A, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1) {y : ℂ} (hy : y ∈ K) (hint : IsIntegral A y) :
    v' ⟨y, hy⟩ ≤ 1 := by
  let f : A →+* v'.integer :=
    { toFun := fun z => ⟨⟨z, (hA z z.2).1⟩, (hA z z.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Q, w544475, hQ⟩ := hint
  have hint' : IsIntegral v'.integer (⟨y, hy⟩ : K) := by
    refine ⟨Q.map f, w544475.map f, Subtype.val_injective ?_⟩
    change K.subtype (Polynomial.eval₂ (algebraMap v'.integer K) ⟨y, hy⟩ (Q.map f)) = K.subtype 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    exact hQ
  exact (Valuation.integer.integers v').mem_of_integral hint'

theorem w486975 (hp : 7 ≤ p) (hζ : IsPrimitiveRoot ζ p)
    (w596092 : w698702 w (6 * p : L) = 0) (w610478 : ι w289135 = w949631 τ) (hξ : ∀ k b, ι (ξ k b) = w709496 k p b τ)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (w289135 - c) < 1) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (w786965 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) :
    ∃ g U : SL(2, ℤ), U ∈ w270725 c ∧ M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨K, hK, v', w855606, w190627⟩ := w314488 ι w p
  have w014942 := w190627 c hc
  set k := w944130 c with hk
  set τ₀ := w130661 c with w242663
  have w875038 : w949631 τ₀ = c := w973950 hc
  have h₁ : ∀ b, w709496 k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, w709496 k p b (g • τ₀) ∈ K := fun g b => (w014942 g k b b).1
  have hj₁ : w949631 τ ∈ K := by
    rw [← w610478]
    exact hK _
  have w095346 : w949631 τ₀ ∈ K := by
    rw [w875038, ← map_natCast ι c]
    exact hK _
  have w351557 : w.valuation L (c : L) ≤ 1 := w431697 w c
  have w462557 : w.valuation L w289135 ≤ 1 := by
    have e : w289135 = (w289135 - c) + c := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hjc.le w351557)
  have hv₁ : v' ⟨_, hj₁⟩ ≤ 1 := by
    have e : (⟨_, hj₁⟩ : K) = ⟨ι w289135, hK w289135⟩ := Subtype.ext w610478.symm
    rw [e]
    exact (w352353 w855606 _).2 w462557
  have hv₀ : v' ⟨_, w095346⟩ ≤ 1 := by
    have e : (⟨_, w095346⟩ : K) = ⟨ι (c : L), hK _⟩ := Subtype.ext (by simp [w875038])
    rw [e]
    exact (w352353 w855606 _).2 w351557
  have hd : v' (⟨_, hj₁⟩ - ⟨_, w095346⟩) < 1 := by
    have e : (⟨_, hj₁⟩ - ⟨_, w095346⟩ : K) = ⟨ι (w289135 - c), hK _⟩ :=
      Subtype.ext (by simp [w610478, w875038])
    rw [e]
    exact (w436622 w855606 _).2 hjc
  obtain ⟨g, hg⟩ := w087711 w445416 w880639 w386170 k K v'
    (w080688 w855606 hζ) (w420745 w855606 w596092 k) h₁ h₀ hj₁ w095346 hv₁ hv₀ hd
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set w452882 : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with w498175
  have w130818 : G * w452882 = 1 := w999907 g
  have w470049 : ∀ b, b ≠ 0 → w452882 *ᵥ b ≠ 0 := fun b hb => w640495 g⁻¹ hb
  have w451795 : ∀ b, w709496 k p b (g • τ₀) = w709496 k p (w452882 *ᵥ b) τ₀ :=
    fun b => w168400 k g b τ₀
  have hint : ∀ b, b ≠ 0 → w.valuation L (ξ k b) ≤ 1 := by
    intro b hb
    obtain ⟨hle, hlt⟩ := hg b hb
    have e : (⟨ι (ξ k b), hK _⟩ : K) = (⟨_, h₁ b⟩ - ⟨_, h₀ g b⟩) + ⟨_, h₀ g b⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hξ k b)
    have h1 : v' ⟨ι (ξ k b), hK _⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    exact (w352353 w855606 _).1 h1
  have w337904 : ∀ a, a ≠ 0 → v' (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) < 1 := by
    intro a ha
    have e : (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩ : K) = ⟨ι (ξ k (M *ᵥ a) - ξ k a), hK _⟩ :=
      Subtype.ext (by simp [hξ])
    rw [e, w436622 w855606]
    have := hσ _ (hint a ha)
    rwa [w786965] at this
  have w258551 : v' ((6 * p : ℕ) : K) = 1 := by
    obtain ⟨h2, h3, w683248⟩ := w082743 w hp0 w596092
    have hw : w.valuation L ((6 * p : ℕ) : L) = 1 := by
      push_cast
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, map_mul, h2, h3, w683248]
      simp
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    rw [e]
    exact w598749 w855606 hw
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ w270725 c,
      w452882 *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (w452882 *ᵥ a) := by
    intro a ha
    by_contra w713276
    push Not at w713276
    obtain ⟨hne', m, hy⟩ := w956469 w017905
      (w470049 a ha) (w470049 _ (hM a ha)) w713276
    obtain ⟨-, w127064⟩ := hg a ha
    obtain ⟨-, w474289⟩ := hg (M *ᵥ a) (hM a ha)
    rw [← w451795, ← w451795] at hne' hy
    set D : K := ⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₀ g a⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have w862861 : v' D < 1 := by
      have e : D = (⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₁ (M *ᵥ a)⟩) +
          ((⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) + (⟨_, h₁ a⟩ - ⟨_, h₀ g a⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (w337904 a ha) w127064)
      rw [Valuation.map_sub_swap]
      exact w474289
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have w776505 : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (w709496 k p (M *ᵥ a) (g • τ₀) - w709496 k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have w651264 : v' Y ≤ 1 :=
      w398225 v' (w080688 w855606 hζ) Y.2 (by rw [w776505]; exact hy)
    have w227441 : Y * D = ((6 * p : ℕ) : K) ^ m := div_mul_cancel₀ _ hD0
    have w107972 := congrArg v' w227441
    rw [map_mul, map_pow, w258551, one_pow] at w107972
    have hlt : v' Y * v' D < 1 :=
      calc v' Y * v' D ≤ 1 * v' D := mul_le_mul_left w651264 _
        _ < 1 := by rwa [one_mul]
    exact hlt.ne w107972
  have hconj : ∀ U : SL(2, ℤ),
      (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) = G * U.1.map (↑) * w452882 := by
    intro U
    rw [w137344, w137344]
  set μ := (w270725 c).image
    (fun U : SL(2, ℤ) => (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)) with hμ
  have hcard : μ.card ≤ 6 := Finset.card_image_le.trans (w542371 c)
  obtain ⟨U', w083191, hMU⟩ := w253973 p μ M 1 hp hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (w351488 c), by simp [ha]⟩
    · obtain ⟨U, hU, w639430⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← w639430, mulVec_mulVec, w130818,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 w083191
  exact ⟨g, U, hU, by rw [hMU, Matrix.mul_one]⟩

end w387988.v622112
