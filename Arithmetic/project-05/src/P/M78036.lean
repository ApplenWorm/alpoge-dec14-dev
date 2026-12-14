module
public import P.M48281
public import P.M12979
public import P.M16663
public import P.M70312
public import P.M12010
public import P.M49865
public import P.M89633
public import P.M33854
public import P.M19478
public import P.M23004
public import P.M15438
public import P.M89336
public import P.M07371
public import P.M89840
public import P.M51561
public import P.M90320
public import P.M67154
public import P.M78116
public import P.M71255

@[expose] public section

noncomputable section
namespace w439130.w966260.v534810.w191466
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w966260.Core w439130.w966260.w738162 w439130.w966260.w738162.w187519

theorem w737528 {J X w234309 : ℝ} {k k' l D₀ c s C₁ W A dg : ℕ} (hk : 0 < k)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (hk' : 1 ≤ k') (w632629 : 0 ≤ J)
    (w619423 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * w234309 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (w234309 + (dg : ℝ) ^ 2) := by
  have w464261 := w152924 J X w234309 k k' _ D₀ c s C₁ W A dg hk rfl hk' w632629 w619423 hE hX
  have more := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hl)
    ((div_nonneg w632629 (Nat.cast_nonneg k)).trans hX)
  linarith

theorem w259978 (w491196 : w915604) (hM : w784899) {γ Φ B : Type} [Fintype B] {s : ℕ} (𝓜 : v827334 γ s Φ B)
    {k c D₀ C₁ l W dg C A k' κ m J₀ J₁ : ℕ} (hs : 0 < s) (hk : 0 < k) (w547309 : 0 < W)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (w375690 : k ≤ dg) (hA : W + C * (4 * W + 1) ≤ A)
    (hk' : k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W ≤ k') (hJ₁ : J₀ + (D₀ + W + A * dg ^ 2 + A + 1) ≤ J₁)
    (w991390 : ∀ (J : ℝ) (cp : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), 1 ≤ J →
      (∀ g, v023688 (cp g) ≤ J) → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → w294026 cp t 𝓜.dl ≠ 0 →
      w634623 cp (fun i => (t i : L)) ϑ 𝓜.W = 0 →
      ∃ v : ℤ, v ≠ 0 ∧ v023688 v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val cp t ϑ a) ∧
        ∀ τ : L →+* ℂ, ‖τ (𝓜.val cp t ϑ a)‖ ≤ Real.exp (C₁ * J))
    (𝒜 : w241067 B s A → w891346 γ Φ B s A) (w997302 : ∀ w379032, (𝒜 w379032).inf = w379032)
    (h𝒜 : ∀ w379032, w950545 𝓜 l c W D₀ (𝒜 w379032))
    (w092569 : ∀ w379032 cp, 𝓜.w165908 cp → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : v129527 (w080701.w702044 p) fun _ : Fin s => 2 ^ l + 1)
        (R : w241067 B s A → v129527 (w080701.w702044 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ w271546 p _ _ 1 (4 * W : ℕ) ∧ ∀ f, R f ∈ w271546 p _ _ 1 (D₀ + 4 * W : ℕ) ∧
          R f ∈ w271546 p _ _ (Sum.elim 0 1) (4 * W : ℕ) ∧ (𝒜 w379032).w042895 cp p (2 ^ l + 1) f Q₀ (R f))
    (w417636 : ∀ w379032, w902329 (𝒜 w379032) dg (2 ^ l + 1) C (4 * W) k' κ m J₀ J₀) : w382122 𝓜 k κ m J₁ J₁ := by
  intro J cp t E w513829 hQ w013541 ht hdl hsep hE w089491 L _ _ _ ϑ w β τ βi hcard w406011 w954773 w074644 hw w169087
  have w159769 : ∀ x : ℤ, 0 ≤ v023688 x := fun x => Real.log_nonneg (le_max_left _ _)
  have w619423 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J :=
    le_trans (by exact_mod_cast (show D₀ + W + A * dg ^ 2 ≤ J₁ by omega)) w513829
  have w146387 : (1 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show 1 ≤ J₁ by omega)
  have w769255 : (A : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show A ≤ J₁ by omega)
  have hJ₀ : (J₀ : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show J₀ ≤ J₁ by omega)
  have hJ1 : (1 : ℝ) ≤ J := w146387.trans w513829
  have w632629 : (0 : ℝ) ≤ J := zero_le_one.trans hJ1
  have w193632 : ∀ g, v023688 (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right w146387 (w159769 (cp g))) (hQ g)
  have w120795 : (A : ℝ) * v023688 E ≤ J := (mul_le_mul_of_nonneg_right w769255 (w159769 E)).trans w089491
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have w804183 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have w392850 : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have w790177 : w294026 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [w836545]
    exact_mod_cast hdl
  obtain ⟨-, hinv, w432456, -, -⟩ := w013541 L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr w790177) w074644 (fun f => by rw [v827334.val]; field_simp)
  have w067474 : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, w961853, w087302, w684916⟩ := w991390 J cp t L ϑ hJ1 w193632 ht hdl w074644
  obtain ⟨a, Ps, cls, w379032, ha, hPs, w394419, hfi, hineq⟩ := w491196 Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.w353116 w β τ βi v E ((C₁ : ℝ) * J) hs w547309 hA w961853 hE w087302
    (fun y => ⟨(hinv y).1, (w684916 y).1, (w684916 y).2 τ⟩) hw
  beta_reduce at w394419 hfi hineq
  obtain ⟨w652731, w608196, hnone, hsome, -⟩ := h𝒜 w379032
  have w483853 := fun f => w387796 (h𝒜 w379032) cp t a ϑ w790177 (fun n => (ha n).1) f
  have hif : ∀ f : w241067 B s A, (if (𝒜 w379032).w598983 f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 w379032).w598983 f
    · simp [(w652731 f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(w652731 f).mpr h0] at hb
      simp [this]
  refine w417636 w379032 J cp (Sum.elim t a) 1 ?_ ?_ (w453248 (h𝒜 w379032) w013541) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans w375690) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hJ₀.trans w513829
  · exact fun g => (mul_le_mul_of_nonneg_right hJ₀ (w159769 _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' w632629)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right w392850 w632629
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, w000881⟩ := h𝒜 w379032
    obtain ⟨hD, -⟩ := w000881 cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, w828788]
      exact hsep _
  · exact (le_of_eq (by simp [v023688] : v023688 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) w632629)
  · rw [w608196, w828788]
    exact w406011
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, w828788]
      exact w954773 _
  · rw [w608196, w187519.w423530]
    exact w074644
  · intro f
    rw [(w483853 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (w067474 _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (w684916 (𝓜.fr 𝓜.root i)).1
      rw [w432456 i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact w931416 w961853 (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (w663966 hM w961853 hPs).trans (w087302.trans (mul_le_mul_of_nonneg_right w804183 w632629))
  · intro q hq
    obtain ⟨hβ, w590955, w365556⟩ := w394419 q hq
    have hyz := (w483853 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) w590955
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, w745764⟩ := w365556 ((w652731 (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(w483853 (cls q)).2.2.1, map_zero]
    · rw [(w483853 (cls q)).2.2.2 j, hβ, w836545, map_mul, map_ratCast, (hw q).2 w745764 j g hg]
  · rw [w997302 w379032]
    intro i
    have hn := ((w483853 w379032).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact w632629
  · rw [w997302 w379032]
    intro i
    have hn := ((w483853 w379032).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact w632629
  · rw [w997302 w379032]
    simp only [fun f => (w483853 f).2.1, hif]
    refine le_trans ?_ hineq
    exact w737528 hk hl (by omega) w632629 w619423 w120795 w169087
  · intro p _ hp _
    obtain ⟨Q₀, R, w307765, w382668, hR⟩ := w092569 w379032 cp w013541 p (by omega) (by omega)
    refine ⟨Q₀, R, w307765, w282860 w382668 (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨w282860 (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

def w155496 (b : ℕ) : ℕ := w708630 b (w764206 b) b b

def w156995 (b : ℕ) : ℕ := 27 * w764206 b * b ^ 2 * (4 * w155496 b)

def w881093 (b : ℕ) : ℕ := b * ((2 * w156995 b + 4 * w155496 b + b + 3) * w269308 b + 3)

def w087422 (b : ℕ) : ℕ := 2 ^ w881093 b * b * (w881093 b + 4 * w155496 b) + 4 * w155496 b

def w253860 (w630835 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  w087422 b + w630835 b (2 ^ w881093 b + 1) * (4 * w087422 b + 1)

def w194281 (w630835 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + 2 * w269308 b + 1 + 2 * 2 ^ w881093 b + w253860 w630835 b + w156995 b + 4 * w087422 b

def w234182 (w630835 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := b * (3 * (2 * w253860 w630835 b + 1) ^ b)

end w439130.w966260.v534810.w191466

namespace w439130.w966260.v534810
open w357961 w439130.w966260.Core w439130.w966260.w738162 w191466

def w258818 (w630835 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  w611554 b (w234182 w630835 b) (w881093 b) (w253860 w630835 b + w087422 b + w156995 b + 1) +
    (5 * b + 2 ^ w881093 b + 4 * w087422 b + w194281 w630835 b + 3 * w234182 w630835 b + 3) +
    (w156995 b + w087422 b + w253860 w630835 b * b ^ 2 + w253860 w630835 b + 1)

theorem w611797 (w570170 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], v052606.w286904 p K)
    (w630835 : ℕ → ℕ → ℕ) : w408817 w630835 (w258818 w630835) := by
  intro w927159 w668957 w694394 γ Φ B _ _ _ s 𝓜 k b m hs hk hb w989108
  have w908336 : ∀ (p : ℕ) [Fact p.Prime], w865998 p (w080701.w702044 p) := fun p _ =>
    w068539 p _ (w570170 p _) (w489867 p _ w808530) (w726493 p _ (w370617 p) w808530)
      (w338110 p _ (w370617 p) w808530) (w706375 _)
  have w718680 : s ≤ b := by omega
  have w777486 : k ≤ b := by omega
  have hB : Fintype.card B ≤ b := by omega
  have hg : 1 ≤ w764206 b := by
    rw [w764206]
    omega
  have hc : 1 ≤ w155496 b := Nat.le_add_left 1 _
  have w725415 : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * w764206 b ^ s) *
      (2000 * w764206 b * s ^ 3) ^ s < 2 ^ w155496 b := by
    refine lt_of_le_of_lt ?_ (w055288 b (w764206 b) b b)
    have w055743 : 0 < b := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hB)
      (Nat.mul_le_mul (Nat.succ_le_succ w989108.2.1.1) (Nat.pow_le_pow_right hg w718680)))
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w718680 3)) s).trans
        (Nat.pow_le_pow_right (by positivity) w718680))
  obtain ⟨D₀, w341762⟩ : ∃ D₀, D₀ = 27 * w764206 b * s ^ 2 * (4 * w155496 b) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ w881093 b * s * (w881093 b + 4 * w155496 b) + 4 * w155496 b :=
    ⟨_, rfl⟩
  have w348618 : D₀ ≤ w156995 b := by
    rw [w341762, w156995]
    gcongr
  have w571209 : W ≤ w087422 b := by
    rw [hW, w087422]
    gcongr
  have hn := w414708 (B := B) (s := s) hB w718680 (le_refl (w253860 w630835 b))
  rw [← w234182] at hn
  have hsize : w258818 w630835 b = _ := w258818.eq_1 w630835 b
  have w535351 : 0 < 2 ^ w881093 b := Nat.two_pow_pos _
  have w744037 : 0 ≤ w253860 w630835 b * b ^ 2 := Nat.zero_le _
  refine w259978 (w360409 w595053 w624312 w438466 w880399 w036980 w954149 (w950418 w880399))
    w036980 𝓜 (c := 4 * w155496 b) (D₀ := D₀) (C₁ := w269308 b) (l := w881093 b) (W := W) (dg := b)
    (C := w630835 b (2 ^ w881093 b + 1)) (A := w253860 w630835 b) (k' := w194281 w630835 b)
    (J₀ := w668957 (w258818 w630835 b) m) hs hk (by omega) ?_ w777486 ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ w513829 hκ ht hdl w370961 => w186197 𝓜 hk w777486 w718680 w989108.1 w989108.2.1 w989108.2.2.1 w513829 hκ ht hdl w370961)
    (w325435 𝓜 _ (w881093 b) (4 * w155496 b) W D₀) (fun _ => rfl) (w357700 𝓜 _ _ _ _) ?_
    fun w379032 => w694394 b _ γ (Fin s) _ _ _ _ _ (4 * W) _ (w258818 w630835 b) m (Nat.succ_pos _) ?_
      (Polynomial.natDegree_map_le.trans w989108.2.1.1) ?_ ?_
      (w536044 w989108 hn (E := w253860 w630835 b + w087422 b + w156995 b + 1) (by omega)
        (by omega) w379032)
  · rw [w881093]
    gcongr
  · rw [w253860]
    gcongr
  · rw [w194281]
    omega
  · have hpos : 0 < w258818 w630835 b := by omega
    have hmul := Nat.le_mul_of_pos_right (w668957 (w258818 w630835 b) m) hpos
    rw [w509768, add_one_mul]
    omega
  · intro w379032 cp hcp p _ hp hA
    subst w341762 hW
    exact w450148 w908336 𝓜 hs (w604497 w989108) hc w725415 _ (w357700 𝓜 _ _ _ _ w379032) cp hcp p hp hA
  · rw [w194281]
    omega
  · rintro f (_ | i)
    · exact Polynomial.natDegree_X_le.trans (by omega)
    · exact Polynomial.natDegree_map_le.trans (w989108.2.2.2.1 _).1
  · rw [Fintype.card_prod (w241067 B s (w253860 w630835 b)) Bool, Fintype.card_bool, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_option, Fintype.card_unit, Fintype.card_fin]
    omega

end w439130.w966260.v534810
