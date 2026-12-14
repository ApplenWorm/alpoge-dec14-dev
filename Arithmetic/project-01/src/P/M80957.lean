import Mathlib
import P.M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

private lemma w996954 {u : ℂ} (hu : u ∈ v017302) : 1 ≤ w927159 u := by
  have hy : 0 < u.im := hu
  have h1 : u.im + 1 ≤ ‖u + I‖ := by
    have := Complex.abs_im_le_norm (u + I)
    simp only [add_im, I_im] at this
    linarith [le_abs_self (u.im + 1)]
  have h2 := mul_le_mul h1 h1 (by linarith) (norm_nonneg _)
  unfold w927159
  rw [le_div_iff₀ hy]
  nlinarith

private lemma w692453 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R)
    (hA : Aᵀ = A) (i j : n) :
    (Pi.single i 1 + Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 + Pi.single j 1) -
      (Pi.single i 1 - Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 - Pi.single j 1) = 4 * A i j := by
  have hji : A j i = A i j := by simpa using congrFun (congrFun hA i) j
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    mulVec_single_one, single_one_dotProduct, col_apply]
  rw [hji]
  ring

private lemma w941478 {n : Type} [DecidableEq n] (i j : n) :
    ofReal ∘ (Pi.single i 1 + Pi.single j 1 : n → ℝ) = Pi.single i 1 + Pi.single j 1 := by
  ext k
  simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma w297150 {n : Type} [DecidableEq n] (i j : n) :
    ofReal ∘ (Pi.single i 1 - Pi.single j 1 : n → ℝ) = Pi.single i 1 - Pi.single j 1 := by
  ext k
  simp only [Function.comp_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma w402685 {n : Type} [Fintype n] (τ : Matrix n n ℂ) (w : n → ℝ) :
    ((ofReal ∘ w) ⬝ᵥ τ *ᵥ (ofReal ∘ w)).im = w ⬝ᵥ τ.map im *ᵥ w := by
  simp only [dotProduct, mulVec, Function.comp, im_sum, map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma w959557 {n : Type} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : Aᵀ = A := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hA.1.eq

private lemma w024714 {n R : Type} [Fintype n] [CommSemiring R] (A : Matrix n n R)
    (hA : Aᵀ = A) (y z : n → R) : z ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

private lemma w488213 {n : Type} [Fintype n] (A : Matrix n n ℝ) (hA : A.PosSemidef)
    (y z : n → ℝ) : (y ⬝ᵥ A *ᵥ z) ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) * (z ⬝ᵥ A *ᵥ z) := by
  have hs := w024714 A (w959557 hA) y z
  have h := discrim_le_zero (a := z ⬝ᵥ A *ᵥ z) (b := 2 * (y ⬝ᵥ A *ᵥ z)) (c := y ⬝ᵥ A *ᵥ y)
    fun t => by
      have := hA.dotProduct_mulVec_nonneg (y + t • z)
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hs] at this
      nlinarith [this]
  rw [discrim] at h
  nlinarith [h]

private lemma w148698 {n : Type} [Fintype n] [DecidableEq n] (Y w279962 : Matrix n n ℝ)
    (k : ℝ) (hk : 0 ≤ k) (hY : Y.PosDef) (w597482 : w279962.PosDef)
    (hle : ∀ z, z ⬝ᵥ w279962 *ᵥ z ≤ k * (z ⬝ᵥ Y *ᵥ z)) (w : n → ℝ) :
    w ⬝ᵥ Y⁻¹ *ᵥ w ≤ k * (w ⬝ᵥ w279962⁻¹ *ᵥ w) := by
  have w351827 := w959557 w597482.posSemidef
  have w638798 : Y *ᵥ (Y⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hY.isUnit), one_mulVec]
  have w704824 : w279962 *ᵥ (w279962⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp w597482.isUnit), one_mulVec]
  have w190203 : 0 ≤ w ⬝ᵥ Y⁻¹ *ᵥ w := by simpa using hY.inv.posSemidef.dotProduct_mulVec_nonneg w
  set z := Y⁻¹ *ᵥ w
  set y := w279962⁻¹ *ᵥ w
  have hqz : z ⬝ᵥ Y *ᵥ z = w ⬝ᵥ z := by rw [w638798, dotProduct_comm]
  have w566506 : y ⬝ᵥ w279962 *ᵥ z = w ⬝ᵥ z := by
    rw [← w024714 w279962 w351827 y z, w704824]
    exact dotProduct_comm _ _
  have hpy : y ⬝ᵥ w279962 *ᵥ y = w ⬝ᵥ y := by rw [w704824, dotProduct_comm]
  have hp0 : 0 ≤ w ⬝ᵥ y := by
    rw [← hpy]
    simpa using w597482.posSemidef.dotProduct_mulVec_nonneg y
  have hcs := w488213 w279962 w597482.posSemidef y z
  rw [w566506, hpy] at hcs
  have hz := hle z
  rw [hqz] at hz
  have h1 : (w ⬝ᵥ z) ^ 2 ≤ (w ⬝ᵥ y) * (k * (w ⬝ᵥ z)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hz hp0)
  nlinarith [mul_nonneg hk hp0]

private lemma w966860 {g : ℕ} (β : ℂ → w541248 g) (hβ : AnalyticOnNhd ℂ β v017302)
    (c : Fin g → ℂ) : DifferentiableOn ℂ (fun u => c ⬝ᵥ sym (β u) *ᵥ c) v017302 := by
  have hp := differentiableOn_pi.mp hβ.differentiableOn
  have hc : ∀ i j : Fin g, DifferentiableOn ℂ (fun u => sym (β u) i j) v017302 := by
    intro i j
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  simp only [dotProduct, mulVec]
  exact DifferentiableOn.fun_sum fun i _ =>
    (DifferentiableOn.fun_sum fun j _ => (hc i j).mul_const _).const_mul _

private lemma w342402 (hS : w946119) {g : ℕ} (β : ℂ → w541248 g) (hβ : AnalyticOnNhd ℂ β v017302)
    (w428092 : Set.MapsTo β v017302 (w624951 g)) (w : Fin g → ℝ) {u : ℂ} (hu : u ∈ v017302) :
    w ⬝ᵥ (sym (β I)).map im *ᵥ w ≤ w927159 u * (w ⬝ᵥ (sym (β u)).map im *ᵥ w) ∧
    ‖(ofReal ∘ w) ⬝ᵥ sym (β u) *ᵥ (ofReal ∘ w)‖ ≤
      w927159 u * (‖(ofReal ∘ w) ⬝ᵥ sym (β I) *ᵥ (ofReal ∘ w)‖ + w ⬝ᵥ (sym (β I)).map im *ᵥ w) := by
  have hk := w996954 hu
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : (ofReal ∘ (0 : Fin g → ℝ)) = 0 := by
      ext
      simp
    simp [h0]
  set f : ℂ → ℂ := fun v => (ofReal ∘ w) ⬝ᵥ sym (β v) *ᵥ (ofReal ∘ w)
  have w588651 : ∀ v, (f v).im = w ⬝ᵥ (sym (β v)).map im *ᵥ w := fun v => w402685 _ _
  have hmaps : Set.MapsTo f v017302 v017302 := fun v w573381 => by
    have hv' : (sym (β v)).IsSymm ∧ ((sym (β v)).map im).PosDef := w428092 w573381
    show 0 < (f v).im
    rw [w588651]
    simpa using hv'.2.dotProduct_mulVec_pos hw
  obtain ⟨h1, h2⟩ := hS f (w966860 β hβ _) hmaps u hu
  have w306636 : 0 < w927159 u := by linarith
  rw [div_le_iff₀ w306636] at h1
  rw [← w588651, ← w588651]
  refine ⟨by linarith, ?_⟩
  have h3 : ‖f u‖ ≤ ‖f u - (starRingEnd ℂ) (f I)‖ + ‖f I‖ := by
    calc ‖f u‖ = ‖(f u - (starRingEnd ℂ) (f I)) + (starRingEnd ℂ) (f I)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ = _ := by rw [Complex.norm_conj]
  have h4 : 0 ≤ ‖f I‖ := norm_nonneg _
  nlinarith

private lemma w303138 {n : Type} [Fintype n] (f : n → n → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i j : n) :
    f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ i))

private lemma w817172 (hS : w946119) {g : ℕ} (v0 : w541248 g) (w961853 : v0 ∈ w624951 g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℂ → w541248 g, AnalyticOnNhd ℂ β v017302 → Set.MapsTo β v017302 (w624951 g) → β I = v0 →
      ∀ u ∈ v017302, ∀ i j, ‖sym (β u) i j‖ ≤ w927159 u * K := by
  have w934044 : (sym v0).IsSymm ∧ ((sym v0).map im).PosDef := w961853
  let b : (Fin g → ℝ) → ℝ := fun w =>
    ‖(ofReal ∘ w) ⬝ᵥ sym v0 *ᵥ (ofReal ∘ w)‖ + w ⬝ᵥ (sym v0).map im *ᵥ w
  have hb : ∀ w, 0 ≤ b w := fun w => add_nonneg (norm_nonneg _) (by
    simpa using w934044.2.posSemidef.dotProduct_mulVec_nonneg w)
  refine ⟨∑ i, ∑ j, (b (Pi.single i 1 + Pi.single j 1) + b (Pi.single i 1 - Pi.single j 1)),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hb _) (hb _), ?_⟩
  intro β hβ w428092 hI u hu i j
  have hq : ∀ w, ‖(ofReal ∘ w) ⬝ᵥ sym (β u) *ᵥ (ofReal ∘ w)‖ ≤ w927159 u * b w := fun w => by
    simpa [hI] using (w342402 hS β hβ w428092 w hu).2
  have hu' : (sym (β u)).IsSymm ∧ ((sym (β u)).map im).PosDef := w428092 hu
  have h4 := w692453 (sym (β u)) hu'.1 i j
  rw [← w941478, ← w297150] at h4
  have hk : 0 ≤ w927159 u := zero_le_one.trans (w996954 hu)
  have hsum := w303138 (fun i j => b (Pi.single i 1 + Pi.single j 1) + b (Pi.single i 1 - Pi.single j 1))
    (fun _ _ => add_nonneg (hb _) (hb _)) i j
  have h1 : 4 * ‖sym (β u) i j‖ ≤ w927159 u * (b (Pi.single i 1 + Pi.single j 1) +
      b (Pi.single i 1 - Pi.single j 1)) := by
    have e : ‖(4 : ℂ) * sym (β u) i j‖ = 4 * ‖sym (β u) i j‖ := by simp
    rw [← e, ← h4, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (hq _) (hq _))
  have h2 := mul_le_mul_of_nonneg_left hsum hk
  nlinarith [norm_nonneg (sym (β u) i j)]

private lemma w049703 (hS : w946119) {g : ℕ} (v0 : w541248 g) (w961853 : v0 ∈ w624951 g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℂ → w541248 g, AnalyticOnNhd ℂ β v017302 → Set.MapsTo β v017302 (w624951 g) → β I = v0 →
      ∀ u ∈ v017302, ∀ i j, |((sym (β u)).map im)⁻¹ i j| ≤ w927159 u * K := by
  have w934044 : (sym v0).IsSymm ∧ ((sym v0).map im).PosDef := w961853
  let p : (Fin g → ℝ) → ℝ := fun w => w ⬝ᵥ ((sym v0).map im)⁻¹ *ᵥ w
  have hp : ∀ w, 0 ≤ p w := fun w => by
    simpa using w934044.2.inv.posSemidef.dotProduct_mulVec_nonneg w
  refine ⟨∑ i, ∑ j, (p (Pi.single i 1 + Pi.single j 1) + p (Pi.single i 1 - Pi.single j 1)),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hp _) (hp _), ?_⟩
  intro β hβ w428092 hI u hu i j
  have hu' : (sym (β u)).IsSymm ∧ ((sym (β u)).map im).PosDef := w428092 hu
  have hk : 0 ≤ w927159 u := zero_le_one.trans (w996954 hu)
  have hle : ∀ z, z ⬝ᵥ (sym v0).map im *ᵥ z ≤ w927159 u * (z ⬝ᵥ (sym (β u)).map im *ᵥ z) := fun z => by
    simpa [hI] using (w342402 hS β hβ w428092 z hu).1
  have hinv := w148698 _ _ _ hk hu'.2 w934044.2 hle
  set M := ((sym (β u)).map im)⁻¹
  have hMs : Mᵀ = M := w959557 hu'.2.inv.posSemidef
  have w646646 : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w := fun w => by
    simpa using hu'.2.inv.posSemidef.dotProduct_mulVec_nonneg w
  have h4 := w692453 M hMs i j
  have hsum := w303138 (fun i j => p (Pi.single i 1 + Pi.single j 1) + p (Pi.single i 1 - Pi.single j 1))
    (fun _ _ => add_nonneg (hp _) (hp _)) i j
  have ha := hinv (Pi.single i 1 + Pi.single j 1)
  have hb := hinv (Pi.single i 1 - Pi.single j 1)
  have ha0 := w646646 (Pi.single i 1 + Pi.single j 1)
  have w055743 := w646646 (Pi.single i 1 - Pi.single j 1)
  have hpa := mul_nonneg hk (hp (Pi.single i 1 + Pi.single j 1))
  have hpb := mul_nonneg hk (hp (Pi.single i 1 - Pi.single j 1))
  have h1 : 4 * |M i j| ≤ w927159 u * (p (Pi.single i 1 + Pi.single j 1) +
      p (Pi.single i 1 - Pi.single j 1)) := by
    rw [← abs_of_pos (four_pos : (0 : ℝ) < 4), ← abs_mul, ← h4, abs_le]
    constructor <;> nlinarith
  have h2 := mul_le_mul_of_nonneg_left hsum hk
  nlinarith [abs_nonneg (M i j)]

private lemma w171669 {n : Type} [Fintype n] (A B : Matrix n n ℝ) (a b : ℝ)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : n) :
    |(A * B) i j| ≤ Fintype.card n * (a * b) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = _ := by simp

private lemma w277807 {g : ℕ} (τ : w300491 g) (a : ℝ) (ha : 1 ≤ a)
    (hX : ∀ i j, |τ.map re i j| ≤ a) (hY : ∀ i j, |τ.map im i j| ≤ a)
    (hM : ∀ i j, |(τ.map im)⁻¹ i j| ≤ a) (i j : Fin g ⊕ Fin g) :
    |w473444 τ i j| ≤ 2 * ((g : ℝ) + 1) ^ 2 * a ^ 3 := by
  have w540962 := w171669 _ _ _ _ hX hM
  have w754126 := w171669 _ _ _ _ hM hX
  have w292876 := w171669 _ _ _ _ w540962 hX
  simp only [Fintype.card_fin] at w540962 w754126 w292876
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  set t : ℝ := (g : ℝ) + 1
  have w038255 : 1 ≤ t := by linarith
  have hgt : (g : ℝ) ≤ t := by linarith
  have w630299 : 0 ≤ t ^ 2 * a ^ 3 := by positivity
  have w158765 : a * a ≤ a ^ 3 := by nlinarith
  have hga : (g : ℝ) * (a * a) ≤ t ^ 2 * a ^ 3 := by
    have h1 : t ≤ t ^ 2 := by nlinarith
    calc (g : ℝ) * (a * a) ≤ t * a ^ 3 := mul_le_mul hgt w158765 (by positivity) (by positivity)
      _ ≤ t ^ 2 * a ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have w350689 : a ≤ t ^ 2 * a ^ 3 := by
    have : a ≤ a ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ t ^ 2 by nlinarith) (show 0 ≤ a ^ 3 by positivity)]
  have w148729 : (g : ℝ) * ((g : ℝ) * (a * a) * a) ≤ t ^ 2 * a ^ 3 := by
    have : (g : ℝ) * ((g : ℝ) * (a * a) * a) = ((g : ℝ) * (g : ℝ)) * a ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [w473444, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg, Matrix.add_apply]
  · linarith [w540962 i j]
  · linarith [abs_add_le (τ.map im i j) ((τ.map re * (τ.map im)⁻¹ * τ.map re) i j), hY i j, w292876 i j]
  · linarith [hM i j]
  · linarith [w754126 i j]

theorem w463257 : w962431 := by
  intro hS g v0 w961853
  obtain ⟨K1, hK1, h1⟩ := w817172 hS v0 w961853
  obtain ⟨K2, hK2, h2⟩ := w049703 hS v0 w961853
  refine ⟨2 * ((g : ℝ) + 1) ^ 2 * (1 + K1 + K2) ^ 3, fun β hβ w428092 hI u hu i j => ?_⟩
  have hk := w996954 hu
  have hL : 1 ≤ w927159 u * (1 + K1 + K2) := by nlinarith
  have hb : ∀ z : ℂ, ‖z‖ ≤ w927159 u * K1 → |z.re| ≤ w927159 u * (1 + K1 + K2) ∧
      |z.im| ≤ w927159 u * (1 + K1 + K2) := fun z hz =>
    ⟨(abs_re_le_norm z).trans (hz.trans (by nlinarith)),
      (abs_im_le_norm z).trans (hz.trans (by nlinarith))⟩
  have key := w277807 (sym (β u)) _ hL
    (fun i j => by simpa using (hb _ (h1 β hβ w428092 hI u hu i j)).1)
    (fun i j => by simpa using (hb _ (h1 β hβ w428092 hI u hu i j)).2)
    (fun i j => (h2 β hβ w428092 hI u hu i j).trans (by nlinarith)) i j
  calc |w990159 (β u) i j| = |w473444 (sym (β u)) i j| := rfl
    _ ≤ _ := key
    _ = _ := by ring

end w810138.w468798
