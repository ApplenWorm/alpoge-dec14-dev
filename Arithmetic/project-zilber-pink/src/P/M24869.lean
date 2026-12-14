import P.M42580
import P.M37134
import P.M91584
import P.M32620
import P.M18682
import P.M31695

set_option autoImplicit false
noncomputable section
namespace w056784.v542856
open w810138 Matrix MvPolynomial
open w299695 (w524132 E w731930 Le w835149 w781078 w579519 w689939 w848451 w633640 w718892 w938564)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w127202 (k x : ℕ) : w731930 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, w835149, pow_add]
    have h1 : 2 ^ w731930 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ w731930 k x = z at h1 ⊢
    omega
theorem w716650 (x k : ℕ) : E k x ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 x).le
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, w781078]
    refine (w127202 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega
theorem v952775 {R c x M D μ ω : ℕ} {H : ℝ} (h0 : 0 ≤ H) (w588463 : 1 ≤ R) (hμ : μ ≤ R) (hM : M ≤ R)
    (hω : (ω : ℝ) ≤ (D + μ * H + 2) ^ c) (hx : 2 * ((R + 1) * c) + 2 * R ≤ x) :
    (ω : ℝ) ≤ (D + H + 2) ^ x ∧ ((ω * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x ∧ ((M ^ 2 * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x := by
  have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have y2 : (2 : ℝ) ≤ D + H + 2 := by linarith
  have r1 : (1 : ℝ) ≤ R := by exact_mod_cast w588463
  have m1 : (μ : ℝ) ≤ R := by exact_mod_cast hμ
  have w066881 : (M : ℝ) ≤ R := by exact_mod_cast hM
  have a : D + μ * H + 2 ≤ R * (D + H + 2) := by nlinarith [mul_le_mul_of_nonneg_right m1 h0]
  have a0 : 0 ≤ D + μ * H + 2 := by positivity
  generalize D + H + 2 = y at *
  have b : (R : ℝ) ≤ y ^ R := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two y2 R)
  have w223984 : (1 : ℝ) ≤ y := by linarith
  have w : (ω : ℝ) ≤ y ^ ((R + 1) * c) := by
    rw [pow_mul, pow_succ]
    exact hω.trans (pow_le_pow_left₀ a0 (a.trans (mul_le_mul_of_nonneg_right b (by linarith))) c)
  refine ⟨w.trans (pow_le_pow_right₀ w223984 (by omega)), ?_, ?_⟩ <;> push_cast
  · refine (mul_le_mul w w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ w223984 (by omega)
  · refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (w066881.trans b) 2) w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ w223984 (by omega)
theorem w392839 {x g r M δ n : ℕ} (w279451 : w524132 x) (h1 : g ≤ x) (h2 : r ≤ x) (h3 : M ≤ x) (h4 : δ ≤ x)
    (h : n ≤ (r * r + 1) * M ^ (g + g)) : n ≤ E 1 x ∧ (δ + 1) ^ n ≤ E 1 x ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ E 1 x := by
  have c1 : Le 3 x (r * r + 1) := Le.add (j := 2) (Le.mul (j := 1) (Le.v570375 h2) (Le.v570375 h2)) Le.v952775
  have c2 : Le 3 x (M ^ (g + g)) := Le.pow (j := 1) (Le.v570375 h3) (Le.add (j := 0) (Le.v570375 h1) (Le.v570375 h1))
  have cn : Le 4 x n := Le.v558824 h (Le.mul c1 c2)
  have cp : Le 6 x ((δ + 1) ^ n) := Le.pow (j := 4) (Le.add (j := 3) (Le.v570375 h4) Le.v952775) cn
  have w729349 : Le 7 x ((δ + 1) ^ n * (δ + 1) ^ n) := Le.mul cp cp
  exact ⟨w938564 w279451 (Le.mono cn), w938564 w279451 (Le.mono cp), w938564 w279451 (Le.mono w729349)⟩
theorem w915046 {R c : ℕ} (w910061 : w524132 c) (h : R ≤ c) : 2 * ((R + 1) * c) + 2 * R ≤ E 1 c := by
  have c1 : Le 3 c (2 * ((R + 1) * c)) :=
    Le.mul (j := 2) Le.v952775 (Le.mul (j := 1) (Le.add (j := 0) (Le.v570375 h) Le.v952775) (Le.v570375 le_rfl))
  have c2 : Le 3 c (2 * R) := Le.mul (j := 2) Le.v952775 (Le.v570375 h)
  exact w938564 w910061 (Le.mono (Le.add c1 c2))
theorem v563462 {g r M δ n : ℕ} (bM : w524132 M) (h : n ≤ (r * r + 1) * M ^ (g + g)) : ∃ R, w524132 R ∧ M + g + r + δ ≤ R ∧
    E 95 M ≤ R ∧ n ≤ R ∧ (δ + 1) ^ n ≤ R ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ R ∧
    2 * ((R + 1) * E (600 * ((g + r) ^ 2 + 3)) R) + 2 * R ≤ w986759 g r M δ := by
  have e : M + g + r + δ + 2 * (1 + 600 * ((g + r) ^ 2 + 3) + 95) ≤ M + δ + 1500 * (g + r + 2) ^ 2 := by nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = M + g + r + δ := ⟨_, rfl⟩
  rw [← hx] at e ⊢
  have w279451 : w524132 x := bM.mono (by omega)
  obtain ⟨a, b, c⟩ := w392839 w279451 (δ := δ) (by omega) (by omega) (by omega) (by omega) h
  have u : E 1 x ≤ E 95 x := w848451 (by norm_num) x
  refine ⟨E 95 x, w279451.E 95, w633640 95 x, w689939 95 (by omega), a.trans u, b.trans u, c.trans u,
    (w915046 ((w279451.E 95).E _) (w633640 _ _)).trans ?_⟩
  rw [w579519, w579519]
  exact (w716650 _ _).trans (ack_le_ack le_rfl e)
theorem w672403 {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.v556251 X 𝓕 = F.v556251 X 𝓕') (w060384 : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ F.w061664 X 𝓕 w060384 = F.w061664 X 𝓕' w060384 := by
  have a : F.w989219 X 𝓕 = F.w989219 X 𝓕' := by unfold F.w989219; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.v043199; rw [a]
  exact ⟨b, by unfold F.w061664 F.w316019; rw [a, b]⟩
theorem w310122 {g r : ℕ} (M : ℕ) (T : w300491 (g + r)) : w596062 M T = w228282.co M (w228282.v542856.v081207 (M : ℚ)⁻¹ T) := by
  have : ∀ i : Fin (g + r), w228282.v542856.w814908 g (M : ℚ)⁻¹ i = Fin.addCases (fun _ => 1) (fun _ => (M : ℂ)⁻¹) i := fun i => by
    induction i using Fin.addCases <;> simp [w228282.v542856.w814908]
  simp only [w596062, w228282.v542856.v081207, this]
theorem w873003 (g r M : ℕ) : Fintype.card (w228282.w247873 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)
theorem w977073 {A ι : Type} {x : A → ι → ℂ} {𝒲 : Set (Set A)} (f : 𝒲.Finite) {ω : ℕ} (c : 𝒲.ncard ≤ ω)
    (h : ∀ W ∈ 𝒲, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ w299695.w042895 Set.univ ω P ∧ ∀ p ∈ W, eval (x p) P = 0) :
    ∃ (e : ℕ) (P : MvPolynomial ι ℂ), e ≤ ω * ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ p ∈ ⋃₀ 𝒲, eval (x p) P = 0 := by
  have := f.fintype
  choose P p1 p2 w042049 using fun W : 𝒲 => h W W.2
  choose k w456038 w475049 using fun W => (p2 W).1
  refine ⟨∑ W, k W, ∏ W, P W, (Finset.sum_le_card_nsmul _ _ ω fun W _ => w456038 W).trans (Nat.mul_le_mul_right _ ?_),
    Finset.prod_ne_zero_iff.2 fun W _ => p1 W, IsHomogeneous.prod _ _ _ fun W _ => w475049 W, fun p ⟨W, a, b⟩ => ?_⟩
  · rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨W, a⟩) (w042049 _ p b)

def w701412 : Prop := ∀ g M, v080436 6 g M → ∀ r 𝔲 (D : w228282.v974137 g r M 𝔲),
  F.Spec (w228282.w982834 g r) D.θ D.w060384 D.v657442 D.w632472 (ex (1 / (2 * M ^ 2)))
end w056784.v542856
namespace w228282.v542856
open w810138 Matrix MvPolynomial w056784 w056784.v542856
open w299695 (w524132 E w731930 Le w579519 w689939 w848451 w633640 w718892 w938564)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w819085 (G : w486896) (l : w326116) {g r M ω : ℕ} (hM : 0 < M) (Γ : Subgroup (w467740 (g + r))) {𝔥 : Lie (g + r)}
    {T : w300491 (g + r)} (a : w668408 𝔥 T) (z : w117227 𝔥 ω) {x : ℝ} (hx : ((M ^ 2 * ω : ℕ) : ℝ) ≤ x) :
    w571007 Γ x (v954721 (w166590 Γ) (v081207 (M : ℚ) '' v460018 𝔥 T)) := by
  have H : v405338 := ⟨G.f.w586532, G.f.w524808, l.w057649, l.w051665, l.w176739, l.w751528⟩
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨δ, p, z⟩ := z
  obtain ⟨𝔨, c⟩ := w648601 G δ 𝔥
  obtain ⟨-, a1, w247127, -⟩ := (w120770 G l p c).2.2 T a.1
  obtain ⟨γ₀, b, κ, d⟩ := H.v989340 (w208700 l p)
  obtain ⟨γ, e, -⟩ := H.lift M d
  obtain ⟨x1, w838305, -, -, w862646⟩ := (l.w735422 g r r ((M : ℚ) • 1)).1 _ (a1 a).1
  obtain ⟨w023185, w330657, -⟩ := w862646 𝔨 ((a1 a).w831843 l)
  have a2 : w668408 (v132842 ((M : ℚ) • 1 : w599178 r ℚ) 𝔨) _ := ((l.w556812 g r).2.2 _ x1).1.up
    (w838305.le.trans (LieSubalgebra.lieSpan_mono fun _ ⟨c, a', v, S, s, t⟩ => ⟨c, a', v, S, (a1 a).w731507 l s, t⟩)) w023185.2.1
  refine ⟨γ, v132842 ((M : ℚ) • 1 : w599178 r ℚ) 𝔨, e.w462907, congrArg _ ?_, fun A hA => Submodule.span_mono ?_
    (w702658 l.w057649 l.w735422 (ω := ω) hM (a1 a).2.1 (fun B hB => ?_) A hA)⟩
  · rw [← (((l.w556812 g r).2.2 _ x1).2.2.1 _ a2).2, ← w330657, ← w247127, Set.image_image, Set.image_image]
    refine Set.image_congr fun y hy => ?_
    have m := w893910 G l p hy.1
    have := H.v796793 hM d e (H.w772522 (M : ℚ) m).1
    rw [w985158 (inv_mul_cancel₀ n), w303234 G l p hy.1] at this
    rw [← (H.w772522 (M : ℚ) m).2.2.2.1]
    exact (congrArg (v081207 (M : ℚ)) this.symm).trans (w985158 (mul_inv_cancel₀ n) _)
  · rintro B ⟨w747348, Z, w583709, w462446⟩
    exact ⟨w747348, Z, w583709, fun i j => le_trans (by exact_mod_cast w462446 i j) hx⟩
  · have u : IsUnit (v886128 δ.1).det := w556393.w315547 ((l.w051665 g r).2.2.1 δ p).1
    have hA := z ((c _).2 (by rwa [w556393.w938256 u]))
    rw [← w556393.w938256 u B]
    refine (Submodule.mem_comap (f := (LinearMap.mulRight ℚ (v886128 δ.1)⁻¹).comp
      (LinearMap.mulLeft ℚ (v886128 δ.1)))).1 (Submodule.span_le.2 ?_ hA)
    rintro A ⟨y, Z, w617143, w020316⟩
    exact Submodule.mem_comap.2 <| Submodule.subset_span ⟨(c A).1 y, Z, by rw [w020316, w973586]; rfl, w617143⟩

theorem w961344 (z : w133879) {g r M : ℕ} (lv : v080436 9 g M) (D : v974137 g r M ⊥) (e : Fin D.n ≃ w247873 g r M)
    (d1 : ∀ i, (D.α i).degree = 1) (d2 : ∀ T i, D.θ T i = co M T (e i)) {δ Dg : ℕ} {w384056 : ℝ} (h0 : 0 ≤ w384056)
    {K : IntermediateField ℚ ℂ} [NumberField K] {𝒢 : Set (MvPolynomial (w247873 g r M) K)} (w456038 : Module.finrank ℚ K ≤ Dg)
    (w475049 : ∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ w384056 * Module.finrank ℚ K)
    {Z : Set (w300491 (g + r))} (eZ : Z = {T ∈ w982834 g r | ∀ P ∈ 𝒢, aeval (co M T) P = 0}) : ∃ ω : ℕ,
    ((ω : ℝ) ≤ (Dg + w384056 + 2) ^ w986759 g r M δ ∧ ((ω * ω : ℕ) : ℝ) ≤ (Dg + w384056 + 2) ^ w986759 g r M δ ∧
      ((M ^ 2 * ω : ℕ) : ℝ) ≤ (Dg + w384056 + 2) ^ w986759 g r M δ) ∧ {W | F.w061664 (w982834 g r) D.w357546 D.w060384 Z W}.Finite ∧
    {W | F.w061664 (w982834 g r) D.w357546 D.w060384 Z W}.ncard ≤ ω ∧ ∀ W, F.w061664 (w982834 g r) D.w357546 D.w060384 Z W →
      w992178 (co M) (F.dim (w982834 g r) D.w357546 W) ω W ∧ ∃ S, IsLeast {S | D.w060384 S ∧ W ⊆ S} S ∧ D.w632472 S ω := by
  classical
  have hM := lv.1
  obtain ⟨R, w595790, xR, f1, f2, w207706, w816711, hx⟩ := v563462 (δ := δ) lv.w744622
    (((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).le.trans (w873003 g r M))
  have w588463 : 1 ≤ R := by omega
  obtain ⟨μ, m1, a, 𝒢', w066881, w894543, w258653⟩ := v901826 e 𝒢 (fun P h => (w475049 P h).1) (R := R) (by omega) w207706
  obtain ⟨ω, w579066, w247127, w187560, w850106⟩ := z g M lv r ⊥ D R ⟨⟨f1, by omega⟩, f2, fun i => (d1 i).le.trans w588463, bot_le⟩ μ (m1.trans w816711)
    𝒢' w066881 (fun i => algebraMap K ℂ (a i)) Dg (μ * w384056) ⟨K, inferInstance, a, w456038, fun _ => rfl, by
      have : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
      rw [w642562.ht, div_le_iff₀ this, mul_assoc]
      refine (Finset.sum_le_card_nsmul _ _ (w384056 * Module.finrank ℚ K) fun i _ => ?_).trans (by simp)
      obtain ⟨P, p1, m, p2⟩ := w894543 i
      rw [p2]; exact (w475049 P p1).2 m⟩
  have nn := v952775 (M := M) h0 w588463 (m1.trans w816711) (by omega) w579066 hx
  have w772004 : v996760 (w982834 g r) D.θ 𝒢' (fun i => algebraMap K ℂ (a i)) = Z :=
    eZ ▸ Set.ext fun T => and_congr_right fun t => by rw [funext (d2 T), w258653]
  rw [w772004] at w247127 w187560 w850106
  refine ⟨ω, nn, w247127, w187560, fun W o => ⟨fun c => ?_, (w850106 W o).2⟩⟩
  obtain ⟨P, w223984, y2, w501625⟩ := (w850106 W o).1 (e.symm ∘ c)
  refine ⟨P, w223984, y2, fun T t => ?_⟩
  convert w501625 T t; ext i; simp [d2]
theorem w398726 {κ K : Type} [Field K] [Algebra K ℂ] {P : MvPolynomial κ K} {j : ℕ} (h : P.IsHomogeneous j)
    {x y : κ → ℂ} (e : w478944 x y) (z : aeval x P = 0) : aeval y P = 0 := by
  obtain ⟨s, -, rfl⟩ := e
  rw [aeval_def, ← eval_map] at z ⊢
  rw [w145791 (h.map _), z, mul_zero]
theorem w668241 {g M : ℕ} (hM : 0 < M) (hd : w499190 g ∣ M) : v080436 9 g M :=
  ⟨hM, (Nat.factorial_dvd_factorial ((w716650 _ 9).trans (ack_le_ack le_rfl (by omega)))).trans hd⟩
end w228282.v542856
