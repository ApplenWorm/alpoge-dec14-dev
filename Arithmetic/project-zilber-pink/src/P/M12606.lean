import P.M42450
import P.M44305
import P.M25843
import P.M35156
import P.M37927

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w175273.v528738
open Matrix Module w581521 w581521.L w581521.w063846 w581521.w234091
open w228282.w642562 (w870640 w022064 ht w909225 w654877 w337852 w521768 w773707 w930260 v019152)
open w566471 (w379915 w145824)
section
variable {D : w063846} (C : D.v410370)
def w040855 (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : w870640) [NumberField k] ξ, w830832 C y k ξ → C.w231743 k y' → H.v721114 D y (A ^ c) ∨
  w654877 k (fun O => H.w839332 C y O ∨ (w337852 (w022064 (C.θ 3 y)) (w022064 (C.θ 3 y')) O ∧ y' ∉ w059429 (D.w499190 3) {y})) (ht ξ / A + A ^ c)
def w989776 (c : ℝ) : Prop := ∀ y (k : w870640) [NumberField k] ξ (t : ℝ), w830832 C y k ξ → w654877 k (H.w839332 C y) t →
  ht ξ ≤ c * (w909225 k + t + (finrank ℚ k : ℝ) ^ 2)
def w715266 (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : w870640) [NumberField k₀] [NumberField k], C.w231743 k₀ y → k₀ ≤ k → C.w231743 k y' →
  w219439 D (A ^ c) y y' ∨ w654877 k (w337852 (w022064 (C.θ 3 y)) (w022064 (C.θ 3 y'))) (w909225 k₀ / A + (A + finrank ℚ k) ^ c)
theorem w715266.up {c c' : ℕ} (h : w715266 C c) (l : c ≤ c') : w715266 C c' := fun A A2 y y' k₀ k _ _ a b d => (h A A2 y y' k₀ k a b d).imp
  (fun ⟨V, M, a1, a2, a3, w560602, w531508⟩ => ⟨V, M, a1, a2, a3, w560602.trans (pow_le_pow_right₀ (by linarith) l), w531508⟩)
  fun h => w322135 h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _)) l))
end
open w399838 w399838.w060607 in
theorem w335537 {R : ℕ} (w774495 : w524132 R) {ζ : ℂ} (h : w123946 R ζ) : ∃ N, 0 < N ∧ N ≤ A 4 R ∧ ∀ O σ, w521768 O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ := by
  refine ⟨R.factorial * (A 2 R).factorial, by positivity, w693945.v665522 w774495 (w693945.w249014 w774495 (w693945.v381367 le_rfl)) (w693945.w249014 w774495 le_rfl),
    fun O σ a => or_iff_not_imp_right.2 fun n => ?_⟩
  have b : 65536 ≤ R := w774495
  have i : ∀ x : ℂ, IsIntegral ℤ x → O.valuation x ≤ 1 := fun x u => (Valuation.integer.integers O.valuation).mem_of_integral u.tower_top
  have h1 : w123946 (A 1 R) (((-1 : ℤ) : ℂ) * ζ) := w758391 (w722621 (w511838 (by simp; omega) (by omega)) h (by omega)) ((K.w975141 w774495).v512875 0 4)
  have h2 : w123946 (A 2 R) (σ ζ + ((-1 : ℤ) : ℂ) * ζ) := w758391 (w467931 (w758391 ((K.v783589.w085240 R ζ h).2.2.2.1 σ) (w693945.v381367 le_rfl)) h1
    (w693945.w220534 w774495 (by decide))) ((K.w975141 w774495).v512875 1 4)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h2
  have u := (K.v783589.w085240 R ζ h).2.2.2.2.1
  have v := a _ (u.tower_top (A := ℚ)).isAlgebraic ((O.valuation_le_one_iff _).1 (i _ u))
  have w := i _ (K.v783589.w085240 _ _ (w128281 h2)).2.2.2.2.1
  generalize (A 2 R).factorial = m at w ⊢
  rw [map_mul σ, map_natCast, ← mul_sub] at v
  rw [Nat.cast_mul, show (R.factorial : ℂ) * m = R.factorial * (σ ζ - ζ) * (m * (σ ζ - ζ)⁻¹) by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (sub_ne_zero.2 n), mul_one], map_mul]
  exact (mul_le_of_le_one_right' w).trans_lt v
theorem w411932 {a κ W c₁ B c g q e : ℕ} (w456038 : κ ≤ B) (w247127 : W ≤ B) (l1 : c₁ ≤ B) (w747348 : 1 ≤ B) (g1 : 0 < g) (hq : q = (a + 1 + 1) * κ + 0 + 1)
    (he : e = W + q * 3 + 1) (hc : c ≤ (a + e * c₁ + 2) * g) :
    c + a + (W + q * 3 + (2 + e * c₁ + 1)) ≤ (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) := by
  have h1 : e ≤ (a + 2) * (4 * B + 4) := by nlinarith [Nat.mul_le_mul_left (a + 2) w456038, Nat.zero_le (a * B)]
  have h2 := Nat.mul_le_mul h1 l1
  have h3 : a + e * c₁ + 2 ≤ (a + 2) * (2 * B + 1) ^ 2 := by nlinarith
  have h4 : e ≤ (a + 2) * (2 * B + 1) ^ 2 := h1.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have h5 := hc.trans (Nat.mul_le_mul_right g h3)
  have w911673 := Nat.le_mul_of_pos_right ((a + 2) * (2 * B + 1) ^ 2) g1
  rw [show (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) = 3 * ((a + 2) * (2 * B + 1) ^ 2 * g) by ring]
  omega
attribute [local irreducible] w399838.A
theorem w374339 (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (w883369 : w792789) (m0 : v132643) (t1 : v999912) (t2 : w074002) {D : w063846} (C : D.v410370)
    {A : ℕ} (w774495 : w399838.w524132 A) (s : w399838.w693945.w117227 D A) (w293067 : w399838.w764516.w199725 D A) (pt : w399838.w764516.w365036 D A) :
    ∃ κ ≤ w399838.A 99 A, ∃ R : Set (w295602 D.n ℝ), (∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, v089970 γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.v970510 U y → D.v699124 U X →
      ∃ x ∈ D.v460018 U y, ∃ t, w290982 D U t x ∧ ∃ Q : Finset (w295602 D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.w180751 σ y y u → ∃ x' ∈ Q, ∃ v, C.w180751 σ x x' v := by
  classical
  obtain ⟨t, tb, pt⟩ := pt
  obtain ⟨c, PP, ⟨c0, re⟩, _, w222901⟩ := w293067
  have w823203 := fun P a P' b => w006108.w181384 w774495 lv w924829 w497427 w485162 w599009 w883369 s (w222901 P a).1 (w222901 P' b).1 ((w222901 P a).2 P' b) ((w222901 P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := w566471.w724609 w774495 s tb
  have : A ≤ A := le_rfl
  have : w399838.A 50 A ≤ w399838.A 50 A := le_rfl
  have l : PP.card + (B * A ^ 2 + 4 + 1) * w399838.A 50 A ≤ w399838.A 99 A := by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  generalize w399838.A 50 A = K at *
  refine ⟨_, l, {y | ∃ P ∈ PP, D.v035323 P c y}, re, fun y ⟨P, hP, hr⟩ U X w109547 de => ?_⟩
  obtain ⟨v, w573381, w165243⟩ := (w222901 P hP).1 U y X hr w109547.1 de
  obtain ⟨y₁, w, w524655⟩ := t1 D t U y X v pt w109547.1 ⟨de.1, w165243⟩
  choose! Q w430135 hQ using fun P' b => w823203 P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr w109547 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast w573381 p q
  refine ⟨y₁, w, _, w524655, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ w430135).trans (w566471.v728609 le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, w560602⟩ := t2 D _ σ y u U _ y₁ mk w109547 w w524655
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (w560602 ▸ tr) r'⟩, _, ((m0 D (w964141 C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem w114597 (wt : w930260) (h0 : v019152) (f1 : w230523.w459039) (w391106 : w573373) (m0 : v132643) (hK : K) (w482155 : w706953) (w845117 : w837530.w272498) {S : w911996} {D : w063846}
    {c₂ : ℝ} {N W : ℕ} (sz : w989776 (S.C D) c₂) (w314287 : 0 < N) (un : ∀ O σ, w521768 O σ → O.valuation (N : ℂ) < 1 ∨ σ ((S.C D).ζ 3) = (S.C D).ζ 3)
    (hW : 2 * (Fintype.card (Fin ((S.C D).r 3)) : ℝ) ^ 2 * |c₂| + 2 + |(2 : ℝ)| + Real.log N ≤ W) : ∀ y y' x (k₀ k : w870640) [NumberField k₀] [NumberField k] b (Q : Finset (w295602 D.n ℝ))
      (A A' B q : ℝ), (S.C D).w231743 k₀ y → k₀ ≤ k → (S.C D).w231743 k y' → D.v970510 b x → y ∈ D.v460018 b x →
      (∀ σ u, (S.C D).w180751 σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).w180751 σ x x' v) →
      (∀ x' (k : w870640) [NumberField k] ξ, w830832 (S.C D) x k ξ → (S.C D).w231743 k x' → w654877 k (fun O => H.w839332 (S.C D) x O ∨
        (w337852 (w022064 ((S.C D).θ 3 x)) (w022064 ((S.C D).θ 3 x')) O ∧ x' ∉ w059429 (D.w499190 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ w059429 (D.w499190 3) (D.v460018 b x) ∨
        w654877 k (w337852 (w022064 ((S.C D).θ 3 y)) (w022064 ((S.C D).θ 3 y'))) (w909225 k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  have w374330 := @v959090 D
  set C := S.C D with hC
  obtain ⟨w053045, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have w575353 : 0 ≤ r := by rw [hr]; positivity
  rw [← hr] at hW
  intro y y' x k₀ k _ _ b Q A A' B q i₀ w219224 i' w370229 hy hQ w570589 A1 w160042 w858269 hq hA
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := w370229.1.1
  let ρ := fun z => w022064 (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := w538610 m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, w097138 h m'⟩
  have w400965 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have w979360 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((w400965 σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ w979360
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, w506766⟩ := w563246 (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : w870640) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.w231743 E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg w575353 (w846707 _)) w160042) w858269
  have R : ∀ (E : w870640) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      w654877 E (fun O => H.w839332 C x O ∨ w337852 (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine w322135 (w570589 z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((w041353 hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (w053045.model.ne x hx) fun _ => rfl).2.trans ?_) w160042) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (w053045.model.ne x hx) fun _ => rfl).1 w575353
  have w729349 : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast w506766.trans d₁) (mul_le_mul (Nat.cast_le.2 (w563246 w219224).2) ((le_add_of_nonneg_right zero_le_one).trans w729349)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := w845117 k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ w773707 k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ w979360 σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := w400965 σ a
    rw [← e] at h ne ⊢
    exact w322135 (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (w322135 (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have w694113 : ht ξ ≤ |c₂| * (w909225 k₀ + (|(2 : ℝ)| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg w273571 t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self (2 : ℝ)) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ w773707 k₀ (ρ x) \ {ρ x}))) le_rfl).trans w729349) t0
    linarith
  let w421579 : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, w908345, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, w421579 σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, w421579 σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨w617143, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (w617143.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have w033666 := (wt k).1 _ (T.filter fun η => ∃ σ, w421579 σ ∧ η = fun i => σ (ρ x i)) (fun η => w337852 (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, w521768 O σ ∧ w421579 σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := w097138 s.1 m
      obtain ⟨E, _, l, w544493, w597002⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨w979360 τ fun a ha => h a (w219224 ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (w544493.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le w908345)))))) (w322135 (R E (w219224.trans l)
          (fun i => w597002 (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => w597002 (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := w538610 m0 s.1 hx hx (o.symm.trans e)
      exact w374330 w391106 m0 hK w482155 w370229 hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine w322135 (w359202 wt w033666 ((wt k).2.1 N w314287) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (v952775 w575353 (abs_nonneg _) (abs_nonneg _) (by linarith) A1 w858269 w273571 t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) hW hA ht' w694113))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans w908345)).trans_eq (by ring)

theorem w331961 (wt : w930260) (h0 : v019152) (f1 : w230523.w459039) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (w883369 : w792789) (w391106 : w573373)
    (m0 : v132643) (hK : K) (t1 : v999912) (t2 : w074002) (w748634 : w276988) (w482155 : w706953) (w845117 : w837530.w272498) {S : w911996} {D : w063846} {β c₁ c₂ : ℕ} (w774495 : w399838.w524132 β)
    (s : w399838.w693945.w117227 D β) (w293067 : w399838.w764516.w199725 D β) (pt : w399838.w764516.w365036 D β) (az : w399838.w123946 β ((S.C D).ζ 3)) (r1 : (S.C D).r 3 ≤ β) (l1 : c₁ ≤ β)
    (w079641 : c₂ ≤ β) (w570589 : w040855 (S.C D) c₁) (sz : w989776 (S.C D) c₂) : ∃ c ≤ w399838.A 120 β, w715266 (S.C D) c := by
  obtain ⟨κ, w456038, R, hR, w153357⟩ := w374339 lv w924829 w497427 w485162 w599009 w883369 m0 t1 t2 (S.C D) w774495 s w293067 pt
  obtain ⟨M, M0, w064955, un⟩ := w335537 w774495 az
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (S.C D).r 3 ^ 2 * c₂ + 4 + M := ⟨_, rfl⟩
  have w247127 : W ≤ w399838.A 99 β := hW.trans_le (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  have la := w114597 wt h0 f1 w391106 m0 hK w482155 w845117 (W := W) sz M0 un (by
    rw [hW, Fintype.card_fin, Nat.abs_cast, abs_two]
    push_cast
    linarith [Real.log_le_self M.cast_nonneg])
  have := s.1
  have : w399838.A 99 β ≤ w399838.A 99 β := le_rfl
  have g1 : (0 + 2) * (3 * (2 * w399838.A 99 β + 1) ^ 2) ^ (D.n + 1) ≤ w399838.A 120 β := by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  replace l1 : c₁ ≤ w399838.A 99 β := w399838.w693945.v381367 l1
  have w747348 : 1 ≤ w399838.A 99 β := w399838.w693945.w220534 w774495 (by decide)
  generalize w399838.A 99 β = B at *
  clear hW
  have key : ∀ j a : ℕ, ∃ c ≤ (a + 2) * (3 * (2 * B + 1) ^ 2) ^ j, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : w870640) [NumberField k₀] [NumberField k],
      (S.C D).w231743 k₀ y → k₀ ≤ k → (S.C D).w231743 k y' → ∀ b (N : ℕ), D.v970510 b y → b ≤ D.v804134 y → D.v699124 b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (w295602 D.n ℚ) < finrank ℚ b + j → w219439 D (A ^ c) y y' ∨
        w654877 k (w337852 (w022064 ((S.C D).θ 3 y)) (w022064 ((S.C D).θ 3 y'))) (w909225 k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, hc, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), w411932 (g := (3 * (2 * B + 1) ^ 2) ^ j) w456038 w247127 l1 w747348 (by positivity) hq he hc,
        fun A A2 y hy y' k₀ k _ _ i₀ w219224 i' b N tb lb w271599 hN hj => ?_⟩
      clear hc
      obtain ⟨x, w, t, p, Q, w430135, hQ⟩ := w153357 y hy b N tb w271599
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases w942729 : H.v721114 D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, w410407, w013148, w116464, hN'⟩ := w942729
        obtain ⟨s1, s2, w624511, w886459⟩ := v791119 w924829 w485162 w883369 tb lb w p w410407 w013148 ne w271599 w116464
        refine (ih A A2 y hy y' k₀ k i₀ w219224 i' _ _ s1 s2 w886459 ?_ (by have := Submodule.finrank_lt_finrank_of_lt w624511; omega)).imp
          (fun ⟨V, M, a1, a2, a3, w560602, w531508⟩ => ⟨V, M, a1, a2, a3, w560602.trans (pow_le_pow_right₀ A1 (by omega)), w531508⟩)
          fun h => w322135 h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have w362677 : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ w219224 i' (((w485162 D b y).2 tb).1 x w)
        (v286093.w898133 w.2 ▸ v286093.w529582 tb.1.1) hQ (fun x' E _ ξ h h' => (w570589 _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left w942729)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, w271599, hN.trans (pow_le_pow_right₀ A1 (by omega)), v286093.w898133 w.2 ▸ h⟩)
          fun h => w322135 h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ w379915 A2 (le_trans (by exact_mod_cast w430135) (w145824 (by positivity)
          (w379915 A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := w362677 A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (w362677 _ p2) (by gcongr) (by positivity) (by positivity)) (w379915 p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (w145824 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, hc, key⟩ := key (finrank ℚ (w295602 D.n ℚ) + 1) 0
  refine ⟨c, le_trans (by rwa [finrank_fin_fun] at hc) g1, fun A A2 y y' k₀ k _ _ i₀ w219224 i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (w748634 D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ w219224 i' ⊥ 1 ⟨v286093.w536226 i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(w041353 i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := w467416 lv w599009 (inv_mem hγ) h
  rwa [← v286093.w963817, inv_mul_cancel, v286093.v834731] at this

open w399838 w837530 in
theorem w353226 (a : w481439) (x : w037870) (y : w281848) (f1 : w230523.w459039) (t2 : w074002) (w748634 : w234091.w276988) (pt : w651187.w691355) : w158598 := fun w845117 F S p w309973 w570589 sz D R sd => by
  have g := p.w779923.tow265480
  have l : F R ≤ w733626 F R := w805401 (m := 1) (n := 99) g (by norm_num) R
  have w702372 := (w576097 g R).le.trans l
  have n := p.nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by norm_num) sd.1⟩
  obtain ⟨c, hc, h⟩ := w331961 a.wt a.h0 f1 x.lv x.w924829 x.w497427 x.w485162 x.w599009 y.w883369 y.conj y.m0 y.k y.t1 t2 w748634 y.w800691 w845117 (le_trans sd.1 w702372)
    (w651187.w895847 (w651187.w385090 sd) w702372) (w581521.w234091.w006108.w583579 x.w924829 F g p.red D R _ sd le_rfl) (pt F g w309973 D R _ sd le_rfl) (w802943 n.ζ l) (n.r.trans l) l l
    (w570589 D R sd) (sz D R sd)
  have b : 65536 ≤ R := sd.1
  exact h.up _ (hc.trans ((w599283 (n := 9 * 14) (by norm_num) _).trans ((w283641 g 14 _).trans
    ((Function.iterate_add_apply F 14 99 R).ge.trans (w324098 g (by omega))))))
end w175273.v528738
