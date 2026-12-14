import P.M01546
import P.M72071

noncomputable section

namespace w439130.w893729.w135607

open Module w902588 NumberField w848704 v010040 IsDedekindDomain
open scoped Classical

theorem w280539 (pl : w110534) {E E' : Type} [Field E] [NumberField E] [Algebra E w687479] [Field E'] [NumberField E']
    [Algebra E' w687479] {T : Ext E'} (D : w098372 E T) (R : FinitePlace E →₀ ℝ) {M : ℕ} (hM : M ≠ 0) :
    ∃ S : Finset (FinitePlace E'), (∀ v ∈ S, R (D.fin v) ≠ 0) ∧
      finrank ℚ E' * (R.sum (fun l k => k * v558972 l) - finrank ℚ E * Real.log M) ≤
        finrank ℚ E * ∑ v ∈ S, (D.t v * (R (D.fin v) * v558972 (D.fin v)) + Real.log (v M)) := by
  have hfin : (D.fin ⁻¹' (R.support : Set _)).Finite := R.support.finite_toSet.preimage' fun l _ => D.fibre l
  have hmem : ∀ v, v ∈ hfin.toFinset ↔ R (D.fin v) ≠ 0 := fun v => by simp
  refine ⟨hfin.toFinset, fun v w573381 => (hmem v).1 w573381, ?_⟩
  have hs : Function.support (fun l => R l * v558972 l) ⊆ R.support := fun l hl => by
    simpa using left_ne_zero_of_mul hl
  have h1 := D.w424332 _ (R.support.finite_toSet.subset hs)
  rw [finsum_eq_sum_of_support_subset _ hs, finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun v w573381 =>
    (hmem v).2 (left_ne_zero_of_mul (right_ne_zero_of_mul w573381))] at h1
  obtain ⟨h2, h3⟩ := (pl.plain E').2.2.2.2 M hM
  have h4 : -(finrank ℚ E' * Real.log M) ≤ ∑ v ∈ hfin.toFinset, Real.log (v M) := by
    rw [← h3, finsum_eq_sum_of_support_subset (s := hfin.toFinset ∪ h2.toFinset) _ fun v w573381 => by
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact .inr w573381]
    refine Finset.sum_le_sum_of_subset_of_nonpos' Finset.subset_union_left fun v _ _ => ?_
    refine Real.log_nonpos (apply_nonneg _ _) ?_
    exact IsNonarchimedean.apply_natCast_le_one (f := v.1) (by simp) (map_one _) (FinitePlace.add_le v)
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
  rw [Finset.sum_add_distrib, Finsupp.sum]
  linarith

theorem v908891 (pl : w110534) (w694619 : w303889.Base) (w251088 : w303889.v938478) (hF : w697256)
    (hSP : ∀ g, 2 ≤ g → w285463.w544339 g) (hM : w076759) (hS : w580975) (hL : w092786) (hD : v656840) :
    w389579 fun g _ _ _ C _ e => w262848 C ((2 * g + 1) / (g - 1) * (v838020 C 2 - v838020 C 1) + e) ∧
      4 * (g - 1) * v838020 C 1 ≤ g * (v838020 C 2 - v838020 C 1) + e := by
  intro g d ε hg hε
  obtain ⟨n, w127151, w217862⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hm⟩ := hM g n hg
  obtain ⟨M, w646646, hs⟩ := hS g N₀
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (|A₀| + 1) * (|w127151| + 1) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨η, hη, w528013⟩ : ∃ η : ℝ, 0 < η ∧ (2 * g + 2) * (η * c) = ε :=
    ⟨ε / ((2 * g + 2) * c), by positivity, by field_simp⟩
  obtain ⟨A, hm⟩ := hm η hη
  have hN := Nat.le_self_pow two_ne_zero N₀
  obtain ⟨A₁, h₁⟩ := hD N₀ (33 * N₀ ^ 2) 1 g η hη (by omega) one_pos hg
  obtain ⟨A₂, h₂⟩ := hD N₀ (33 * N₀ ^ 2) 2 g η hη (by omega) two_pos hg
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have w234606 := Real.log_natCast_nonneg M
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = d * (|A| + |A₁| + |A₂| + Real.log M) := ⟨_, rfl⟩
  refine ⟨ε * (1 + d) + (8 * g + 2) * B, fun F _ _ C S N hd hgen w926297 hNe => ?_⟩
  obtain ⟨z, G, w618899, w774704⟩ := w217862 F C S hd hgen w926297
  obtain ⟨K, _, _, _, _, j, P, w966771, w675291, hH, w152520, w775088⟩ := w694619 F C n z G w618899
  have hg' : w236986 w687479 K = g := w675291.trans hgen
  obtain ⟨X, s, b, V₁, V₂, Z, w934459, hb, v1, v2, w721173, hlo⟩ := hm F K P hg'
  obtain ⟨a1, -⟩ := h₁ F K C j w966771 n P X s b V₁ hg' w775088 w934459 v1
  obtain ⟨-, a2⟩ := h₂ F K C j w966771 n P X s b V₂ hg' w775088 w934459 v2
  have e1 : v838020 C 1 ≤ _ := csInf_le (hF F C 1 (hgen ▸ hg) one_pos).2 a1
  have e2 : _ ≤ v838020 C 2 := le_csInf (hF F C 2 (hgen ▸ hg) two_pos).1 fun h hh => sub_le_iff_le_add.2 (a2 h hh)
  have w418463 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w846645 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have w262360 : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD0 := w303889.w446613 F
  have w314287 : 0 ≤ N := by linarith
  have hQ : finrank ℚ F * P.H ≤ |w127151| * (N + 1) := by
    unfold w285463.bound at w774704
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self w127151) w262360
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self w127151) hD0
    have h3 := le_abs_self w127151
    rw [hNe]
    linarith
  have p0 := abs_nonneg A₀
  have p1 := abs_nonneg w127151
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have w087246 : finrank ℚ F * P.H ≤ c * (N + 1 + d) :=
    hQ.trans (mul_le_mul (by rw [hc]; nlinarith [mul_nonneg p0 p1]) (by linarith) (by linarith) c0.le)
  have w105579 : finrank ℚ F * ht b ≤ c * (N + 1 + d) := by
    have h1 := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) w418463.le
    have h2 := mul_le_mul_of_nonneg_left hQ p0
    have h3 := mul_le_mul_of_nonneg_left w846645 p0
    have h4 := mul_nonneg p0 w314287
    have h5 := mul_nonneg p1 w314287
    have w911673 := mul_nonneg p1 d0
    have h7 := mul_nonneg p0 w911673
    rw [hc]
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = η * (c * (N + 1 + d)) := ⟨_, rfl⟩
  have w492572 : 0 ≤ W := by rw [hW]; positivity
  have w371877 : (2 * g + 2) * W = ε * N + ε * (1 + d) := by rw [hW, ← w528013]; ring
  have w358612 := hW ▸ mul_le_mul_of_nonneg_left w087246 hη.le
  have w862949 := hW ▸ mul_le_mul_of_nonneg_left w105579 hη.le
  have w220534 : ∀ x y : ℝ, x ≤ y → 0 ≤ y → y ≤ |A| + |A₁| + |A₂| + Real.log M → finrank ℚ F * x ≤ B := fun x y h h' h'' =>
    hB ▸ (mul_le_mul_of_nonneg_left h w418463.le).trans (mul_le_mul w846645 h'' h' d0)
  have w575353 := abs_nonneg A
  have r1 := abs_nonneg A₁
  have r2 := abs_nonneg A₂
  have w450000 := w220534 _ _ (le_abs_self A) w575353 (by linarith)
  have w456038 := w220534 _ _ (le_abs_self A₁) r1 (by linarith)
  have w475049 := w220534 _ _ (le_abs_self A₂) r2 (by linarith)
  have w303567 := w220534 _ _ le_rfl w234606 (by linarith)
  have w858269 : 0 ≤ B := (mul_nonneg w418463.le w234606).trans w303567
  have w309973 : finrank ℚ F * (V₂ - V₁) ≤ v838020 C 2 - v838020 C 1 + (W + 2 * B) := by linarith
  have w327204 := mul_nonneg (show (0 : ℝ) ≤ g by linarith) w492572
  have w889255 := mul_nonneg (show (0 : ℝ) ≤ g by linarith) w858269
  refine ⟨fun E _ _ _ C' p S' m hp hS' => ?_, ?_⟩
  swap
  · have h1 := mul_le_mul_of_nonneg_left w721173 w418463.le
    have h2 := mul_le_mul_of_nonneg_left w309973 (show (0 : ℝ) ≤ g by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show v838020 C 1 ≤ finrank ℚ F * V₁ + B by linarith)
      (show (0 : ℝ) ≤ 4 * (g - 1) by linarith)
    linarith
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] w687479 := IsAlgClosed.lift
  let _ : Algebra E w687479 := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', w651240, w584661⟩ := w251088 F K C j w966771 n P w775088 E C' p hcomp hp
  have hx : X.x ∈ Set.range j' := (w584661 _).1 fun γ _ => w934459.rat γ fun a => γ.commutes a
  obtain ⟨E', _, _, _, hE, w512847⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below E E' T hE
  obtain ⟨w682678⟩ := pl.w473136 E
  obtain ⟨R, hR, hRs⟩ := w303889.w683356 S' fun l => m l
  obtain ⟨S'', hS1, hS2⟩ := w280539 pl D R w646646
  have h1 := hlo E' T S'' _ w512847 fun v w573381 => by
    have hl : (D.fin v).maximalIdeal ∈ S' := by_contra fun h => hS1 v w573381 (by rw [hR, if_neg h])
    have hq := w682678.size (D.fin v)
    have hnm : 0 < v558972 (D.fin v) := (Real.log_pos (by exact_mod_cast (w682678.prime _).one_lt)).trans_le (w682678.le _)
    have h := hs F K n P X s b (T.fin v) _ w934459 (hT.fin v) (hg' ▸ hL E K C' j' w651240 X (D.fin v) _ (w682678.π (D.fin v))
      (T.fin v) (hg' ▸ hg) hx ⟨hT.fin v, D.t v, one_pos.trans_le (D.pos v), D.w427449 v⟩
      (fun h => by rw [h, map_zero] at hq; exact (Real.exp_pos _).ne hq)
      (by rw [hq]; exact Real.exp_lt_one_iff.2 (by linarith)) (w682678.top _) (hS' _ hl))
    have e : T.fin v M = v M := by rw [← T.w427449 v, up, map_natCast (algebraMap E' w687479)]
    rw [D.w427449, hq, ← Real.exp_mul, Real.log_exp, e] at h
    show v820467 g (T.fin v) X b _ (D.t v * (R (D.fin v) * v558972 (D.fin v)) + Real.log (v M))
    convert h using 2
    rw [hR, if_pos hl]
    ring
  have w745764 : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast Module.finrank_pos
  have hEF : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have h2 : (g - 1) * (∑ l ∈ S', m l * Real.log (Ideal.absNorm l.asIdeal) - finrank ℚ E * Real.log M) ≤
      finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) := by
    refine le_of_mul_le_mul_left ?_ w745764
    have h3 := mul_le_mul_of_nonneg_left hS2 g1.le
    have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
    rw [hRs] at h3
    linarith
  refine le_of_mul_le_mul_left ?_ g1
  have h3 := mul_le_mul_of_nonneg_left w309973 (show (0 : ℝ) ≤ 2 * g + 1 by linarith)
  have h4 := mul_le_mul_of_nonneg_left w303567 g1.le
  have h5 : 0 ≤ (g - 2) * (ε * N + (ε * (1 + d) + (8 * g + 2) * B)) := mul_nonneg (by linarith) (by positivity)
  have w911673 : finrank ℚ F * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) + (g - 1) * (finrank ℚ F * Real.log M) ≤ (g - 1) *
      ((2 * g + 1) / (g - 1) * (v838020 C 2 - v838020 C 1) + (ε * N + (ε * (1 + d) + (8 * g + 2) * B))) := by
    rw [mul_add (g - 1 : ℝ) (_ * _), ← mul_assoc _ (_ / _), mul_div_cancel₀ _ g1.ne']
    linarith
  have h7 := mul_le_mul_of_nonneg_left w911673 (Nat.cast_nonneg (α := ℝ) (finrank F E))
  rw [hEF] at h2
  linarith

theorem w185573 (pl : w110534) (w694619 : w303889.Base) (w251088 : w303889.v938478) (hF : w697256)
    (hSP : ∀ g, 2 ≤ g → w285463.w544339 g) (hM : w076759) (hS : w580975) (hL : w092786) (hD : v656840) :
    w795810 ∧ w700385 :=
  have h := w135607.v908891 pl w694619 w251088 hF hSP hM hS hL hD
  ⟨fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => (h F C S N c d e f).1,
    fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => (h F C S N c d e f).2⟩

end w439130.w893729.w135607
