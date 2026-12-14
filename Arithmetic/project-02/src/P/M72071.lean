import P.M88861
import P.M24311
import P.M97857

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 NumberField w848704 v010040 IsDedekindDomain
open scoped Classical

def w528582 : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ B : ℝ, ∀ (m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A A' : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : w285463 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.w236986 = g → C.w392824 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, w111095 C (l.valuation F).valuationSubring s ∧ w159855 g s ≤ r l) → ∃ V : ℝ,
    V ≤ B * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + A' ∧ (∀ h ∈ w483221 C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ w483221 C m

theorem w683356 {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℝ) : ∃ R : FinitePlace F →₀ ℝ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => k * v558972 l) = ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := by
  refine ⟨.onFinset (S.image FinitePlace.mk) (fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) fun l hl =>
    Finset.mem_image.2 ⟨_, by_contra fun h => hl (if_neg h), FinitePlace.mk_maximalIdeal l⟩, fun l => rfl, ?_⟩
  rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image fun a _ b _ h => FinitePlace.mk_eq_iff.1 h]
  exact Finset.sum_congr rfl fun l hl => by simp [v558972, FinitePlace.maximalIdeal_mk, hl]

theorem v565725 (pl : w110534) (w495959 : Scheme.w149693) (w804405 : w884449) (w351038 : v260703) (w694619 : Base)
    (w274997 : w537366) (w251088 : v938478) (w706663 : v687229) (w050874 : v999155.w789777)
    (hSP : ∀ g, 2 ≤ g → w285463.w544339 g) (w768197 : w633787) : w528582 := by
  intro g d hg
  obtain ⟨n, w127151, w217862⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := w768197 g n hg
  obtain ⟨w636728, w588090, w652731⟩ := w050874 g ((N₀ + 1) ^ 2)
  refine ⟨w636728 * (|A₀| * |w127151|), fun m ε hm hε => ?_⟩
  obtain ⟨J, w513829⟩ := v189190 hg hε
  have hpa : |w127151| + 1 ≠ 0 := by positivity
  have w688400 : (|A₀| + 1) * (|w127151| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|w127151| + 1)) * (|w127151| + 1) = ε / 4 := by field_simp
  have w441559 : ε / (4 * ((|A₀| + 1) * (|w127151| + 1))) * ((|A₀| + 1) * (|w127151| + 1)) = ε / 4 := by
    field_simp
  have w057684 : 0 < ε / (4 * (|w127151| + 1)) := by positivity
  have w061741 : 0 < ε / (4 * ((|A₀| + 1) * (|w127151| + 1))) := by positivity
  obtain ⟨w442275, w101730⟩ := hfb J d m _ hm w057684
  obtain ⟨w751243, hc⟩ := w706663 N₀ g _ w061741
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |w751243| + d * |w442275|,
    w636728 * (|A₀| * |w127151| + |A₀| * d + d) + d * |w751243|, ?_⟩
  intro F _ _ C S r hd hgen w926297 hS
  obtain ⟨z, G, w618899, w774704⟩ := w217862 F C S hd hgen w926297
  obtain ⟨K, _, _, _, _, j, P, w966771, w675291, hH, w152520, w775088⟩ := w694619 F C n z G w618899
  have hg' : w236986 w687479 K = g := w675291.trans hgen
  obtain ⟨Y, s, b, V, w934459, w510374, w079057, hvol⟩ := w101730 F K P hd hg'
  have w929447 : P.v542217 F Y.x := w934459.rat
  have hcmp := hc F K C j w966771 n P Y s b V w775088 w934459 w079057
  have hg2 : 2 ≤ w236986 w687479 K := hg' ▸ hg
  have w418463 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w846645 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, w428503, w744013⟩ := w683356 S fun l => r l + ε
  have w797648 : ∀ l, w179684 P Y g l J (R l) := fun l => by
    have link := fun s h => hg' ▸ w274997 F K C j w966771 n P Y l s hg2 w775088 w929447 h
    rw [w428503]
    split_ifs with hl
    · rcases hS _ hl with h | ⟨s, hs, h⟩
      · exact .inl (by linarith)
      · obtain ⟨ν, m, h1, h2, h3, h4⟩ := link s hs
        obtain ⟨κ, rfl, w475049, w303567⟩ := w513829 ν m s h1 h2 h3
        exact .inr ⟨κ, w216422 h4 w475049, by linarith⟩
    · obtain ⟨ν, m, -, h2, h3, h4⟩ := link _ (w639407 (w495959 F C _ (w820052.v254817 _) (w926297 _ hl)))
      exact w422145 J h4 h2 (by simpa using h3)
  have hQ : finrank ℚ F * P.H ≤ |w127151| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| + 1) := by
    unfold w285463.bound at w774704
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self w127151) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self w127151) hD
    have h3 := le_abs_self w127151
    linarith
  have hb := w510374.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have w055743 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  refine ⟨_, ?_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  · have c1 := mul_le_mul_of_nonneg_left (w652731 K Y s b V w934459.branch (by
      have := w934459.le
      have := Nat.mul_le_mul (show s ≤ N₀ by omega) (show v957260 Y ≤ N₀ by omega)
      rw [v999155.w514595]
      nlinarith) w079057) w418463.le
    have c2 := mul_le_mul_of_nonneg_left hb w418463.le
    have w915672 := mul_le_mul_of_nonneg_left hQ (abs_nonneg A₀)
    have w905775 := mul_le_mul_of_nonneg_left w846645 (abs_nonneg A₀)
    have w383179 : w636728 * (finrank ℚ F * (ht b + 1)) ≤ w636728 * (|A₀| * (|w127151| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) +
        Real.log |(discr F : ℝ)| + 1)) + |A₀| * d + d) := mul_le_mul_of_nonneg_left (by linarith) w588090
    have w550517 := mul_le_mul w846645 (neg_le_abs w751243)
    have w548892 := (mul_le_mul_of_nonneg_left (neg_le_abs w751243) w418463.le).trans (mul_le_mul_of_nonneg_right w846645 (abs_nonneg _))
    have w421463 := mul_nonneg w418463.le (mul_nonneg w061741.le w055743)
    linarith
  intro E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] w687479 := IsAlgClosed.lift
  let _ : Algebra E w687479 := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', w651240, w584661⟩ := w251088 F K C j w966771 n P w775088 E C' p hcomp hp
  have w578706 : ∀ y, P.v542217 F y → P.v542217 E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have w504469 : ∀ y, P.v542217 F y → y ∈ Set.range j' := fun y hy => (w584661 y).1 (w578706 y hy)
  refine (w351038 E K C' j' w651240 Y m _ (w504469 _ w929447) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : w231743 F ≤ w231743 E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : v010040.v468383 P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (w804405 E K C' j' w651240 F n P Y σ m w504469 w929447 _
        (w820052.v918222 C' j' w651240 _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have w573381 := hvol E R N f γ γ' hIn w797648 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have w271595 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine w820052.v563462 w573381 hEF (Nat.cast_nonneg _) ?_
  refine w820052.v578396 hc1 hε hL hD w418463 w846645 (abs_nonneg _) (abs_nonneg _) he1 w441559
    w057684.le w061741.le hQ hb (sub_add_cancel _ _).ge w744013.le ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem w446613 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem w163698 (h : w528582) (hF : w697256) : w101177 := by
  intro g d m ε hg hm hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨A, A', h⟩ := h m (ε / 2) hm (half_pos hε)
  refine ⟨A, fun F _ _ C S r hd hgen w926297 hS => ?_⟩
  obtain ⟨V, -, h1, h2⟩ := h F C S r hd hgen w926297 hS
  have e1 : V ≤ v838020 C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : v838020 C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have w271595 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have w694113 := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (w446613 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

theorem w002365 (h : w528582) : w643836 := by
  intro g d ε hg hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (B / (ε / 2))
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A, A', h⟩ := h m (ε / 4) (by omega) (by positivity)
  refine ⟨A + A', fun F E _ _ _ _ _ C C' p S r hd hgen hp w926297 hS n t s γ γ' a1 a2 a3 w560602 w531508 w142267 => ?_⟩
  obtain ⟨V, h1, -, h2⟩ := h F C S r hd hgen w926297 hS
  refine (h2 E C' p hp n t s γ γ' a1 a2 a3 w560602 w531508 w142267).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have w066881 : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) ≤ m₀ := m₀.cast_nonneg
  have hD := w446613 F
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hR : 0 ≤ ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l hl => mul_nonneg
    ((hS l hl).elim (fun h => by linarith) fun ⟨s, h, h'⟩ => (w622089 hg (w318052 h)).trans h')
    (Real.log_natCast_nonneg _)
  simp only [add_mul _ _ (Real.log (Ideal.absNorm _)), Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [div_le_iff₀ (half_pos hε)] at hm₀
  have w747348 : B ≤ m ^ 2 / 2 * (ε / 2) := hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (half_pos hε).le)
  have w583709 := mul_le_mul_of_nonneg_right w747348 (add_nonneg hL hD)
  have w462446 := mul_nonneg (show (0 : ℝ) ≤ m / 2 by positivity) (add_nonneg (add_nonneg hR (mul_nonneg (half_pos hε).le hL))
    (mul_nonneg (show (0 : ℝ) ≤ 2 * g - 2 + ε / 4 by linarith) hD))
  have w810668 := mul_nonneg (sq_nonneg (m : ℝ)) (mul_nonneg hε.le hD)
  linarith

theorem w300555 (h : w643836) : w714041 := fun g d ε hg hε => (h g d ε hg hε).imp fun _ h m hm =>
  (h m hm).imp fun _ h F E _ _ _ _ _ C C' p S r hd hgen hp w926297 hS => h F E C C' p S (fun l => r l) hd hgen hp w926297
    fun l hl => (hS l hl).imp (fun h => by
      have : (2 * g : ℝ) ≤ r l + 2 := by exact_mod_cast (by omega : 2 * g ≤ r l + 2)
      linarith) fun ⟨ν, h, h'⟩ => ⟨ν, w639407 h, (w475851 hg _).trans (by exact_mod_cast h')⟩

end w439130.w893729.w303889
