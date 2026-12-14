import P.M64888
import P.M72071
import P.M89519
import P.M06890
import P.M54204
import P.M10930
import P.M76735

noncomputable section

namespace w439130.w893729.w303889.w599726
open Module w902588 NumberField w848704 v010040 IsDedekindDomain w618655
open scoped Classical

theorem v189190 {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) {J : ℕ} (w513829 : (2 * g - 2 + 3 * dim g 2) / ε ≤ J)
    (ν : ℕ) (m : ℕ → ℕ) (s : ℝ) (hν : ν ≤ dim g 2) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s) : ∃ κ : v190655 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.w159855 ≤ w159855 g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, a0, a1, e⟩ := w477239 hg s
  have w847787 : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 w847787.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, w456038, w475049, w303567⟩ : ∃ κ : v190655 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ w847787.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [v190655.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, w456038, fun j hj => w475049 j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 w847787
  have w747348 : κ.α ≤ α := le_of_mul_le_mul_right (w303567 ▸ f1) w847787
  have w583709 : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ w847787]; linarith
  have w462446 : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [w475049 i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have w810668 : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.w078998 w747348 2) (w456038 ▸ w462446) (by positivity) (by positivity)
  have w623347 : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have w355749 : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' w847787]
    rw [div_le_iff₀ hε] at w513829
    linarith
  have w331617 := mul_le_mul_of_nonneg_left w583709 (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, v190655.w159855]
  linarith

def w098101 : Prop := ∃ c : ℕ × ℕ × ℕ × w639696 → ℝ, w733139 c ∧ ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε →
  ∃ A : ℝ, A = c (g, d, m, v874003 ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : w285463 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.w236986 = g → C.w392824 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, w111095 C (l.valuation F).valuationSubring s ∧ w159855 g s ≤ r l) → ∃ V : ℝ,
    (∀ h ∈ w483221 C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ w483221 C m

theorem v565725 (w495959 : Scheme.w149693) (w804405 : w884449) (w351038 : v260703) (w694619 : Base)
    (w274997 : w537366) (w251088 : v938478) (w706663 : w703651) (hSP : w660504) (w768197 : w569838) : w098101 := by
  obtain ⟨cn, w032096, w482155, ta, hSP⟩ := hSP
  obtain ⟨cN, c₀, cf, w975862, t₀, w589363, w768197⟩ := w768197
  obtain ⟨cc, w525304, w706663⟩ := w706663
  obtain ⟨w175595, w737277, w683407⟩ : ∃ c : ℕ × ℕ × ℕ × w639696 → ℕ, w733139 c ∧ ∀ p,
      c p = ⌈(2 * p.1 - 2 + 3 * ((2 * 2 - 1) * (p.1 - 1) : ℕ) : ℝ) / p.2.2.2.val⌉₊ :=
    ⟨_, (w733139.w293518 (by fun_prop) (by fun_prop)).v365686, fun _ => rfl⟩
  obtain ⟨c1, t1, e1⟩ : ∃ c : ℕ × ℕ × ℕ × w639696 → w639696, w733139 c ∧ ∀ p,
      c p = v874003 (p.2.2.2.val / (4 * (|w032096 (p.1, p.2.1)| + 1))) :=
    ⟨_, w733139.w874928 (by fun_prop) (by fun_prop) fun p => by linarith [abs_nonneg (w032096 (p.1, p.2.1))], fun _ => rfl⟩
  obtain ⟨c2, t2, e2⟩ : ∃ c : ℕ × ℕ × ℕ × w639696 → w639696, w733139 c ∧ ∀ p,
      c p = v874003 (p.2.2.2.val / (4 * ((|c₀ (p.1, cn (p.1, p.2.1))| + 1) * (|w032096 (p.1, p.2.1)| + 1)))) :=
    ⟨_, w733139.w874928 (by fun_prop) (by fun_prop) fun p => by
      nlinarith [abs_nonneg (w032096 (p.1, p.2.1)), abs_nonneg (c₀ (p.1, cn (p.1, p.2.1)))], fun _ => rfl⟩
  refine ⟨fun p => (p.2.2.1 : ℝ) * ((p.2.2.1 : ℝ) - 1) / 2 * p.2.2.2.val + p.2.2.2.val * p.2.1 +
    p.2.1 * |cc (cN (p.1, cn (p.1, p.2.1)), p.1, c2 p)| +
    p.2.1 * |cf (p.1, cn (p.1, p.2.1), w175595 p, p.2.1, p.2.2.1, c1 p)|, by fun_prop, fun g d m ε hg hm hε => ?_⟩
  obtain ⟨n, w127151, en, w986238, w217862⟩ := hSP g d hg
  obtain ⟨N₀, A₀, w240417, e₀, hfb⟩ := w768197 g n hg
  obtain ⟨J, w340835⟩ : ∃ J, J = w175595 (g, d, m, v874003 ε) := ⟨_, rfl⟩
  have w513829 := v189190 hg hε (J := J) (by rw [w340835, w683407]; exact Nat.le_ceil _)
  have hpa : |w127151| + 1 ≠ 0 := by positivity
  have w688400 : (|A₀| + 1) * (|w127151| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|w127151| + 1)) * (|w127151| + 1) = ε / 4 := by field_simp
  have w441559 : ε / (4 * ((|A₀| + 1) * (|w127151| + 1))) * ((|A₀| + 1) * (|w127151| + 1)) = ε / 4 := by
    field_simp
  have w057684 : 0 < ε / (4 * (|w127151| + 1)) := by positivity
  have w061741 : 0 < ε / (4 * ((|A₀| + 1) * (|w127151| + 1))) := by positivity
  obtain ⟨w442275, w160708, w101730⟩ := hfb J d m _ hm w057684
  obtain ⟨w751243, w382967, hc⟩ := w706663 N₀ g _ w061741
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |w751243| + d * |w442275|, by
    simp only [e1, e2, w160708, w382967, w340835, w240417, e₀, en, w986238], ?_⟩
  clear w160708 w382967 w340835 w240417 e₀ en w986238 e1 e2 w683407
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
  refine ⟨_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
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

theorem w163698 (h : w098101) (hF : w697256) : w672863 := by
  obtain ⟨c, w525304, h⟩ := h
  have t : w733139 fun p : ℕ × ℕ × ℕ × w639696 => v874003 (p.2.2.2.val / 2) :=
    w733139.w874928 (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, p.2.2.1, v874003 (p.2.2.2.val / 2)),
    w525304.comp (.v908891 (by fun_prop) (.v908891 (by fun_prop) (.v908891 (by fun_prop) t))), fun g d m ε hg hm hε => ?_⟩
  obtain ⟨A, eA, h⟩ := h g d m (ε / 2) hg hm (half_pos hε)
  refine ⟨A, eA, fun F _ _ C S r hd hgen w926297 hS => ?_⟩
  obtain ⟨V, h1, h2⟩ := h F C S r hd hgen w926297 hS
  have e1 : V ≤ v838020 C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : v838020 C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have w271595 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have w694113 := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (w446613 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

end w439130.w893729.w303889.w599726

namespace w439130.w618655
open w893729 w303889

theorem w153632 : w931908 := fun g l f c p b =>
  have w470490 := w246902 g.w593544
  w599726.w163698 (w599726.v565725 g.w629437 (w072394 g.w482450 g.w593544 g.w897379 g.w581213 w470490)
    (w294506 g.w482450 g.place g.w593544 g.w897379 g.w196243 g.w739400 g.w647993 g.w799321 g.w983050 w470490)
    (w021488 g.w593544 g.w897379 g.w196243 g.w647993 g.w790223 g.w719260) l (w728429 g.w593544 g.place) c p b) f

end w439130.w618655
