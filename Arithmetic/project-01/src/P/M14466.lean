import P.M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.M
open Polynomial NumberField Height Module

theorem w937067 {E : Type} [Field E] (x : E) : (![x, 1] : Fin 2 → E) ≠ 0 := fun h => by
  simpa using congrFun h 1

theorem w660693 {K : Type} [Field K] [NumberField K] {de : ℕ} (f : w247009 K de)
    (w713276 : ∀ v : Fin 2 → K, v ≠ 0 → f.v089970 v ≠ 0)
    (hmul : ∀ v : Fin 2 → K, v ≠ 0 → v568754.w573381 f (f.v089970 v) = de * v568754.w573381 f v) :
    ∀ (i : ℕ) (v : Fin 2 → K), v ≠ 0 →
      f.v089970^[i] v ≠ 0 ∧ v568754.w573381 f (f.v089970^[i] v) = (de : ℝ) ^ i * v568754.w573381 f v := by
  intro i
  induction i with
  | zero => intro v w573381; simp [w573381]
  | succ i ih =>
    intro v w573381
    obtain ⟨h1, h2⟩ := ih v w573381
    rw [Function.iterate_succ_apply']
    exact ⟨w713276 _ h1, by rw [hmul _ h1, h2, pow_succ]; ring⟩

theorem w164426 (w743280 : v568754.w030224) (w399601 : v568754.w323815) {K : Type} [Field K] [NumberField K] {de : ℕ}
    (hde : 2 ≤ de) (f : w247009 K de) (w534748 V : ℝ)
    (w713276 : ∀ v : Fin 2 → K, v ≠ 0 → f.v089970 v ≠ 0)
    (h3 : ∀ v : Fin 2 → K, v ≠ 0 → 0 ≤ v568754.w573381 f v ∧ |v568754.w573381 f v - logHeight v| ≤ w534748 * v568754.v115716 f ∧
      v568754.w573381 f (f.v089970 v) = de * v568754.w573381 f v)
    (hV : 4 * w534748 * v568754.v115716 f ≤ V) (i : ℕ) (hi : 1 ≤ i) :
    w775258 V (de ^ i) {x : K | ((de ^ i : ℕ) : ℝ) * v568754.w573381 f ![x, 1] ≤ V} := by
  obtain ⟨g, hg⟩ := w743280 K de i f
  refine w399601 K (de ^ i) g V _ (Nat.one_le_pow _ _ (by omega)) fun x hx => ?_
  obtain ⟨hn, w571671⟩ := w660693 f w713276 (fun v w573381 => (h3 v w573381).2.2) i _ (w937067 x)
  obtain ⟨h0, hab, -⟩ := h3 _ (w937067 x)
  obtain ⟨-, hab', -⟩ := h3 _ hn
  rw [hg, logHeight₁_eq_logHeight]
  have hx' : ((de ^ i : ℕ) : ℝ) * v568754.w573381 f ![x, 1] ≤ V := hx
  have h2 : (2 : ℝ) ≤ ((de ^ i : ℕ) : ℝ) := by
    have : 2 ≤ de ^ i := le_trans hde (Nat.le_self_pow (by omega) de)
    exact_mod_cast this
  push_cast at hx' h2
  rw [abs_le] at hab hab'
  rw [w571671] at hab'
  nlinarith [mul_le_mul_of_nonneg_right h2 h0]

theorem w999768 {E : Type} [Field E] (A B : E[X]) (N : ℕ) (hN : 1 ≤ N) (hcop : IsCoprime A B)
    (htop : A.coeff N ≠ 0 ∨ B.coeff N ≠ 0) : B ≠ 0 ∧ ∀ c : E, A - C c * B ≠ 0 := by
  have hconst : ∀ p : E[X], IsUnit p → p.coeff N = 0 := fun p hp => by
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hp), coeff_C, if_neg (by omega)]
  refine ⟨fun h => ?_, fun c h => ?_⟩
  · subst h
    have hu : IsUnit A := isCoprime_zero_right.mp hcop
    rcases htop with h | h
    · exact h (hconst A hu)
    · exact h (by simp)
  · have hAB : A = C c * B := sub_eq_zero.mp h
    have hu : IsUnit B := by
      rw [hAB] at hcop
      obtain ⟨u, v, huv⟩ := hcop
      exact isUnit_iff_exists_inv.mpr ⟨u * C c + v, by rw [← huv]; ring⟩
    rcases htop with h' | h'
    · exact h' (by rw [hAB, coeff_C_mul, hconst B hu, mul_zero])
    · exact h' (hconst B hu)

theorem w420051 (m0 : v568754.v132643) (w894543 : v568754.w654583) (w743280 : v568754.w030224) (w399601 : v568754.w323815) (w617312 : v568754.w456561) (w708603 : v568754.w849695) :
    v568754.w561542 := by
  intro de hde
  obtain ⟨w534748, w234689, h3⟩ := w894543 de hde
  refine ⟨4 * w534748, by linarith, ?_⟩
  have fac : ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (v : Fin 2 → K), v ≠ 0 →
      0 ≤ v568754.w573381 f v ∧ |v568754.w573381 f v - logHeight v| ≤ w534748 * v568754.v115716 f ∧ v568754.w573381 f (f.v089970 v) = de * v568754.w573381 f v :=
    fun K _ _ f v w573381 => ⟨(h3 K f v w573381).2.1, (h3 K f v w573381).2.2.1, (h3 K f v w573381).2.2.2.1⟩
  have w713276 : ∀ (K : Type) [Field K] (f : w247009 K de) (v : Fin 2 → K), v ≠ 0 → f.v089970 v ≠ 0 :=
    fun K _ f => (m0 K de f).2.2.2.2.2.2.2.1
  have w438084 : ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de), 0 ≤ v568754.v115716 f := by
    intro K _ _ f
    unfold v568754.v115716 w458449
    have := logHeight_nonneg (w029893 de ![f.F, f.G])
    positivity
  intro K _ _ f U hU
  have w041014 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨fun i hi => w164426 w743280 w399601 hde f w534748 _ (w713276 K f) (fac K f) (by linarith) i hi, ?_⟩
  intro P i₀ i₁ J X hs₀ hs₁ hE hX L _ _ s
  obtain ⟨g, hlift⟩ := w617312 K L s de f
  obtain ⟨w240261, -, hvs⟩ := w708603 de hde K L s f g hlift
  obtain ⟨g', hg'⟩ := w743280 L de J g
  obtain ⟨w513159, w308868, hcop, htop, -, -, w700420, -, -⟩ := m0 L (de ^ J) g'
  have w718289 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hUg : 4 * w534748 * v568754.v115716 g ≤ U * finrank ℚ L := by
    have h : (finrank ℚ K : ℝ) * (4 * w534748 * v568754.v115716 g) ≤ finrank ℚ K * (U * finrank ℚ L) := by
      calc (finrank ℚ K : ℝ) * (4 * w534748 * v568754.v115716 g) = 4 * w534748 * (finrank ℚ K * v568754.v115716 g) := by ring
        _ = 4 * w534748 * (finrank ℚ L * v568754.v115716 f) := by rw [w240261]
        _ = finrank ℚ L * (4 * w534748 * v568754.v115716 f) := by ring
        _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hU w718289.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h w041014
  have w400209 : 1 ≤ de ^ J := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hB₁, hB₀⟩ := w999768 (v568754.w255389 g'.F) (v568754.w255389 g'.G) (de ^ J) w400209 hcop htop
  have w996026 := fac L g
  have w453135 := w660693 g (w713276 L g) (fun v w573381 => (w996026 v w573381).2.2)
  have hi₀ : 1 ≤ i₀ := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · exfalso
      have h1 := P.hm
      have h2 := P.w078760
      rw [hs₀, h, pow_zero, one_pow] at h1
      omega
    · exact h
  have hi₁ : 1 ≤ i₁ := by
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · exfalso
      have h1 := P.hs₁
      have h2 := P.w078760
      rw [hs₁, h, pow_zero] at h1
      omega
    · exact h
  have w382437 := w438084 L g
  refine ⟨⟨fun x => v568754.w573381 g ![x, 1], fun x => (w996026 _ (w937067 x)).1, fun x => ?_,
    v568754.w255389 g'.F, v568754.w255389 g'.G, by rw [hE]; exact w513159, by rw [hE]; exact w308868, hB₁, hB₀,
    fun x hx => ?_, ?_, ?_⟩, ?_⟩
  ·
    show |v568754.w573381 g ![x, 1] - logHeight₁ x| ≤ U * finrank ℚ L
    rw [logHeight₁_eq_logHeight]
    have h := (w996026 _ (w937067 x)).2.1
    nlinarith
  ·
    have hw : (![(v568754.w255389 g'.F).eval x, (v568754.w255389 g'.G).eval x] : Fin 2 → L) ≠ 0 := fun h =>
      hx (by simpa using congrFun h 1)
    have e1 : (![(v568754.w255389 g'.F).eval x / (v568754.w255389 g'.G).eval x, 1] : Fin 2 → L) =
        ((v568754.w255389 g'.G).eval x)⁻¹ • ![(v568754.w255389 g'.F).eval x, (v568754.w255389 g'.G).eval x] := by
      funext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [hx]
    show v568754.w573381 g ![(v568754.w255389 g'.F).eval x / (v568754.w255389 g'.G).eval x, 1] = (P.E : ℝ) * v568754.w573381 g ![x, 1]
    rw [e1, (h3 L g _ hw).2.2.2.2.1 _ (inv_ne_zero hx), ← w700420, hg', (w453135 J _ (w937067 x)).2, hE]
    push_cast
    ring
  ·
    show w775258 (U * finrank ℚ L) P.s₀ {x | (P.s₀ : ℝ) * v568754.w573381 g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₀]
    exact w164426 w743280 w399601 hde g w534748 _ (w713276 L g) w996026 hUg i₀ hi₀
  ·
    show w775258 (U * finrank ℚ L) P.s₁ {x | (P.s₁ : ℝ) * v568754.w573381 g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₁]
    exact w164426 w743280 w399601 hde g w534748 _ (w713276 L g) w996026 hUg i₁ hi₁
  ·
    intro x hx
    obtain ⟨hx1, hxh⟩ := hX x hx
    obtain ⟨w920957, w571671⟩ := hvs ![x, 1] (w937067 x)
    have w410163 : (fun i => s ((![x, 1] : Fin 2 → K) i)) = ![s x, 1] := by
      funext i
      fin_cases i <;> simp
    rw [w410163] at w920957 w571671
    obtain ⟨c, hc, w144612⟩ := w571671 J
    have hB : (![(v568754.w255389 g'.F).eval (s x), (v568754.w255389 g'.G).eval (s x)] : Fin 2 → L) =
        c • fun i => s (f.v089970^[J] ![x, 1] i) := by
      rw [← w700420, hg', w144612]
    have hb1 := congrFun hB 1
    have w055743 := congrFun hB 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at w055743 hb1
    refine ⟨?_, ?_, ?_⟩
    · show (v568754.w255389 g'.G).eval (s x) ≠ 0
      rw [hb1]
      exact mul_ne_zero hc ((_root_.map_ne_zero s).mpr hx1)
    · show s (f.v089970^[J] ![x, 1] 0 / f.v089970^[J] ![x, 1] 1) =
        (v568754.w255389 g'.F).eval (s x) / (v568754.w255389 g'.G).eval (s x)
      rw [w055743, hb1, map_div₀, mul_div_mul_left _ _ hc]
    · show (P.E : ℝ) * P.s₀ * v568754.w573381 g ![s x, 1] ≤ U * finrank ℚ L
      have h : (finrank ℚ K : ℝ) * ((P.E : ℝ) * P.s₀ * v568754.w573381 g ![s x, 1]) ≤
          finrank ℚ K * (U * finrank ℚ L) := by
        calc _ = (P.E : ℝ) * P.s₀ * (finrank ℚ K * v568754.w573381 g ![s x, 1]) := by ring
          _ = (P.E : ℝ) * P.s₀ * (finrank ℚ L * v568754.w573381 f ![x, 1]) := by rw [w920957]
          _ = finrank ℚ L * ((P.E : ℝ) * P.s₀ * v568754.w573381 f ![x, 1]) := by ring
          _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hxh         w718289.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h w041014

end w018216.M
