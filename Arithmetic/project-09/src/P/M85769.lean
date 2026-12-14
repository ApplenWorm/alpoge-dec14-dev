module
public import P.M83298
public import P.M67825

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v131027.w870039
open Module w351061 Filter w439130.V.w564828 w439130.V.w564828.v786994 w439130.V.w564828.v131027 w439130.V.w564828.v131027.w742709

section Local
variable {ι : Type} [Fintype ι] {r : ℕ}
open Matrix

theorem w308724 {a b : ℚ} (ha : a ≤ 1) (w055743 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb w055743 zero_le_one).trans_eq (one_mul 1)


theorem w938044 (N : Matrix (Fin r) (Fin r) ℚ) (u : Fin r → ℚ) (k : Fin r) :
    (u ᵥ* N⁻¹) k = (N.updateRow k u).det / N.det := by
  rw [Matrix.inv_def, Matrix.vecMul_smul, ← Matrix.mulVec_transpose, Matrix.adjugate_transpose,
    ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
    Matrix.det_transpose, Ring.inverse_eq_inv', div_eq_inv_mul]

theorem w738627 (w : AbsoluteValue ℚ ℝ) (A : ι → Fin r → ℚ) (hA : 0 < v542752 w A) :
    ∃ g : Fin r → ι, (Matrix.of fun b a => A (g b) a).det ≠ 0 ∧
      ∀ f, ∃ c : Fin r → ℚ, (∀ k, w (c k) ≤ 1) ∧ ∀ a, A f a = ∑ k, c k * A (g k) a := by
  classical
  have w713276 : Nonempty (Fin r → ι) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [v542752] at hA
  obtain ⟨g, hg⟩ := exists_eq_ciSup_of_finite (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det)
  set N : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun b a => A (g b) a with hN
  have hvol : w N.det = v542752 w A := hg
  have w557112 : N.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hvol
    linarith
  refine ⟨g, w557112, fun f => ⟨A f ᵥ* N⁻¹, fun k => ?_, fun a => ?_⟩⟩
  · rw [w938044, map_div₀, div_le_one (w.pos w557112), hvol]
    have e : N.updateRow k (A f) = Matrix.of fun b a => A (Function.update g k f b) a := by
      ext b a
      by_cases hb : b = k
      · subst hb; simp
      · simp [Matrix.updateRow_apply, hb, hN]
    rw [e]
    exact le_ciSup (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det) (Finite.bddAbove_range _)
      (Function.update g k f)
  · have e : (A f ᵥ* N⁻¹) ᵥ* N = A f := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr w557112), Matrix.vecMul_one]
    conv_lhs => rw [← e]
    simp [Matrix.vecMul, dotProduct, hN]

theorem w337850 {B : Matrix (Fin r) (Fin r) ℚ} {m : ℝ} (h : ∀ i j, |(B i j : ℝ)| ≤ m) :
    |(B.det : ℝ)| ≤ r.factorial * m ^ r := by
  have e : (B.map (Rat.castHom ℝ)).det = (B.det : ℝ) := ((Rat.castHom ℝ).map_det B).symm
  have := Matrix.det_le (A := B.map (Rat.castHom ℝ)) (abv := AbsoluteValue.abs) (x := m)
    (fun i j => by simpa using h i j)
  rw [e] at this
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

def w724940 (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ) (θ : Fin r → ℚ) :
    Prop :=
  θ ≠ 0 ∧ (∀ w, ∃ (g : Fin r → ι) (c : Fin r → ℚ), (Matrix.of fun b a => R w (g b) a).det ≠ 0 ∧
      (∀ k, w440787 w (c k) ≤ w.elim ρ fun _ => 1) ∧ ∀ a, θ a = ∑ k, c k * R w (g k) a) ∧
    ∀ a, ((D : ℚ) * θ a).den = 1 ∧ |(θ a : ℝ)| ≤ r * ρ * M

def w990351 (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ)
    (e : Matrix (Fin r) (Fin r) ℚ) (P : ℕ) : Prop :=
  e.det ≠ 0 ∧ (∀ w f a, w440787 w (∑ b, R w f b * e b a) ≤ w.elim (r * 3 ^ r / ρ) fun _ => 1) ∧ 0 < P ∧
    (P : ℝ) ≤ (r.factorial * (D * M) ^ r) ^ Fintype.card (Fin r → ι) ∧
    ∀ b a, ((P : ℚ) * e b a).den = 1 ∧ |(e b a : ℝ)| ≤ r * (r.factorial * (D * M) ^ r) * (D * (3 ^ r / ρ))

theorem w628774 (w683356 : w110534) (short : w503090) (x : ι → Fin r → ℚ)
    (R : Option Nat.Primes → ι → Fin r → ℚ) (w593010 : ∀ w f, R w f = x f ∨ R w f = 0)
    (hR : ∀ w, 0 < v542752 (v485645 w) (R w)) {ρ : ℝ} (hρ : 0 < ρ) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ f a, ((D : ℚ) * x f a).den = 1) {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ f a, |(x f a : ℝ)| ≤ M) :
    (∃ θ, w724940 R ρ D M θ) ∨ ∃ e P, w990351 R ρ D M e P := by
  classical
  choose g hg hc using fun w => w738627 (v485645 w) (R w) (hR w)
  have hgx : ∀ w b, R w (g w b) = x (g w b) := by
    intro w b
    rcases w593010 w (g w b) with h | h
    · exact h
    · exact absurd (Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [h]) (hg w)
  set N : Option Nat.Primes → Matrix (Fin r) (Fin r) ℚ := fun w => Matrix.of fun b a => R w (g w b) a with hN
  have w374197 : ∀ w, N w = Matrix.of fun b a => x (g w b) a := fun w => by ext b a; simp [hN, hgx]
  have hfin : (Set.range fun q : Nat.Primes => N (some q)).Finite :=
    (Set.finite_range fun h : Fin r → ι => Matrix.of fun b a => x (h b) a).subset (by
      rintro _ ⟨q, rfl⟩
      exact ⟨g (some q), (w374197 _).symm⟩)
  have w618899 : ∀ w (z : ℚ), v485645 w z = w440787 w z := w683356.1
  have hint : ∀ (q : Nat.Primes) (z : ℚ), z.den = 1 → padicNorm q z ≤ 1 := fun q z hz => by
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [← Rat.coe_int_num_of_den_eq_one hz]
    exact padicNorm.of_int _
  have hc1 : ∀ (q : Nat.Primes) (z : ℚ), v485645 (some q) z ≤ 1 → padicNorm q z ≤ 1 := fun q z hz => by
    rw [w618899] at hz
    simp only [w440787, Option.elim] at hz
    exact_mod_cast hz
  rcases short (Fin r) (fun q => N (some q)) (N none) ρ hfin (fun q => hg (some q)) (hg none) hρ with
    ⟨θ, w965683, w888096, w262054⟩ | ⟨e, he0, heq, w270717⟩
  · left
    have hsum : ∀ w a, θ a = ∑ k, (θ ᵥ* (N w)⁻¹) k * R w (g w k) a := fun w a => by
      have e : (θ ᵥ* (N w)⁻¹) ᵥ* N w = θ := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg w)), Matrix.vecMul_one]
      conv_lhs => rw [← e]
      simp [Matrix.vecMul, dotProduct, hN]
    refine ⟨θ, w965683, fun w => ⟨g w, θ ᵥ* (N w)⁻¹, hg w, fun k => ?_, hsum w⟩, fun a => ⟨?_, ?_⟩⟩
    · rcases w with _ | q
      · simpa [w440787] using w262054 k
      · have h1 : padicNorm q ((θ ᵥ* (N (some q))⁻¹) k) ≤ 1 := w888096 q k
        simp only [w440787, Option.elim]
        exact_mod_cast h1
    · apply w281849
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      rw [hsum (some q) a, Finset.mul_sum]
      refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
      rw [mul_left_comm, padicNorm.mul]
      refine w308724 (w888096 q k) (padicNorm.nonneg _) ?_
      rw [hgx]
      exact hint q _ (hD _ _)
    · rw [hsum none a]
      push_cast
      calc |∑ k, ((θ ᵥ* (N none)⁻¹) k : ℝ) * (R none (g none k) a : ℝ)| ≤ ∑ _k : Fin r, ρ * M := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (w262054 k) (by rw [hgx]; exact hM _ _) (abs_nonneg _) hρ.le
        _ = r * ρ * M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  · right
    set A : (Fin r → ι) → Matrix (Fin r) (Fin r) ℚ := fun h => Matrix.of fun b a => (D : ℚ) * x (h b) a with hA
    set w849624 : (Fin r → ι) → Matrix (Fin r) (Fin r) ℤ :=
      fun h => Matrix.of fun b a => ((D : ℚ) * x (h b) a).num with w396391
    have w428092 : ∀ h, (Int.castRingHom ℚ).mapMatrix (w849624 h) = A h := fun h => by
      ext b a
      simp [hA, w396391, Rat.coe_int_num_of_den_eq_one (hD _ _)]
    have w152692 : ∀ h, (((w849624 h).det : ℤ) : ℚ) = (A h).det := fun h => by
      rw [← w428092 h, ← RingHom.map_det]
      rfl
    have hadj : ∀ h b k, ∃ z : ℤ, (A h).adjugate b k = z := fun h b k =>
      ⟨(w849624 h).adjugate b k, by rw [← w428092 h, ← RingHom.map_adjugate]; rfl⟩
    have hAN : ∀ w, A (g w) = (D : ℚ) • N w := fun w => by
      ext b a
      simp [hA, w374197]
    have hΔ : ∀ w, (w849624 (g w)).det ≠ 0 := fun w h0 => by
      have e := w152692 (g w)
      rw [h0, hAN, Matrix.det_smul, Int.cast_zero] at e
      exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD0.ne')) (hg w) e.symm
    have w036682 : ∀ h, (A h).det • e = (A h).adjugate * (A h * e) := fun h => by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    set S := Finset.univ.filter fun h : Fin r → ι => (w849624 h).det ≠ 0 with hS
    set P : ℕ := ∏ h ∈ S, ((w849624 h).det).natAbs with hP
    have hmem : ∀ w, g w ∈ S := fun w => by simp [hS, hΔ w]
    have w010114 : ∀ w, P = ((w849624 (g w)).det).natAbs * ∏ h ∈ S.erase (g w), ((w849624 h).det).natAbs := fun w =>
      (Finset.mul_prod_erase S _ (hmem w)).symm
    have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD0
    have w696391 : (1 : ℝ) ≤ D * M := by nlinarith
    have w914168 : ∀ h b a, |((A h b a : ℚ) : ℝ)| ≤ D * M := fun h b a => by
      simp only [hA, Matrix.of_apply]
      push_cast
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
      exact mul_le_mul_of_nonneg_left (hM _ _) (Nat.cast_nonneg _)
    have w873591 : ∀ h, |((w849624 h).det : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h => by
      have := w337850 (w914168 h)
      rw [← w152692] at this
      simpa using this
    have w085993 : ∀ h b k, |(((A h).adjugate b k : ℚ) : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h b k => by
      rw [Matrix.adjugate_apply]
      refine w337850 fun i j => ?_
      by_cases hi : i = k
      · subst hi
        rw [Matrix.updateRow_self, Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · rw [Matrix.updateRow_ne hi]
        exact w914168 h i j
    have w203289 : (1 : ℝ) ≤ r.factorial * (D * M) ^ r :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos r)) (one_le_pow₀ w696391)
    refine ⟨e, P, he0, fun w f a => ?_, Finset.prod_pos fun h hh => Int.natAbs_pos.mpr (Finset.mem_filter.mp hh).2,
      ?_, fun b a => ⟨?_, ?_⟩⟩
    · obtain ⟨c, hcb, hcf⟩ := hc w f
      have e1 : ∑ b, R w f b * e b a = ∑ k, c k * (N w * e) k a := by
        simp only [hcf, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, hN, Matrix.of_apply, mul_assoc]
        exact Finset.sum_comm
      rw [e1]
      rcases w with _ | q
      · simp only [w440787, Option.elim]
        push_cast
        calc |∑ k, (c k : ℝ) * ((N none * e) k a : ℝ)| ≤ ∑ _k : Fin r, 1 * (3 ^ r / ρ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [abs_mul]
              refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
              · have := hcb k
                rw [w618899] at this
                simpa [w440787] using this
              · simpa using w270717 k a
          _ = r * 3 ^ r / ρ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      · have : Fact (q : ℕ).Prime := ⟨q.2⟩
        have h2 : padicNorm q (∑ k, c k * (N (some q) * e) k a) ≤ 1 := by
          refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
          rw [padicNorm.mul]
          exact w308724 (hc1 q _ (hcb k)) (padicNorm.nonneg _) (heq q k a)
        simp only [w440787, Option.elim]
        exact_mod_cast h2
    · rw [hP, Nat.cast_prod]
      calc ∏ h ∈ S, (((w849624 h).det.natAbs : ℕ) : ℝ) ≤ ∏ _h ∈ S, ((r.factorial : ℝ) * (D * M) ^ r) :=
            Finset.prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => by
              rw [Nat.cast_natAbs, Int.cast_abs]
              exact w873591 h
        _ ≤ _ := by
            rw [Finset.prod_const]
            exact pow_le_pow_right₀ w203289 (Finset.card_le_univ _)
    · apply w281849
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have h1 : padicNorm q (((w849624 (g (some q))).det : ℚ) * e b a) ≤ 1 := by
        have h3 := congrFun (congrFun (w036682 (g (some q))) b) a
        rw [Matrix.smul_apply, smul_eq_mul, ← w152692] at h3
        rw [h3, Matrix.mul_apply]
        refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
        rw [padicNorm.mul]
        obtain ⟨z, hz⟩ := hadj (g (some q)) b k
        refine w308724 (by rw [hz]; exact padicNorm.of_int z) (padicNorm.nonneg _) ?_
        rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, padicNorm.mul]
        exact w308724 (padicNorm.of_nat _) (padicNorm.nonneg _) (heq q k a)
      have habs : padicNorm q ((((w849624 (g (some q))).det.natAbs : ℕ) : ℚ)) =
          padicNorm q ((w849624 (g (some q))).det : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        rcases abs_choice ((w849624 (g (some q))).det : ℚ) with h | h <;> rw [h]
        exact padicNorm.neg _
      have e2 : (P : ℚ) * e b a = ((∏ h ∈ S.erase (g (some q)), ((w849624 h).det).natAbs : ℕ) : ℚ) *
          ((((w849624 (g (some q))).det.natAbs : ℕ) : ℚ) * e b a) := by
        rw [w010114 (some q), Nat.cast_mul]
        ring
      rw [e2, padicNorm.mul, padicNorm.mul, habs, ← padicNorm.mul]
      exact w308724 (padicNorm.of_nat _) (padicNorm.nonneg _) h1
    · have hz : (1 : ℝ) ≤ |(((w849624 (g none)).det : ℚ) : ℝ)| := by
        have h4 : (1 : ℝ) ≤ |((w849624 (g none)).det : ℝ)| := by exact_mod_cast Int.one_le_abs (hΔ none)
        simpa using h4
      have h1 := congrFun (congrFun (w036682 (g none)) b) a
      rw [Matrix.smul_apply, smul_eq_mul, ← w152692, Matrix.mul_apply] at h1
      have h2 : |(e b a : ℝ)| ≤ |(((w849624 (g none)).det : ℚ) : ℝ) * (e b a : ℝ)| := by
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) hz
      refine h2.trans ?_
      rw [← Rat.cast_mul, h1]
      push_cast
      calc |∑ k, (((A (g none)).adjugate b k : ℚ) : ℝ) * (((A (g none) * e) k a : ℚ) : ℝ)|
          ≤ ∑ _k : Fin r, ((r.factorial : ℝ) * (D * M) ^ r) * (D * (3 ^ r / ρ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            refine mul_le_mul (w085993 _ b k) ?_ (abs_nonneg _) (by linarith)
            rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            push_cast
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
            exact mul_le_mul_of_nonneg_left (by simpa using w270717 k a) (Nat.cast_nonneg _)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

end Local

end w439130.V.w564828.v131027.w870039

namespace w439130.V.w564828.v131027
open Module w351061 Filter w439130.V.w564828 w439130.V.w564828.v786994 w439130.V.w564828.v131027.w870039
  w439130.V.w564828.v131027.w742709 Matrix

theorem w045436 : w948294 := by
  intro values w580392 w683356 limit short 𝒮 X Φ r v μ hΦ w573381 ε hε
  classical
  obtain ⟨w972854, -, -, -, -, w387907, -, w803168⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  set y : Φ → Fin r → 𝒮.𝔸.L := fun f a => w380655 X v f a with hy
  set xs : ℕ → Φ → Fin r → ℚ := fun i f a => 𝒮.𝔸.val i (y f a) with hxs
  set w608293 : ℕ → Option Nat.Primes → Φ → Fin r → ℚ := fun i w => w581994 X Φ (w380655 X v) i w with w599816
  set ρ : ℕ → ℝ := fun i => Real.exp (-μ * 𝒮.J i) with hρ
  set w962158 : ℕ → ℕ := fun i => ∏ p : Φ × Fin r, (xs i p.1 p.2).den with w547519
  set w892880 : ℕ → ℝ := fun i => 1 + ∑ p : Φ × Fin r, |(xs i p.1 p.2 : ℝ)| with w006910
  have w646646 : ∀ i, 0 ≤ w892880 i := fun i => by simp only [w006910]; positivity
  have w401770 : ∀ i, 0 < ρ i := fun i => Real.exp_pos _
  have hD0 : ∀ i, 0 < w962158 i := fun i => Finset.prod_pos fun p _ => (xs i p.1 p.2).den_pos
  have w774704 : ∀ p : Φ × Fin r, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (xs i p.1 p.2) ≤ C * 𝒮.J i :=
    fun p => 𝒮.𝔸.bounded (y p.1 p.2)
  have w757562 : w733139 𝒮 fun i => (w962158 i : ℝ) := by
    simp only [w547519, Nat.cast_prod]
    exact w460081 _ fun p _ => (w061292 (w774704 p)).1
  have w412504 : w733139 𝒮 w892880 := (w012299 1).add (w504507 _ fun p _ => (w061292 (w774704 p)).2)
  have w166630 : w733139 𝒮 ρ := w745728 (-μ)
  have w398205 : w733139 𝒮 fun i => (3 : ℝ) ^ r / ρ i := by
    have e : (fun i => (3 : ℝ) ^ r / ρ i) = fun i => 3 ^ r * Real.exp (μ * 𝒮.J i) := by
      funext i
      simp only [hρ]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      ring_nf
    rw [e]
    exact (w012299 _).mul (w745728 μ)
  have hvol : ∀ᶠ i in 𝒮.U, ∀ w, 0 < v542752 (v485645 w) (w608293 i w) :=
    (limit 𝒮 X Φ (Fin r) v r v hΦ w573381 w573381 rfl).1.mono fun i hi => hi.1
  have hloc : ∀ᶠ i in 𝒮.U, (∃ θ, w724940 (w608293 i) (ρ i) (w962158 i) (w892880 i) θ) ∨
      ∃ e P, w990351 (w608293 i) (ρ i) (w962158 i) (w892880 i) e P := by
    refine hvol.mono fun i hi => w628774 w683356 short (xs i) (w608293 i) (fun w f => ?_) hi (w401770 i) (hD0 i)
      (fun f a => w688834 (Finset.dvd_prod_of_mem (fun p : Φ × Fin r => (xs i p.1 p.2).den)
        (Finset.mem_univ (f, a))))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun p : Φ × Fin r => |(xs i p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (f, a))))
    by_cases h : X.w806907 i w f
    · left
      funext a
      simp [w599816, w581994, h, hxs, hy]
    · right
      funext a
      simp [w599816, w581994, h]
  have w083319 : ∀ᶠ i in 𝒮.U, ∀ g : Fin r → Φ, (Matrix.of fun b a => xs i (g b) a).det ≠ 0 →
      w693344 v (fun k => (g k : X.K)) ≠ 0 := by
    refine ((Filter.eventually_all.2 fun g : Fin r → Φ => w803168 (Fin r) (Matrix.of fun b a => y (g b) a)).and
      (w972854 0)).mono ?_
    rintro i ⟨hd, hz⟩ g hg hj
    apply hg
    have e1 : (Matrix.of fun b a => y (g b) a).det = X.ι (w693344 v fun k => (g k : X.K)) := by
      rw [w693344, RingHom.map_det, ← Matrix.det_transpose (X.ι.mapMatrix _)]
      rfl
    rw [hj, map_zero] at e1
    have e2 := hd g
    rw [e1] at e2
    have w694113 : (Matrix.of fun b a => xs i (g b) a) = (Matrix.of fun b a => y (g b) a).map (𝒮.𝔸.val i) := by
      ext b a
      rfl
    rw [w694113, ← e2]
    simpa using hz
  by_cases hA : ∀ᶠ i in 𝒮.U, ∃ θ, w724940 (w608293 i) (ρ i) (w962158 i) (w892880 i) θ
  · left
    set θs : ℕ → Fin r → ℚ := fun i =>
      if h : ∃ θ, w724940 (w608293 i) (ρ i) (w962158 i) (w892880 i) θ then h.choose else 0 with hθs
    have hspec : ∀ᶠ i in 𝒮.U, w724940 (w608293 i) (ρ i) (w962158 i) (w892880 i) (θs i) :=
      hA.mono fun i hi => by simp only [hθs, hi, ↓reduceDIte]; exact hi.choose_spec
    have hC : ∀ a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (θs i a) ≤ C * 𝒮.J i := fun a =>
      w555991 (P := w962158) (B := fun i => r * ρ i * w892880 i)
        (w757562.mul ((w012299 1).add (((w012299 r).mul w166630).mul w412504)))
        (hspec.mono fun i hi => ⟨hD0 i, (hi.2.2 a).1, (hi.2.2 a).2⟩)
    choose C hC using hC
    choose Θ hΘ using fun a => 𝒮.𝔸.complete (fun i => θs i a) (C a) (hC a)
    refine ⟨Θ, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi, w485079, hzi⟩ := (hspec.and ((Filter.eventually_all.2 hΘ).and (w972854 0))).exists
      apply hi.1
      funext a
      rw [← w485079 a, h0]
      simpa using hzi
    · filter_upwards [hspec, w083319, Filter.eventually_all.2 hΘ] with i hi hj w485079
      intro w
      obtain ⟨g, c, w557112, hcb, hsum⟩ := hi.2.1 w
      have w264725 : ∀ k, X.w806907 i w (g k) := fun k => by
        by_contra hk
        exact w557112 (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [w599816, w581994, hk])
      have w908846 : ∀ k a, w608293 i w (g k) a = xs i (g k) a := fun k a => by simp [w599816, w581994, w264725 k, hxs, hy]
      have w841431 : (Matrix.of fun b a => w608293 i w (g b) a) = Matrix.of fun b a => xs i (g b) a := by
        ext b a
        exact w908846 b a
      refine ⟨fun k => g k, c, fun k => ⟨(g k).2, w264725 k, hcb k⟩, hj g (w841431 ▸ w557112), fun a => ?_⟩
      rw [w485079 a, hsum a]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [w908846]
      rfl
  · right
    have hB : ∀ᶠ i in 𝒮.U, ∃ e P, w990351 (w608293 i) (ρ i) (w962158 i) (w892880 i) e P :=
      (hloc.and (Ultrafilter.eventually_not.2 hA)).mono fun i hi => hi.1.resolve_left hi.2
    set w410163 : ℕ → Matrix (Fin r) (Fin r) ℚ := fun i =>
      if h : ∃ e P, w990351 (w608293 i) (ρ i) (w962158 i) (w892880 i) e P then h.choose else 0 with w162504
    set Ps : ℕ → ℕ := fun i =>
      if h : ∃ e P, w990351 (w608293 i) (ρ i) (w962158 i) (w892880 i) e P then h.choose_spec.choose else 0 with hPs
    have hspec : ∀ᶠ i in 𝒮.U, w990351 (w608293 i) (ρ i) (w962158 i) (w892880 i) (w410163 i) (Ps i) :=
      hB.mono fun i hi => by simp only [w162504, hPs, hi, ↓reduceDIte]; exact hi.choose_spec.choose_spec
    have w001921 : w733139 𝒮 fun i => (r.factorial : ℝ) * (w962158 i * w892880 i) ^ r := (w012299 _).mul ((w757562.mul w412504).pow r)
    have w831159 : w733139 𝒮 fun i => ((r.factorial : ℝ) * (w962158 i * w892880 i) ^ r) ^ Fintype.card (Fin r → Φ) := w001921.pow _
    have w695359 : w733139 𝒮 fun i => (r : ℝ) * ((r.factorial : ℝ) * (w962158 i * w892880 i) ^ r) * (w962158 i * (3 ^ r / ρ i)) :=
      ((w012299 _).mul w001921).mul (w757562.mul w398205)
    have hC : ∀ b a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (w410163 i b a) ≤ C * 𝒮.J i := fun b a =>
      w555991 (P := Ps)
        (B := fun i => (r : ℝ) * ((r.factorial : ℝ) * (w962158 i * w892880 i) ^ r) * (w962158 i * (3 ^ r / ρ i)))
        ((w831159.mul ((w012299 1).add w695359)).mono (hspec.mono fun i hi => by
          have h0 := w646646 i
          have h1 := w401770 i
          have h2 : 0 ≤ (r : ℝ) * ((r.factorial : ℝ) * (w962158 i * w892880 i) ^ r) * (w962158 i * (3 ^ r / ρ i)) := by
            positivity
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right hi.2.2.2.1 (by linarith)))
        (hspec.mono fun i hi => ⟨hi.2.2.1, (hi.2.2.2.2 b a).1, (hi.2.2.2.2 b a).2⟩)
    choose C hC using hC
    choose E hE using fun b a => 𝒮.𝔸.complete (fun i => w410163 i b a) (C b a) (hC b a)
    set eL : Matrix (Fin r) (Fin r) 𝒮.𝔸.L := Matrix.of fun a b => E b a with w842380
    have w952469 : ∀ᶠ i in 𝒮.U, ∀ b a, 𝒮.𝔸.val i (E b a) = w410163 i b a :=
      Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun a => hE b a
    refine ⟨eL, fun h0 => ?_, fun a => ?_⟩
    · obtain ⟨i, hi, w432704, hd, hz⟩ := (hspec.and (w952469.and ((w803168 (Fin r) eL).and (w972854 0)))).exists
      apply hi.1
      have e1 : eL.map (𝒮.𝔸.val i) = (w410163 i)ᵀ := by
        ext a b
        simp [w842380, w432704]
      rw [h0, e1, Matrix.det_transpose] at hd
      rw [← hd]
      simpa using hz
    · have w619423 : ∀ᶠ i in 𝒮.U, (r : ℝ) * 3 ^ r ≤ Real.exp (ε * 𝒮.J i) :=
        (Real.tendsto_exp_atTop.comp (𝒮.tendsto.const_mul_atTop hε)).eventually (eventually_ge_atTop _)
      have w745081 : ∀ᶠ i in 𝒮.U, ∀ f : Φ,
          𝒮.𝔸.val i ((eL *ᵥ X.w628129 v f) a) = ∑ b, 𝒮.𝔸.val i (E b a) * xs i f b := by
        refine (Filter.eventually_all.2 fun f : Φ => (w387907 (Fin r) Finset.univ fun b => eL a b * X.w628129 v f b).and
          (Filter.eventually_all.2 fun b => 𝒮.𝔸.val_mul (eL a b) (X.w628129 v f b))).mono fun i hi f => ?_
        simp only [Matrix.mulVec, dotProduct]
        rw [(hi f).1.1]
        exact Finset.sum_congr rfl fun b _ => (hi f).2 b
      filter_upwards [hspec, w952469, w619423, w745081] with i hi w432704 w529567 w008876
      intro w f hf w789970
      rw [w008876 ⟨f, hf⟩]
      have e1 : ∑ b, 𝒮.𝔸.val i (E b a) * xs i ⟨f, hf⟩ b = ∑ b, w608293 i w ⟨f, hf⟩ b * w410163 i b a := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [w432704, mul_comm]
        congr 1
        simp [w599816, w581994, w789970, hxs, hy]
      rw [e1]
      refine (hi.2.1 w ⟨f, hf⟩ a).trans ?_
      rcases w with _ | q
      · have e2 : (r : ℝ) * 3 ^ r / ρ i = r * 3 ^ r * Real.exp (μ * 𝒮.J i) := by
          simp only [hρ]
          rw [div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
        simp only [Option.elim]
        rw [e2, add_mul, Real.exp_add, mul_comm (Real.exp (μ * 𝒮.J i))]
        exact mul_le_mul_of_nonneg_right w529567 (Real.exp_pos _).le
      · exact le_rfl

end w439130.V.w564828.v131027
