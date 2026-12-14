module
public import P.M60333
public import P.M29416
public import P.M99100

@[expose] public section

noncomputable section

namespace w439130.V.w874488.v382894
open w351061 NumberField Height IsDedekindDomain Module
open scoped Polynomial

theorem w234975 {L : Type} [CommRing L] (y : Fin 2 → L) :
    MvPolynomial.aeval y (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
      MvPolynomial (Fin 2) ℤ) = y 0 * y 1 * (y 1 - y 0) := by
  simp

theorem w067298 :
    IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) = ⊤ := by
  have hX : RatFunc.X ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) :=
    IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hp : ∀ p : ℚ[X],
      algebraMap ℚ[X] (RatFunc ℚ) p ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, w089661]
      exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hX n)
  rw [eq_top_iff]
  intro f _
  rw [← RatFunc.num_div_denom f]
  exact div_mem (hp _) (hp _)

def w050146 : Pair where
  K := RatFunc ℚ
  charZero := charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  w501751 := w067298
  n := 1
  w107538 := w052344
  r := 1
  g _ := MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)
  deg _ := 3
  homogeneous _ := ((MvPolynomial.isHomogeneous_X ℤ 0).mul (MvPolynomial.isHomogeneous_X ℤ 1)).mul
    ((MvPolynomial.isHomogeneous_X ℤ 1).sub (MvPolynomial.isHomogeneous_X ℤ 0))
  proper := ⟨0, by
    rw [w234975]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact mul_ne_zero RatFunc.X_ne_zero w461450⟩

def w919275 : w050146.K := RatFunc.X

theorem w611492 : w919275 ≠ 0 := RatFunc.X_ne_zero

theorem w449000 : w919275 - 1 ≠ 0 := w461450

theorem w678131 : w050146.w107538 ⟨0, Nat.one_pos⟩ = w093574 := w133206 _

theorem w118602 : w050146.w107538 ⟨0, Nat.one_pos⟩ w919275 = (1 : w050146.K) := by
  rw [w678131]
  exact w781990

theorem w793863 :
    w050146.w107538 ⟨0, Nat.one_pos⟩ (w919275 - 1) = (1 : w050146.K) := by
  rw [map_sub, w118602, Derivation.map_one_eq_zero, sub_zero]

def w352313 : Fin 2 → w050146.K := ![(w919275 - 1)⁻¹, (w919275 * (w919275 - 1))⁻¹]

theorem w400658 (P : Pair) {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.w667821 b)} {y : P.K}
    (hy : y ∈ P.w667821 b) : P.w317210 b q y :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hy⟩

theorem w111417 (b : Fin (w050146.M + 1)) (j : Fin w050146.r) :
    MvPolynomial.aeval (fun i => w050146.x i / w050146.x b) (w050146.g j) =
      1 / w050146.x b * (w919275 / w050146.x b) *
        (w919275 / w050146.x b - 1 / w050146.x b) :=
  w234975 _

theorem w210159 (b : Fin (w050146.M + 1)) :
    1 / w050146.x b ∈ w050146.w667821 b :=
  Algebra.subset_adjoin ⟨0, rfl⟩

theorem w906031 (b : Fin (w050146.M + 1)) :
    w919275 / w050146.x b ∈ w050146.w667821 b :=
  Algebra.subset_adjoin ⟨1, rfl⟩

theorem w676100 (b : Fin (w050146.M + 1)) (q : PrimeSpectrum (w050146.w667821 b)) :
    w050146.w000290 b q w919275 := by
  have hb : w050146.x b ≠ 0 := w050146.x_ne b
  have hX : w919275 ≠ 0 := w611492
  have h0 := w210159 b
  have h1 := w906031 b
  refine ⟨hX, fun j => ⟨1, w400658 _ ?_, w400658 _ ?_⟩⟩ <;> rw [pow_one, w111417]
  · convert mul_mem (mul_mem h1 h1) (sub_mem h1 h0) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) (sub_mem h1 h0) using 1
    field_simp

theorem w503880 (b : Fin (w050146.M + 1)) (q : PrimeSpectrum (w050146.w667821 b)) :
    w050146.w000290 b q (w919275 - 1) := by
  have hb : w050146.x b ≠ 0 := w050146.x_ne b
  have hX : w919275 ≠ 0 := w611492
  have hX1 : w919275 - 1 ≠ 0 := w449000
  have h0 := w210159 b
  have h1 := w906031 b
  refine ⟨hX1, fun j => ⟨1, w400658 _ ?_, w400658 _ ?_⟩⟩ <;> rw [pow_one, w111417]
  · convert mul_mem h1 (mul_mem (sub_mem h1 h0) (sub_mem h1 h0)) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) h1 using 1
    field_simp

theorem w561755 (v : Fin w050146.n → w050146.K) :
    w050146.w965591 v =
      w050146.w107538 ⟨0, Nat.one_pos⟩ (v ⟨0, Nat.one_pos⟩) / v ⟨0, Nat.one_pos⟩ :=
  Matrix.det_fin_one _

theorem w063949 (i : Fin 2) : w050146.w248041 1 0 (w352313 i) := by
  intro b q
  refine ⟨2, ![1, if i = 0 then 0 else -1], fun a _ _ => ![w919275 - 1, w919275] a, ?_, ?_, ?_⟩
  · intro a
    apply w400658
    fin_cases a <;> fin_cases i <;> simp
  · intro a e k
    fin_cases a
    exacts [w503880 b q, w676100 b q]
  · have hX : w919275 ≠ 0 := w611492
    have hX1 : w919275 - 1 ≠ 0 := w449000
    rw [pow_zero, div_one, Fin.sum_univ_two, Fin.prod_univ_one, Fin.prod_univ_one, w561755,
      w561755]
    fin_cases i <;> simp [w352313, w118602, w793863]
    field_simp
    ring

def w082333 {F : Type} [Field F] [Algebra ℚ F] (x : F) : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {f | Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0}
  mul_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a * b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_mul_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  add_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a + b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_add_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  algebraMap_mem' r := by
    show Polynomial.eval₂ (algebraMap ℚ F) x (RatFunc.denom _) ≠ 0
    rw [← w089661, RatFunc.denom_algebraMap, Polynomial.eval₂_one]
    exact one_ne_zero

def w021680 {F : Type} [Field F] [Algebra ℚ F] (x : F) : w082333 x →ₐ[ℚ] F where
  toFun f := RatFunc.eval (algebraMap ℚ F) x f
  map_one' := by
    show RatFunc.eval (algebraMap ℚ F) x 1 = 1
    simp
  map_mul' f g := RatFunc.eval_mul _ _ f.2 g.2
  map_zero' := by
    show RatFunc.eval (algebraMap ℚ F) x 0 = 0
    simp
  map_add' f g := RatFunc.eval_add _ _ f.2 g.2
  commutes' r := by
    show RatFunc.eval (algebraMap ℚ F) x (algebraMap ℚ (RatFunc ℚ) r) = algebraMap ℚ F r
    rw [← w089661, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.eval₂_C]

theorem w634784 (U : w050146.w743066 w352313) :
    ∃ h : ℚ[X], h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F), Polynomial.aeval x h ≠ 0 →
      ∃ φ : U.A →ₐ[ℚ] F, φ ⟨RatFunc.X, U.w548865 1⟩ = x := by
  classical
  obtain ⟨s, hs⟩ := U.fg
  change Finset (RatFunc ℚ) at s
  refine ⟨∏ f ∈ s, f.denom, Finset.prod_ne_zero_iff.mpr fun f _ => RatFunc.denom_ne_zero f, ?_⟩
  intro F _ _ x hx
  have hle : U.A ≤ w082333 x := by
    rw [← hs]
    refine Algebra.adjoin_le fun f hf => ?_
    show Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_finsetProd] at hx
    exact Finset.prod_ne_zero_iff.mp hx f hf
  refine ⟨(w021680 x).comp (Subalgebra.inclusion hle), ?_⟩
  show RatFunc.eval (algebraMap ℚ F) x RatFunc.X = x
  exact RatFunc.eval_X _ _

variable {F : Type} [Field F] [NumberField F]

theorem w203040 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (h : v.valuation F x < 1) : 1 < v.valuation F x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation F x * (v.valuation F x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation F x * (v.valuation F x)⁻¹ ≤ v.valuation F x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

theorem w696710 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v w573381
  simp only [Set.mem_ofPred_eq] at w573381
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne w573381 with h | h
  · exact Or.inr (w203040 hx h)
  · exact Or.inl h

theorem w695143 {α : Type} {p q : α → Prop} {g : α → ℝ} (hq : {a | q a}.Finite)
    (hpq : ∀ a, p a → q a) (hg : ∀ a, 0 ≤ g a) : (∑ᶠ (a) (_ : p a), g a) ≤ ∑ᶠ (a) (_ : q a), g a := by
  have hp : {a | p a}.Finite := hq.subset hpq
  change (∑ᶠ a ∈ {a | p a}, g a) ≤ ∑ᶠ a ∈ {a | q a}, g a
  rw [finsum_mem_eq_finite_toFinset_sum _ hp, finsum_mem_eq_finite_toFinset_sum _ hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => by simpa using hpq a (by simpa using ha)) (fun a _ _ => hg a)

theorem w767056 {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (y : Fin (w050146.M + 1) → F)
    (hy0 : y 0 = 1) (hy1 : y 1 = x) : w050146.w372658 y ≤ w647290 x := by
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    ((w696710 hx0).union (w696710 (sub_ne_zero.mpr hx1))).subset
      (fun v w573381 => w573381)
  have hg : MvPolynomial.aeval y (w050146.g ⟨0, Nat.one_pos⟩) = y 0 * y 1 * (y 1 - y 0) :=
    w234975 _
  unfold Pair.w372658 w647290
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast Module.finrank_pos)]
  refine w695143 hS ?_ (fun v => Real.log_natCast_nonneg _)
  intro v w573381
  by_contra w713276
  simp only [ne_eq, not_or, not_not] at w713276
  have hyb : ∀ b : Fin (w050146.M + 1), v.valuation F (y b) = 1 := by
    intro b
    have hM : w050146.M = 1 := rfl
    rcases b with ⟨_ | _ | k, hk⟩
    · have e : y ⟨0, hk⟩ = 1 := hy0
      rw [e, map_one]
    · have e : y ⟨1, hk⟩ = x := hy1
      rw [e, w713276.1]
    · omega
  obtain ⟨b, hb⟩ := w573381 ⟨0, Nat.one_pos⟩
  rw [hg, hy0, hy1, hyb b] at hb
  simp [w713276.1, w713276.2] at hb

end w439130.V.w874488.v382894

namespace w439130.V.w874488
open w351061 NumberField Height Module v382894

theorem w196326 : w684872 := by
  refine ⟨w050146, w352313, w063949, fun U => ?_⟩
  obtain ⟨h, hh, hφ⟩ := w634784 U
  obtain ⟨B, hB⟩ := w680288 hh
  refine ⟨B, ?_⟩
  intro d ε err hU F _ _ hd x hx0 hx1
  by_cases hxh : Polynomial.aeval x h = 0
  · exact Or.inl (hB F x hxh)
  right
  obtain ⟨φ, w827762⟩ := hφ F x hxh
  have w132172 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hX : w919275 ≠ 0 := w611492
  have hX1 : w919275 - 1 ≠ 0 := w449000
  have w018247 : φ ⟨w050146.x 0, U.w548865 0⟩ = 1 := by
    have e : (⟨w050146.x 0, U.w548865 0⟩ : U.A) = 1 := Subtype.ext rfl
    rw [e, map_one]
  have hφ1 : φ ⟨w050146.x 1, U.w548865 1⟩ = x := w827762
  have w029106 : φ ⟨w352313 0, U.w339672 0⟩ = (x - 1)⁻¹ := by
    have e : (⟨w352313 0, U.w339672 0⟩ : U.A) * (⟨w050146.x 1, U.w548865 1⟩ - 1) = 1 :=
      Subtype.ext (show (w919275 - 1)⁻¹ * (w919275 - 1) = (1 : w050146.K) from inv_mul_cancel₀ hX1)
    have e' := congrArg φ e
    rw [map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have hf1 : φ ⟨w352313 1, U.w339672 1⟩ = (x * (x - 1))⁻¹ := by
    have e : (⟨w352313 1, U.w339672 1⟩ : U.A) *
        (⟨w050146.x 1, U.w548865 1⟩ * (⟨w050146.x 1, U.w548865 1⟩ - 1)) = 1 :=
      Subtype.ext (show (w919275 * (w919275 - 1))⁻¹ * (w919275 * (w919275 - 1)) = (1 : w050146.K) from
        inv_mul_cancel₀ (mul_ne_zero hX hX1))
    have e' := congrArg φ e
    rw [map_mul, map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have w167635 : (fun i => φ ⟨w050146.x i, U.w548865 i⟩) = (![1, x] : Fin 2 → F) := by
    funext i
    change Fin 2 at i
    fin_cases i
    exacts [w018247, hφ1]
  have w107972 : (fun i => φ ⟨w352313 i, U.w339672 i⟩) = (x * (x - 1))⁻¹ • ![x, 1] := by
    funext i
    fin_cases i
    · show φ ⟨w352313 0, U.w339672 0⟩ = (x * (x - 1))⁻¹ * x
      rw [w029106]
      field_simp
    · show φ ⟨w352313 1, U.w339672 1⟩ = (x * (x - 1))⁻¹ * 1
      rw [hf1, mul_one]
  have w575759 : ![1, x] = x • ![x⁻¹, 1] := by
    funext i
    fin_cases i
    · show (1 : F) = x * x⁻¹
      rw [mul_inv_cancel₀ hx0]
    · show x = x * 1
      rw [mul_one]
  have w831488 : logHeight ((x * (x - 1))⁻¹ • ![x, 1]) = logHeight₁ x := by
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (mul_ne_zero hx0 w132172)), logHeight₁_eq_logHeight]
  have hL2 : logHeight ![1, x] = logHeight₁ x := by
    rw [w575759, logHeight_smul_eq_logHeight _ hx0, ← logHeight₁_eq_logHeight, logHeight₁_inv]
  have w482157 : logHeight (fun i => φ ⟨w050146.x i, U.w548865 i⟩) = logHeight₁ x := by
    rw [w167635]
    exact hL2
  have key := hU F hd φ
  rw [w107972, w831488, w482157] at key
  have hT := w767056 hx0 hx1 (fun i => φ ⟨w050146.x i, U.w548865 i⟩) w018247 hφ1
  have w774704 : ht x = logHeight₁ x / d := by rw [ht, hd]
  rw [w774704]
  push_cast at key
  have e : (1 - ε) * (logHeight₁ x / d) = logHeight₁ x / d - ε * (logHeight₁ x / d) := by ring
  rw [e]
  linarith

end w439130.V.w874488
