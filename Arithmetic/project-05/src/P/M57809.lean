module

public import P.M89084

@[expose] public section

noncomputable section

namespace w439130.v648205.w308999

open Polynomial
open scoped Differential

namespace w495065

abbrev w407171 : Type := FractionRing ℚ[X]

def v966233 : ℚ[X] →+* TrivSqZeroExt w407171 w407171 where
  toFun p := TrivSqZeroExt.inl (algebraMap ℚ[X] w407171 p) +
    TrivSqZeroExt.inr (algebraMap ℚ[X] w407171 (derivative p))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, map_mul])
    (by simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, derivative_mul, map_add, map_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_add,
      add_zero])
    (by simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      map_add, zero_add])

theorem w336389 (p : ℚ[X]) : (v966233 p).fst = algebraMap ℚ[X] w407171 p := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt w407171 w407171).fst = _
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

theorem w764480 (p : ℚ[X]) : (v966233 p).snd = algebraMap ℚ[X] w407171 (derivative p) := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt w407171 w407171).snd = _
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem w938260 (y : nonZeroDivisors ℚ[X]) : IsUnit (v966233 y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, w336389]
  exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2).isUnit

def w046598 : w407171 →+* TrivSqZeroExt w407171 w407171 := IsLocalization.lift w938260

theorem w196680 (p : ℚ[X]) : w046598 (algebraMap ℚ[X] w407171 p) = v966233 p :=
  IsLocalization.lift_eq _ p

theorem w316695 (z : w407171) : (w046598 z).fst = z := by
  let fst : TrivSqZeroExt w407171 w407171 →+* w407171 :=
    { toFun := fun w => w.fst
      map_one' := rfl
      map_mul' := fun v w => TrivSqZeroExt.fst_mul v w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h : fst.comp w046598 = RingHom.id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (RingHom.ext fun p => by
      change (w046598 (algebraMap ℚ[X] w407171 p)).fst = algebraMap ℚ[X] w407171 p
      rw [w196680, w336389])
  exact RingHom.congr_fun h z

@[instance_reducible]
def w350051 : Differential w407171 :=
  letI : Algebra ℤ w407171 := Ring.toIntAlgebra w407171
  { deriv :=
    { toFun := fun z => (w046598 z).snd
      map_add' := fun a b => by simp
      map_smul' := fun n z => by
        simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, w316695]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change (w046598 (a * b)).snd = a * (w046598 b).snd + b * (w046598 a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, w316695, w316695, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring } }

theorem v695327 (p : ℚ[X]) :
    w350051.deriv (algebraMap ℚ[X] w407171 p) = algebraMap ℚ[X] w407171 (derivative p) := by
  change (w046598 (algebraMap ℚ[X] w407171 p)).snd = _
  rw [w196680, w764480]

def w748661 : w407171 := algebraMap ℚ[X] w407171 X

theorem w889170 : w350051.deriv w748661 = 1 := by
  rw [w748661, v695327, derivative_X, map_one]

theorem w481687 (q : ℚ) : w350051.deriv (algebraMap ℚ w407171 q) = 0 := by
  rw [RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ w407171) ((algebraMap ℚ[X] w407171).comp C)) q,
    RingHom.comp_apply, v695327, derivative_C, map_zero]

def w697367 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q z => by simp [Algebra.smul_def, D.leibniz, hD] }
    fun a b => D.leibniz a b

theorem w209676 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) (z : K) : w697367 D hD z = D z := rfl

theorem w991419 (g : w260135) (n : ℕ) : (v608009 g).coeff n = derivative (g.coeff n) := by
  classical
  simp only [v608009, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem w554586 (g h : w260135) : v608009 (g + h) = v608009 g + v608009 h := by
  ext1 n; simp [w991419]

theorem w240119 (g h : w260135) : v608009 (g - h) = v608009 g - v608009 h := by
  ext1 n; simp [w991419]

theorem w208710 (n : ℕ) (p : ℚ[X]) : v608009 (monomial n p) = monomial n (derivative p) := by
  ext1 m; simp only [w991419, coeff_monomial]; split_ifs <;> simp

theorem w366907 (a : ℚ) : v608009 (C (C a)) = 0 := by
  ext1 n; simp only [w991419, coeff_C]; split_ifs <;> simp

theorem w643611 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℚ K K)
    (x y : K) (g : w260135) :
    D (aevalAeval x y g) = aevalAeval x y (v608009 g) * D x + aevalAeval x y (derivative g) * D y := by
  have mono : ∀ (m : ℕ) (q : ℚ[X]), aevalAeval x y (monomial m q) = aeval x q * y ^ m := by
    intro m q; simp
  induction g using Polynomial.induction_on' with
  | add g h hg hh => simp only [map_add, w554586, hg, hh]; ring
  | monomial n p =>
    rw [w208710, derivative_monomial, mono, mono, mono, D.leibniz, D.leibniz_pow, D.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def w862837 (g : w260135) : w407171[X][X] := g.map (mapRingHom (algebraMap ℚ w407171))

theorem w882520 {K : Type*} [CommRing K] [Algebra ℚ K] (φ : w407171[X][X] →+* K) (g : w260135) :
    φ (w862837 g) = aevalAeval (φ (C X)) (φ X) g := by
  set F := φ.comp (mapRingHom (mapRingHom (algebraMap ℚ w407171)))
  set G := (aevalAeval (R := ℚ) (φ (C X)) (φ X)).toRingHom
  have h₀ : (F.comp C).comp C = (G.comp C).comp C := RingHom.ext_rat _ _
  have h₁ : F.comp C = G.comp C :=
    Polynomial.ringHom_ext (fun c => RingHom.congr_fun h₀ c) (by simp [F, G])
  have h₂ : F = G := Polynomial.ringHom_ext (fun p => RingHom.congr_fun h₁ p) (by simp [F, G])
  exact RingHom.congr_fun h₂ g

theorem v317138 (f : w260135) :
    Ideal.span {w862837 (v608009 f), w862837 (derivative f), w862837 f - C (C w748661)} = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let : Field (w407171[X][X] ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType w407171 (w407171[X][X] ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ w407171 m)
      (Ideal.Quotient.mkₐ_surjective w407171 m)
  have : FiniteDimensional w407171 (w407171[X][X] ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing w407171 _
  let : Differential w407171 := w350051
  let := Differential.differentialFiniteDimensional w407171 (w407171[X][X] ⧸ m)
  have := Differential.differentialAlgebraFiniteDimensional (F := w407171) (K := w407171[X][X] ⧸ m)
  have hL : ∀ l : w407171, (algebraMap w407171 (w407171[X][X] ⧸ m) l)′ = algebraMap w407171 _ l′ :=
    fun l => DifferentialAlgebra.deriv_algebraMap l
  have hQ : ∀ q : ℚ, (algebraMap ℚ (w407171[X][X] ⧸ m) q)′ = 0 := by
    intro q
    rw [show algebraMap ℚ (w407171[X][X] ⧸ m) q = algebraMap w407171 _ (algebraMap ℚ w407171 q) from
      RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap w407171 _).comp (algebraMap ℚ w407171))) q,
      hL, w481687, map_zero]
  have mem : ∀ g ∈ ({w862837 (v608009 f), w862837 (derivative f), w862837 f - C (C w748661)} : Set _),
      Ideal.Quotient.mk m g = 0 :=
    fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.subset_span hg))
  have h1 := mem _ (Set.mem_insert _ _)
  have h2 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h3 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rw [map_sub, sub_eq_zero] at h3
  have key := w643611 (w697367 _ hQ) (Ideal.Quotient.mk m (C X))
    (Ideal.Quotient.mk m X) f
  rw [← w882520, ← w882520, ← w882520, h1, h2, h3] at key
  have ht : Ideal.Quotient.mk m (C (C w748661)) = algebraMap w407171 _ w748661 := rfl
  rw [ht, w209676] at key
  rw [hL, w889170, map_one] at key
  simp at key

def w282623 (g : w260135) : ℚ[X][X][X] := g.map (mapRingHom C)

section
attribute [local instance] Polynomial.algebra

theorem w166421 (f : w260135) : ∃ w : ℚ[X], w ≠ 0 ∧
    C (C w) ∈ Ideal.span {w282623 (v608009 f), w282623 (derivative f), w282623 f - C (C X)} := by
  have : IsLocalization ((nonZeroDivisors ℚ[X]).map C) w407171[X] := Polynomial.isLocalization _ _
  have : IsLocalization (((nonZeroDivisors ℚ[X]).map C).map C) w407171[X][X] :=
    Polynomial.isLocalization _ _
  have w428092 : ∀ g, algebraMap ℚ[X][X][X] w407171[X][X] (w282623 g) = w862837 g := by
    intro g
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom, w282623, w862837,
      Polynomial.map_map, mapRingHom_comp, RingHom.ext_rat ((algebraMap ℚ[X] w407171).comp C)]
  have hX : algebraMap ℚ[X][X][X] w407171[X][X] (C (C X)) = C (C w748661) := by
    simp [Polynomial.algebraMap_def, w748661]
  have htop : Ideal.map (algebraMap ℚ[X][X][X] w407171[X][X])
      (Ideal.span {w282623 (v608009 f), w282623 (derivative f), w282623 f - C (C X)}) = ⊤ := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, w428092, w428092,
      map_sub, w428092, hX]
    exact v317138 f
  have h1 : (1 : w407171[X][X]) ∈ Ideal.map (algebraMap ℚ[X][X][X] w407171[X][X])
      (Ideal.span {w282623 (v608009 f), w282623 (derivative f), w282623 f - C (C X)}) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨⟨⟨j, hj⟩, ⟨s, hs⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff
    (((nonZeroDivisors ℚ[X]).map C).map C) w407171[X][X]).mp h1
  have inj : Function.Injective (algebraMap ℚ[X][X][X] w407171[X][X]) := by
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom]
    exact map_injective _ (by
      rw [coe_mapRingHom]; exact map_injective _ (IsFractionRing.injective ℚ[X] w407171))
  rw [one_mul] at h
  obtain ⟨s', hs', rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨w, hw, rfl⟩ := Submonoid.mem_map.mp hs'
  refine ⟨w, nonZeroDivisors.ne_zero hw, ?_⟩
  have hsj : C (C w) = j := inj h
  rw [hsj]
  exact hj

end

end w495065

open w495065 in
theorem w769626 : w495065 := by
  intro f
  obtain ⟨w, hw, hmem⟩ := w166421 f
  refine (Polynomial.finite_setOfPred_isRoot hw).subset fun a ha => ?_
  by_contra w432456
  apply ha
  obtain ⟨p, z, hz, hsum⟩ := Ideal.mem_span_insert.mp hmem
  obtain ⟨q, z', hz', rfl⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz'
  let σ : ℚ[X][X][X] →+* w260135 := mapRingHom (mapRingHom (evalRingHom a))
  have h0 : (evalRingHom a).comp C = RingHom.id ℚ := RingHom.ext_rat _ _
  have hσ : ∀ g : w260135, σ (w282623 g) = g := by
    intro g
    rw [w282623, RingHom.coe_mk]
    simp [Polynomial.map_map, mapRingHom_comp, h0]
  have w938694 : σ (C (C X)) = C (C a) := by simp [σ]
  have w688636 : σ (C (C w)) = C (C (w.eval a)) := by simp [σ]
  have e := congrArg σ hsum
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, hσ, hσ, hσ, w938694, w688636] at e
  have w713276 : w.eval a ≠ 0 := w432456
  refine ⟨C (C (w.eval a)⁻¹) * σ p, C (C (w.eval a)⁻¹) * σ q, C (C (w.eval a)⁻¹) * σ r, ?_⟩
  rw [w240119, w366907, sub_zero, derivative_sub, derivative_C, sub_zero]
  calc _ = C (C (w.eval a)⁻¹) * (σ p * v608009 f + (σ q * derivative f + σ r * (f - C (C a)))) := by
          ring
    _ = 1 := by rw [← e, ← map_mul, ← map_mul, inv_mul_cancel₀ w713276, map_one, map_one]

end w439130.v648205.w308999
