import P.M41859

section

noncomputable section
namespace w403962.w290609.v555161.w021733
open w702762 NumberField Module IntermediateField Polynomial

variable {K : Type} [Field K] [Algebra K (AlgebraicClosure ℚ)] {l : ℕ} {z : K}
  {θ : AlgebraicClosure ℚ}

theorem w790178 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : IsIntegral K θ :=
  IsIntegral.of_pow hl (h ▸ isIntegral_algebraMap)

theorem w478772 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : finrank K K⟮θ⟯ ≤ l := by
  rw [adjoin.finrank (w790178 hl h)]
  have hd := minpoly.degree_le_of_ne_zero (A := K) θ (X_pow_sub_C_ne_zero hl z)
    (by simp [h])
  have := Polynomial.natDegree_le_natDegree hd
  rwa [natDegree_X_pow_sub_C] at this

theorem v805912 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional K K⟮θ⟯ :=
  adjoin.finiteDimensional (w790178 hl h)

theorem v060362 (θ : AlgebraicClosure ℚ) : K⟮AdjoinSimple.gen K θ⟯ = ⊤ := by
  have w428092 : (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val = K⟮θ⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : AlgebraicClosure ℚ) ∈ (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val := by
    rw [w428092]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [show y = x from Subtype.ext hyx] at hy

variable [NumberField K]

theorem w157698 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : NumberField K⟮θ⟯ :=
  have := v805912 hl h
  NumberField.of_module_finite K _

variable [IsScalarTower ℚ K (AlgebraicClosure ℚ)]

def v702457 (E : IntermediateField K (AlgebraicClosure ℚ)) :
    E ≃+* E.restrictScalars ℚ where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem w892484 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional ℚ ((K⟮θ⟯).restrictScalars ℚ) :=
  have := w157698 hl h
  (NumberField.of_ringEquiv _ _ (v702457 K⟮θ⟯)).to_finiteDimensional

def w979788 (hl : 0 < l) (z : K) (h : θ ^ l = algebraMap K _ z) : w061165 :=
  ⟨(K⟮θ⟯).restrictScalars ℚ, w892484 hl h⟩

def w241002 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : K⟮θ⟯ ≃ₐ[ℚ] (w979788 hl z h).1 :=
  AlgEquiv.ofRingEquiv (f := v702457 K⟮θ⟯) fun x => by
    rw [eq_ratCast (algebraMap ℚ _), eq_ratCast (algebraMap ℚ _)]
    exact map_ratCast _ x

theorem w538366 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) [NumberField K⟮θ⟯] :
    discr (w979788 hl z h).1 = discr K⟮θ⟯ :=
  (discr_eq_discr_of_algEquiv _ (w241002 hl h)).symm

theorem w669150 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank ℚ (w979788 hl z h).1 ≤ finrank ℚ K * l := by
  have := v805912 hl h
  rw [← (w241002 hl h).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ K K⟮θ⟯]
  exact Nat.mul_le_mul_left _ (w478772 hl h)

theorem w935824 (root : w449737) (hl : 0 < l) {m : ℕ} (hz : z ≠ 0)
    (hout : w803152 m l z)
    (hD : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) (h : θ ^ l = algebraMap K _ z) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr (w979788 hl z h).1 → p ∣ l * m := by
  intro p hp hpd
  have := w157698 hl h
  rw [w538366 hl h] at hpd
  rcases root K K⟮θ⟯ m l p z (AdjoinSimple.gen K θ) hz (Subtype.ext h)
      (v060362 θ) hout hp hpd
    with h1 | h1
  · exact h1
  · exact Dvd.dvd.mul_left (hD p hp h1) l

open Classical in
theorem w933537 (roots : w202686) {ι : Type} [Fintype ι] (hl : 0 < l) {z : ι → K}
    (hz : ∀ i, z i ≠ 0) (hdist : ∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j)
    {θ : ι → AlgebraicClosure ℚ}
    (hθ : ∀ i, θ i ^ l = algebraMap K _ (z i)) (i₀ : ι) :
    (Finset.univ.filter fun i => w979788 hl (z i) (hθ i) = w979788 hl (z i₀) (hθ i₀)).card ≤
        l ^ l := by
  set s := Finset.univ.filter fun i => w979788 hl (z i) (hθ i) = w979788 hl (z i₀) (hθ i₀)
  have := v805912 hl (hθ i₀)
  have hmem : ∀ i ∈ s, θ i ∈ K⟮θ i₀⟯ := fun i hi => by
    have h1 : K⟮θ i⟯ = K⟮θ i₀⟯ :=
      restrictScalars_injective ℚ (congrArg Subtype.val (Finset.mem_filter.1 hi).2)
    exact h1 ▸ mem_adjoin_simple_self K (θ i)
  have w713276 : ∀ i, θ i ≠ 0 := fun i h0 => hz i ((algebraMap K (AlgebraicClosure ℚ)).injective
    (by rw [← hθ i, h0, zero_pow hl.ne', map_zero]))
  let θ' : s → K⟮θ i₀⟯ := fun i => ⟨θ i, hmem i i.2⟩
  have hcard := roots K K⟮θ i₀⟯ s l θ' hl
    (fun i => ⟨fun h0 => w713276 i (congrArg Subtype.val h0), z i, Subtype.ext (hθ i).symm⟩)
    (fun i j ⟨y, hy⟩ => Subtype.ext (hdist i j ⟨y, (algebraMap K (AlgebraicClosure ℚ)).injective (by
      have h2 : algebraMap K (AlgebraicClosure ℚ) y = θ i / θ j := congrArg Subtype.val hy
      rw [map_mul, map_pow, h2, ← hθ i, ← hθ j, div_pow]
      field_simp [pow_ne_zero l (w713276 j)])⟩))
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ l ^ finrank K K⟮θ i₀⟯ := hcard
    _ ≤ l ^ l := Nat.pow_le_pow_right hl (w478772 hl (hθ i₀))

end w403962.w290609.v555161.w021733
