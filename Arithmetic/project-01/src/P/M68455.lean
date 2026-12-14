module
public import P.M75717
public import P.M11551

@[expose] public section

noncomputable section

namespace w439130.w611278.w466598

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ} (P : w466598 g M)

private def v341367 : P.v687809 →ₐ[ℤ] w951984 g :=
  Ideal.Quotient.liftₐ P.v714870 (aeval P.w763552) fun G hG => (P.v583550 G).1 hG

private theorem w159061 (G : MvPolynomial P.v185394 ℤ) :
    P.v341367 (Ideal.Quotient.mk P.v714870 G) = aeval P.w763552 G := rfl

private theorem w188425 : Function.Injective P.v341367 :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((P.v583550 G).2 hx)

private instance w186604 : CharZero (w951984 g) := algebraRat.charZero _

private instance w959390 : CharZero P.v687809 :=
  charZero_of_injective_algebraMap (R := ℤ) fun a b h => by
    have := congrArg P.v341367 h
    rwa [AlgHom.commutes, AlgHom.commutes, algebraMap_int_eq, eq_intCast, eq_intCast, Int.cast_inj] at this

private abbrev zeta : P.v687809 := Ideal.Quotient.mk P.v714870 (X (Sum.inr P.root))

private theorem w877040 : P.v341367 P.zeta = algebraMap ℂ (w951984 g) (w794249 M) := by
  rw [w159061, aeval_X, w763552, Sum.elim_inr, P.w139191]

private theorem w142694 (hM : M ≠ 0) :
    IsPrimitiveRoot (P.v341367 P.zeta) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  rw [w877040, w794249]
  exact h.map_of_injective (algebraMap ℂ (w951984 g)).injective

private theorem w913012 (hM : M ≠ 0) : IsIntegral ℤ P.zeta :=
  (isIntegral_algHom_iff P.v341367 P.w188425).1
    ((P.w142694 hM).isIntegral (by positivity))

private theorem w935679 (hM : M ≠ 0) : minpoly ℤ P.zeta = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [← minpoly.algHom_eq P.v341367 P.w188425]
  exact (Polynomial.cyclotomic_eq_minpoly (P.w142694 hM) (by positivity)).symm

private abbrev w457006 : P.w496609 := ⟨P.zeta, Algebra.self_mem_adjoin_singleton ℤ _⟩

private def v024928 (hM : M ≠ 0) : PowerBasis ℤ P.w496609 := Algebra.adjoin.powerBasis' (P.w913012 hM)

private theorem w258257 (hM : M ≠ 0) : (P.v024928 hM).gen = P.w457006 := by
  rw [v024928, Algebra.adjoin.powerBasis'_gen]

private theorem w208657 (hM : M ≠ 0) :
    minpoly ℤ (P.v024928 hM).gen = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [v024928, ← Algebra.adjoin.powerBasis'_minpoly_gen, P.w935679 hM]

private def w395565 (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.w496609 →ₐ[ℤ] k :=
  (P.v024928 hM).lift ω (by rw [P.w208657 hM]; exact hω)

private theorem w263830 (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.w395565 hM ω hω P.w457006 = ω := by
  rw [← P.w258257 hM, w395565, PowerBasis.lift_gen]

private theorem w392577 {S : Type*} [Ring S] {f₁ f₂ : P.w496609 →+* S}
    (h : f₁ P.w457006 = f₂ P.w457006) : f₁ = f₂ := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  | algebraMap r =>
    change f₁ (algebraMap ℤ P.w496609 r) = f₂ (algebraMap ℤ P.w496609 r)
    rw [eq_intCast, map_intCast, map_intCast]
  | add x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ + ⟨y, hy⟩) = f₂ (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ * ⟨y, hy⟩) = f₂ (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

section w233111

variable {k : Type} [Field k] [Algebra P.w496609 k]

private def w383343 (ω : k) : P.v687809 →+* MvPolynomial P.v185394 k ⧸ w808686.w970432 P k ω :=
  Ideal.Quotient.lift P.v714870 ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem w160511 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) (d : P.w496609) :
    P.w383343 ω (algebraMap P.w496609 P.v687809 d) = algebraMap P.w496609 _ d := by
  have h := P.w392577 (f₁ := (P.w383343 ω).comp (algebraMap P.w496609 P.v687809))
    (f₂ := algebraMap P.w496609 (MvPolynomial P.v185394 k ⧸ w808686.w970432 P k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.w496609 k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def w044164 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) :
    k ⊗[P.w496609] P.v687809 →ₐ[k] MvPolynomial P.v185394 k ⧸ w808686.w970432 P k ω :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    { P.w383343 ω with commutes' := P.w160511 ω hω } fun _ _ => Commute.all _ _

private abbrev w595842 (i : P.v185394) : k ⊗[P.w496609] P.v687809 := (1 : k) ⊗ₜ Ideal.Quotient.mk P.v714870 (X i)

private theorem w912529 (G : MvPolynomial P.v185394 ℤ) :
    aeval (P.w595842 (k := k)) (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ Ideal.Quotient.mk P.v714870 G := by
  set f := (aeval (P.w595842 (k := k))).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (Algebra.TensorProduct.includeRight (R := P.w496609) (A := k)).toRingHom.comp
    (Ideal.Quotient.mk P.v714870)
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by simp [f, f']
  exact RingHom.congr_fun h G

private theorem w404264 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) :
    w808686.w970432 P k ω ≤ RingHom.ker (aeval (P.w595842 (k := k))) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, P.w912529,
      Ideal.Quotient.eq_zero_iff_mem.2 hG, TensorProduct.tmul_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
      P.w912529, aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero]
    have h1 : Ideal.Quotient.mk P.v714870 (X (Sum.inr P.root)) = algebraMap P.w496609 P.v687809 P.w457006 := rfl
    refine (congrArg (fun x => (1 : k) ⊗ₜ[P.w496609] x) h1).trans ?_
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, hω]

private def w497471 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) :
    MvPolynomial P.v185394 k ⧸ w808686.w970432 P k ω →ₐ[k] k ⊗[P.w496609] P.v687809 :=
  Ideal.Quotient.liftₐ _ (aeval (P.w595842 (k := k))) fun _ hG => P.w404264 ω hω hG

private theorem w226633 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω)
    (F : MvPolynomial P.v185394 k) :
    P.w497471 ω hω (Ideal.Quotient.mk _ F) = aeval (P.w595842 (k := k)) F := rfl

private theorem w264386 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) (a : k)
    (G : MvPolynomial P.v185394 ℤ) : P.w044164 ω hω (a ⊗ₜ Ideal.Quotient.mk P.v714870 G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def w567004 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) :
    k ⊗[P.w496609] P.v687809 ≃ₐ[k] MvPolynomial P.v185394 k ⧸ w808686.w970432 P k ω :=
  AlgEquiv.ofAlgHom (P.w044164 ω hω) (P.w497471 ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.w264386 ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [w226633, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [w264386, w226633, P.w912529, Algebra.TensorProduct.tmul_mul_tmul])

end w233111

end w439130.w611278.w466598

namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped TensorProduct

variable {g M : ℕ}

theorem w799281 (w926297 : w131898 g M) (P : w466598 g M) (ω : ℂ)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : (w970432 P ℂ ω).IsPrime := by
  have hM : M ≠ 0 := w926297.2.1.ne'
  have w775088 : w703035 g M := w926297.2.2.2.2.2.2.1
  let : Algebra P.w496609 ℂ := (P.w395565 hM ω hω).toRingHom.toAlgebra
  have w250329 : algebraMap P.w496609 ℂ P.w457006 = ω := P.w263830 hM ω hω
  have hT : IsDomain (ℂ ⊗[P.w496609] P.v687809) := P.w824319 w775088 (algebraMap P.w496609 ℂ)
  have : IsDomain (MvPolynomial P.v185394 ℂ ⧸ w970432 P ℂ ω) :=
    MulEquiv.isDomain _ (P.w567004 ω w250329).toRingEquiv.symm.toMulEquiv
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

theorem w534947 {P : w466598 g M} {σ₀ : w935068 g 2 → w935068 g M}
    {n₂ : (w935068 g 2 → w935068 g M) → ℤ} (w286148 : w496447 P σ₀ n₂) (G₁ G₂ : MvPolynomial P.v185394 ℤ)
    (h₁ : aeval P.w763552 G₁ = algebraMap (w034115 g) (w951984 g) (w890875 M σ₀).1)
    (h₂ : aeval P.w763552 G₂ = algebraMap (w034115 g) (w951984 g) (w692956 M n₂)) :
    ∀ x ∈ w978860 fun l => w415910 g (P.w763552 l),
      aeval (fun l => w415910 g (P.w763552 l)) G₂ * x / aeval (fun l => w415910 g (P.w763552 l)) G₁ ∈
        w978860 (fun l => w415910 g (P.w763552 l)) →
      x / aeval (fun l => w415910 g (P.w763552 l)) G₁ ∈ w978860 fun l => w415910 g (P.w763552 l) := by
  let φ : w951984 g →+* w660187 g := w415910 g
  let f : w951984 g →ₐ[ℚ] w660187 g := { toRingHom := φ, commutes' := φ.map_rat_algebraMap }
  have hfi : Function.Injective f := φ.injective
  have w107972 : ∀ G : MvPolynomial P.v185394 ℤ,
      aeval (fun l => w415910 g (P.w763552 l)) G = f (aeval P.w763552 G) := fun G => by
    change _ = (f.restrictScalars ℤ) _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have w633072 : w978860 (fun l => w415910 g (P.w763552 l)) = P.ring.map f := by
    rw [w466598.ring, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  obtain ⟨-, -, -, -, hreg⟩ := w286148
  intro x hx w157548
  rw [w107972, w107972] at w157548
  rw [w107972]
  rw [w633072] at hx w157548 ⊢
  by_cases h0 : f (aeval P.w763552 G₁) = 0
  · rw [h0, div_zero]
    exact zero_mem _
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
  obtain ⟨b, hb, hbx⟩ := Subalgebra.mem_map.1 w157548
  have hab : aeval P.w763552 G₂ * a = aeval P.w763552 G₁ * b := by
    apply hfi
    rw [map_mul, map_mul, hbx, mul_div_cancel₀ _ h0]
  let x₁ : P.ring := ⟨_, P.w007966 G₁⟩
  let x₂ : P.ring := ⟨_, P.w007966 G₂⟩
  have hq : Ideal.Quotient.mk (Ideal.span {x₁}) ⟨a, ha⟩ = 0 := by
    refine hreg x₁ x₂ h₁ h₂ ?_
    beta_reduce
    rw [smul_zero, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hq)
  have ha' : a = aeval P.w763552 G₁ * z := congrArg Subtype.val hz
  rw [ha', map_mul, mul_div_cancel_left₀ _ h0]
  exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

end w439130.w611278.w808686
