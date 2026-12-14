module
public import P.M11551
public import P.M70346
public import P.M42305
public import P.M23466
public import P.M87506
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial
open scoped TensorProduct Pointwise

variable {g M : ℕ}

namespace w466598

variable (P : w466598 g M)

private theorem w759066 : P.v714870.IsPrime := RingHom.ker_isPrime _

attribute [local instance] w759066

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

private theorem w281614 (hM : M ≠ 0) {f : P.w496609} (hf : f ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ f ∣ (n : P.w496609) := by
  have := (P.v024928 hM).finite
  have hI : IsIntegral ℤ f := Algebra.IsIntegral.isIntegral f
  obtain ⟨n, hn, w143865⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hf (Ideal.mem_span_singleton_self f) hI)
  exact ⟨n, w143865, by simpa using Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hn)⟩

private theorem w829185 {k : Type} [Field k] {p : ℕ} [CharP k p] {n : ℤ} (h : ¬p ∣ n.natAbs) :
    (n : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p, Int.natCast_dvd]
  exact h

private theorem w427029 {k : Type} [Field k] [Algebra P.w496609 k] {f : P.w496609} {n : ℤ}
    (w044520 : f ∣ (n : P.w496609)) (hn : (n : k) ≠ 0) : IsUnit (algebraMap P.w496609 k f) := by
  have h := map_dvd (algebraMap P.w496609 k) w044520
  rw [map_intCast] at h
  exact isUnit_of_dvd_unit h (Ne.isUnit hn)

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

private def w542244 (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.v185394 k) :=
  P.v714870.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

section w233111

variable {k : Type} [Field k] [Algebra P.w496609 k]

private def w383343 (ω : k) : P.v687809 →+* MvPolynomial P.v185394 k ⧸ P.w542244 k ω :=
  Ideal.Quotient.lift P.v714870 ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem w160511 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) (d : P.w496609) :
    P.w383343 ω (algebraMap P.w496609 P.v687809 d) = algebraMap P.w496609 _ d := by
  have h := P.w392577 (f₁ := (P.w383343 ω).comp (algebraMap P.w496609 P.v687809))
    (f₂ := algebraMap P.w496609 (MvPolynomial P.v185394 k ⧸ P.w542244 k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.w496609 k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def w044164 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) :
    k ⊗[P.w496609] P.v687809 →ₐ[k] MvPolynomial P.v185394 k ⧸ P.w542244 k ω :=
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

private theorem w593873 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) :
    P.w542244 k ω ≤ RingHom.ker (aeval (P.w595842 (k := k))) := by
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
    MvPolynomial P.v185394 k ⧸ P.w542244 k ω →ₐ[k] k ⊗[P.w496609] P.v687809 :=
  Ideal.Quotient.liftₐ _ (aeval (P.w595842 (k := k))) fun _ hG => P.w593873 ω hω hG

private theorem w226633 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) (F : MvPolynomial P.v185394 k) :
    P.w497471 ω hω (Ideal.Quotient.mk _ F) = aeval (P.w595842 (k := k)) F := rfl

private theorem w264386 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) (a : k)
    (G : MvPolynomial P.v185394 ℤ) : P.w044164 ω hω (a ⊗ₜ Ideal.Quotient.mk P.v714870 G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def w567004 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) :
    k ⊗[P.w496609] P.v687809 ≃ₐ[k] MvPolynomial P.v185394 k ⧸ P.w542244 k ω :=
  AlgEquiv.ofAlgHom (P.w044164 ω hω) (P.w497471 ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.w264386 ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [w226633, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [w264386, w226633, P.w912529, Algebra.TensorProduct.tmul_mul_tmul])

private theorem w317138 (ω : k) (hω : algebraMap P.w496609 k P.w457006 = ω) (G : MvPolynomial P.v185394 ℤ) :
    P.w567004 ω hω ((1 : k) ⊗ₜ Ideal.Quotient.mk P.v714870 G) =
      Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  simp [w567004, w264386]

end w233111

private theorem w641999 {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have w802658 : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 w802658).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem w637039 (s : P.v185394) : w677134 (P.v668546 s) (P.w763552 s) := by
  cases s with
  | inl a => exact w016911 (w246717 M a)
  | inr y => exact P.w857739 y

private def w385722 (R : Type) [CommRing R] : MvPolynomial P.v185394 R →ₐ[R] MvPolynomial P.v185394 R :=
  aeval fun i => if P.v668546 i = 0 then X i else 0

private theorem w923229 {G : MvPolynomial P.v185394 ℤ} (hG : G ∈ P.v714870) : P.w385722 ℤ G ∈ P.v714870 := by
  rw [w385722, w641999, P.v583550]
  exact w327363 P.w637039 ((P.v583550 G).1 hG) 0

private theorem w755014 {G : MvPolynomial P.v185394 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.v668546 d) : P.w385722 ℤ G = 0 := by
  classical
  rw [w385722, w641999, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem w542587 (k : Type) [CommRing k] (G : MvPolynomial P.v185394 ℤ) :
    P.w385722 k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (P.w385722 ℤ G) := by
  set f := (P.w385722 k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (P.w385722 ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', w385722, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem w306867 {G : MvPolynomial P.v185394 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.v668546 d) {n : ℤ} (hn : n ≠ 0) :
    ¬Ideal.Quotient.mk P.v714870 G ∣ (n : P.v687809) := by
  rintro ⟨c, hc⟩
  let π := Ideal.quotientMap P.v714870 (P.w385722 ℤ).toRingHom fun _ h => P.w923229 h
  have h := congrArg π hc
  simp only [π, map_intCast, map_mul, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    P.w755014 hd hG, map_zero, zero_mul] at h
  exact hn (Int.cast_eq_zero.1 h)

private theorem w504336 {k : Type} [Field k] (ω : k) :
    P.w542244 k ω ≤ (P.w542244 k ω).comap (P.w385722 k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, P.w542587]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (P.w923229 hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : P.w385722 k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [w385722, v668546, P.w847378]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem w184961 {k : Type} [Field k] (ω : k) [Nontrivial (MvPolynomial P.v185394 k ⧸ P.w542244 k ω)]
    {G₁ G₂ : MvPolynomial P.v185394 ℤ} (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.v668546 d₁ ∧
      G₂.IsWeightedHomogeneous P.v668546 d₂) :
    Ideal.span {Ideal.Quotient.mk (P.w542244 k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.w542244 k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  obtain ⟨d₁, d₂, h₁, h₂, hG₁, hG₂⟩ := hpos
  let π := Ideal.quotientMap (P.w542244 k ω) (P.w385722 k).toRingHom (P.w504336 ω)
  have w441061 : ∀ (G : MvPolynomial P.v185394 ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.v668546 d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P.w542587,
      P.w755014 hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (P.w542244 k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.w542244 k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact w441061 G₁ d₁ h₁ hG₁; exact w441061 G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.v185394 k ⧸ P.w542244 k ω) ∈ RingHom.ker π := hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private def v133039 : P.v687809 →+* P.ring :=
  (P.v341367 : P.v687809 →+* w951984 g).codRestrict P.ring fun x => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact P.w007966 G

private theorem v322584 : Function.Injective P.v133039 := fun _ _ h =>
  P.w188425 (congrArg Subtype.val h)

theorem w010766 {z : w951984 g} (hz : z ∈ P.ring) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ G : MvPolynomial P.v185394 ℤ, (n : w951984 g) * z = aeval P.w763552 G := by
  rw [ring] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_ne_zero, X i, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, by exact_mod_cast q.den_nz, C q.num, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast
    field_simp
  | add x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, C n₂ * G₁ + C n₁ * G₂, ?_⟩
    simp only [map_add, map_mul, map_intCast, eq_intCast]
    rw [← h₁, ← h₂]
    push_cast
    ring
  | mul x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, G₁ * G₂, ?_⟩
    rw [map_mul, ← h₁, ← h₂]
    push_cast
    ring

private theorem w385099 (hM : M ≠ 0) (K : Type) [Field K] [Algebra P.w496609 K]
    [IsFractionRing P.w496609 K] :
    ∃ e : K ⊗[P.w496609] P.v687809 ≃+* P.ring, ∀ a : P.v687809, e ((1 : K) ⊗ₜ a) = P.v133039 a := by
  let : Algebra P.v687809 P.ring := P.v133039.toAlgebra
  let S := Algebra.algebraMapSubmonoid P.v687809 (nonZeroDivisors P.w496609)
  have hloc : IsLocalization S P.ring := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, d, hd, rfl⟩
      obtain ⟨n, hn, c, hc⟩ := P.w281614 hM (nonZeroDivisors.ne_zero hd)
      have hmul : algebraMap P.v687809 P.ring (algebraMap P.w496609 P.v687809 d) *
          algebraMap P.v687809 P.ring (algebraMap P.w496609 P.v687809 c) = (n : P.ring) := by
        rw [← map_mul, ← map_mul, ← hc, map_intCast, map_intCast]
      have hu : IsUnit (n : P.ring) := by
        rw [← map_intCast (algebraMap ℚ P.ring)]
        exact (Ne.isUnit (Int.cast_ne_zero.2 hn)).map _
      exact isUnit_of_mul_isUnit_left (hmul ▸ hu)
    · intro z
      obtain ⟨n, hn, G, hG⟩ := P.w010766 z.2
      have w446003 : (n : P.w496609) ≠ 0 := fun h => hn (by
        have h' := congrArg (algebraMap P.w496609 P.v687809) h
        rw [map_intCast, map_zero] at h'
        exact_mod_cast h')
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, (n : P.w496609), mem_nonZeroDivisors_of_ne_zero w446003, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (z : w951984 g) * P.v341367 (algebraMap P.w496609 P.v687809 (n : P.w496609)) =
        P.v341367 (Ideal.Quotient.mk _ G)
      rw [map_intCast, map_intCast, mul_comm, hG]
      rfl
    · intro x y h
      exact ⟨1, by rw [P.v322584 h]⟩
  let : Algebra P.v687809 (K ⊗[P.w496609] P.v687809) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization S (K ⊗[P.w496609] P.v687809) := IsLocalization.tensorRight K (nonZeroDivisors P.w496609)
  let e := IsLocalization.algEquiv S (K ⊗[P.w496609] P.v687809) P.ring
  refine ⟨e.toRingEquiv, fun a => ?_⟩
  have h := e.commutes a
  rw [Algebra.TensorProduct.right_algebraMap_apply] at h
  exact h

private theorem w095443 {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have w477261 : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ w477261).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem v924066 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {r : R}
    (h : IsSMulRegular R r) : IsSMulRegular S (e r) := fun x y hxy => by
  have h' : r • e.symm x = r • e.symm y := by
    simp only [smul_eq_mul] at hxy ⊢
    rw [← e.symm_apply_apply r, ← map_mul, ← map_mul, hxy]
  exact e.symm.injective (h h')

private theorem w666379 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R)
    {r : R} (h : IsSMulRegular (R ⧸ I) r) : IsSMulRegular (S ⧸ I.map e) (e r) := by
  let q := Ideal.quotientEquiv I (I.map e) e rfl
  have key : ∀ z, e r • q z = q (r • z) := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [q, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
    rfl
  intro x y hxy
  obtain ⟨x, rfl⟩ := q.surjective x
  obtain ⟨y, rfl⟩ := q.surjective y
  change e r • q x = e r • q y at hxy
  rw [key, key] at hxy
  rw [h (q.injective hxy)]

private theorem w806751 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (r : R) :
    (Ideal.span {r}).map e = Ideal.span {e r} := by
  rw [Ideal.map_span, Set.image_singleton]

private theorem w393229 {R : Type*} [CommRing R] [IsDomain R] {x : R} (hx : x ≠ 0) :
    IsSMulRegular R x := fun _ _ h => mul_left_cancel₀ hx h

private theorem w665833 (w775088 : w703035 g M) [inst : Algebra P.w496609 ℂ] :
    IsDomain (ℂ ⊗[P.w496609] P.v687809) := by
  have h := P.w824319 w775088 (algebraMap P.w496609 ℂ)
  rwa [show (algebraMap P.w496609 ℂ).toAlgebra = inst from Algebra.algebra_ext _ _ fun _ => rfl] at h

private theorem w160280 (hM : M ≠ 0) (w586463 : v276569.w441213) (K : Type) [Field K]
    [Algebra P.w496609 K] [IsFractionRing P.w496609 K] {G₁ G₂ : MvPolynomial P.v185394 ℤ}
    (hG₁ : G₁ ∉ P.v714870)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : w951984 g) = aeval P.w763552 G₁ → (x₂ : w951984 g) = aeval P.w763552 G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    {d₁ : ℕ} (hd₁ : 0 < d₁) (w847192 : G₁.IsWeightedHomogeneous P.v668546 d₁) :
    ∃ f : P.w496609, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra P.w496609 F],
      IsUnit (algebraMap P.w496609 F f) →
        IsSMulRegular (F ⊗[P.w496609] P.v687809) ((1 : F) ⊗ₜ[P.w496609] Ideal.Quotient.mk P.v714870 G₁) ∧
        IsSMulRegular (F ⊗[P.w496609] P.v687809) ((1 : F) ⊗ₜ[P.w496609] Ideal.Quotient.mk P.v714870 G₂) ∧
        IsSMulRegular ((F ⊗[P.w496609] P.v687809) ⧸
            Ideal.span {(1 : F) ⊗ₜ[P.w496609] Ideal.Quotient.mk P.v714870 G₁})
          ((1 : F) ⊗ₜ[P.w496609] Ideal.Quotient.mk P.v714870 G₂) := by
  have := (P.v024928 hM).finite
  have : Algebra.FiniteType P.w496609 P.v687809 := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : IsNoetherianRing P.w496609 := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨E, hE⟩ := P.w385099 hM K
  have w745764 : ∀ a, E.symm (P.v133039 a) = (1 : K) ⊗ₜ a := fun a =>
    E.symm_apply_eq.2 (hE a).symm
  have w537471 := hreg (P.v133039 (Ideal.Quotient.mk _ G₁)) (P.v133039 (Ideal.Quotient.mk _ G₂)) rfl rfl
  have hx₁ : P.v133039 (Ideal.Quotient.mk _ G₁) ≠ 0 := fun h =>
    hG₁ (Ideal.Quotient.eq_zero_iff_mem.1 (P.v322584 (h.trans (map_zero _).symm)))
  have hx₂ : P.v133039 (Ideal.Quotient.mk _ G₂) ≠ 0 := by
    intro h
    rw [h] at w537471
    have w754179 : (1 : P.ring ⧸ Ideal.span {P.v133039 (Ideal.Quotient.mk _ G₁)}) = 0 :=
      w537471 (a₁ := 1) (a₂ := 0) (by simp)
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at w754179
    obtain ⟨v, w573381⟩ := w754179
    obtain ⟨n, hn, H, hH⟩ := P.w010766 v.2
    refine P.w306867 hd₁ w847192 hn ⟨Ideal.Quotient.mk _ H, P.w188425 ?_⟩
    have hv' := congrArg (fun w : P.ring => (n : w951984 g) * (w : w951984 g)) w573381
    simp only [Subalgebra.coe_one, mul_one, Subalgebra.coe_mul] at hv'
    rw [map_intCast, map_mul, hv', P.w159061 H, ← hH]
    change (n : w951984 g) * (P.v341367 (Ideal.Quotient.mk _ G₁) * v) =
      P.v341367 (Ideal.Quotient.mk _ G₁) * ((n : w951984 g) * v)
    ring
  have r₁ := v924066 E.symm (w393229 hx₁)
  have r₂ := v924066 E.symm (w393229 hx₂)
  have r₃ := w666379 E.symm _ w537471
  rw [w806751, w745764] at r₃
  rw [w745764] at r₁ r₂ r₃
  exact w586463 P.w496609 K P.v687809 _ _ r₁ r₂ r₃

end w466598

theorem w466598.w841226 (w586463 : v276569.w441213) (w775088 : w703035 g M)
    (P : w466598 g M) (s : Finset (MvPolynomial P.v185394 ℤ)) (hs : ∀ G ∈ s, G ∉ P.v714870)
    (G₁ G₂ : MvPolynomial P.v185394 ℤ) (hG₁ : G₁ ∉ P.v714870)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : w951984 g) = aeval P.w763552 G₁ → (x₂ : w951984 g) = aeval P.w763552 G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.v668546 d₁ ∧
      G₂.IsWeightedHomogeneous P.v668546 d₂) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        let J : Ideal (MvPolynomial P.v185394 k) := P.v714870.map (MvPolynomial.map (Int.castRingHom k)) ⊔
          Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}
        J.IsPrime ∧ (∀ G ∈ s, MvPolynomial.map (Int.castRingHom k) G ∉ J) ∧
          RingTheory.Sequence.IsRegular (MvPolynomial P.v185394 k ⧸ J)
            [Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₁),
              Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₂)] := by
  classical
  rcases eq_or_ne M 0 with rfl | hM
  · refine ⟨1, one_pos, fun p _ _ => ⟨?_, fun k _ _ ω hω => ?_⟩⟩
    · simp
    · simp at hω
  have := P.w759066
  have := (P.v024928 hM).finite
  have : Algebra.FiniteType P.w496609 P.v687809 := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨a₀, ha₀, hdom⟩ := w729997.w934605.{0, 0, 0, 0, 0} ℤ P.w496609 P.v687809 ℂ
    fun {_} _ => P.w665833 w775088
  have hs' : ∀ G ∈ s, ∃ n : ℤ, n ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra P.w496609 k], (n : k) ≠ 0 →
      (1 : k) ⊗ₜ[P.w496609] Ideal.Quotient.mk P.v714870 G ∈ nonZeroDivisors (k ⊗[P.w496609] P.v687809) := by
    intro G hG
    have hnz : Ideal.Quotient.mk P.v714870 G ∈ nonZeroDivisors P.v687809 :=
      mem_nonZeroDivisors_of_ne_zero fun h => hs G hG (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨f, hf, H⟩ := w729997.w481076 (A := P.w496609) hnz
    obtain ⟨n, hn, w044520⟩ := P.w281614 hM hf
    exact ⟨n, hn, fun k _ _ hk => H k (P.w427029 w044520 hk)⟩
  choose! w043592 w396298 w399875 using hs'
  obtain ⟨d₁, d₂, hd₁, hd₂, w847192, w449153⟩ := hpos
  obtain ⟨f, hf, w619460⟩ := P.w160280 hM w586463 (FractionRing P.w496609) hG₁ hreg hd₁ w847192
  obtain ⟨w086941, w581550, w221386⟩ := P.w281614 hM hf
  refine ⟨8 * M ^ 2 * a₀.natAbs * (∏ G ∈ s, (w043592 G).natAbs) * w086941.natAbs, ?_, fun p hp w237598 => ?_⟩
  · refine Nat.pos_of_ne_zero ?_
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, pow_eq_zero_iff', hM, false_and, Int.natAbs_eq_zero,
      ha₀, w581550, Finset.prod_eq_zero_iff, false_or, or_false, not_exists, not_and]
    exact fun G hG => w396298 G hG
  have hp0 : ¬p ∣ 8 * M ^ 2 := fun h => w237598 (((h.mul_right _).mul_right _).mul_right _)
  have hpa : ¬p ∣ a₀.natAbs := fun h => w237598 (((h.mul_left _).mul_right _).mul_right _)
  have w139292 : ∀ G ∈ s, ¬p ∣ (w043592 G).natAbs := fun G hG h =>
    w237598 (((h.trans (Finset.dvd_prod_of_mem (fun G => (w043592 G).natAbs) hG)).mul_left _).mul_right _)
  have hpf : ¬p ∣ w086941.natAbs := fun h => w237598 (h.mul_left _)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  intro J
  let : Algebra P.w496609 k := (P.w395565 hM ω hω).toRingHom.toAlgebra
  have w250329 : algebraMap P.w496609 k P.w457006 = ω := P.w263830 hM ω hω
  let e := (P.w567004 ω w250329).toRingEquiv
  have he : ∀ G, e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.v714870 G) =
      Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G) := P.w317138 ω w250329
  have hT : IsDomain (k ⊗[P.w496609] P.v687809) := hdom k (by
    rw [eq_intCast, map_intCast]
    exact w466598.w829185 hpa)
  have : Nontrivial (k ⊗[P.w496609] P.v687809) := hT.toNontrivial
  have : IsDomain (MvPolynomial P.v185394 k ⧸ P.w542244 k ω) := MulEquiv.isDomain _ e.symm.toMulEquiv
  refine ⟨(Ideal.Quotient.isDomain_iff_prime (P.w542244 k ω)).1 this, fun G hG hmem => ?_, ?_⟩
  · have h0 : e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.v714870 G) = 0 := by
      rw [he]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    exact nonZeroDivisors.ne_zero (w399875 G hG k (w466598.w829185 (w139292 G hG)))
      (e.injective (h0.trans (map_zero e).symm))
  · obtain ⟨s₁, -, s₃⟩ := w619460 k (P.w427029 w221386 (w466598.w829185 hpf))
    refine w095443 ?_ ?_ (P.w184961 ω ⟨d₁, d₂, hd₁, hd₂, w847192, w449153⟩)
    · rw [← he]
      exact v924066 e s₁
    · have h := w666379 e _ s₃
      rwa [w806751, he, he] at h

end w439130.w611278
