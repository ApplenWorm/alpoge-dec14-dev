import P.M28426

noncomputable section
namespace w439130.D
open Polynomial

section Charpoly
variable {K : Type*} [Field K]

lemma w861415 {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : V →ₗ[K] V} {g : W →ₗ[K] W} {π : V →ₗ[K] W} (h : π ∘ₗ f = g ∘ₗ π) (k : ℕ) :
    π ∘ₗ (f ^ k) = (g ^ k) ∘ₗ π := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext v
    have e1 := LinearMap.congr_fun ih (f v)
    have e2 := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply] at e1 e2 ⊢
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, e1, e2]

lemma w235325 {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (μ : K) (k : ℕ) (hk : f.maxGenEigenspaceIndex μ ≤ k) :
    f.maxGenEigenspace μ = LinearMap.ker ((f - μ • 1) ^ k) := by
  apply le_antisymm
  · rw [Module.End.maxGenEigenspace_eq, Module.End.genEigenspace_nat]
    intro v w573381
    rw [LinearMap.mem_ker] at w573381 ⊢
    rw [← Nat.sub_add_cancel hk, pow_add, Module.End.mul_apply, w573381, map_zero]
  · intro v w573381
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨k, w573381⟩

lemma w868200 {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ : Module.End K V) :
    Module.finrank K (LinearMap.ker φ) = Module.finrank K (V ⧸ LinearMap.range φ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  omega

theorem w812076 [IsAlgClosed K] {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : Module.End K V) (g : Module.End K W) (π : V →ₗ[K] W) (hπ : Function.Surjective π)
    (h : π ∘ₗ f = g ∘ₗ π) : g.charpoly ∣ f.charpoly := by
  classical
  refine Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) (LinearMap.charpoly_monic g).ne_zero ?_
  rw [Multiset.le_iff_count]
  intro μ
  rw [count_roots, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq,
    ← LinearMap.finrank_maxGenEigenspace_eq]
  set k := f.maxGenEigenspaceIndex μ + g.maxGenEigenspaceIndex μ
  rw [w235325 f μ k (Nat.le_add_right _ _),
    w235325 g μ k (Nat.le_add_left _ _),
    w868200, w868200]
  have h1 : π ∘ₗ (f - μ • 1) = (g - μ • 1) ∘ₗ π := by
    ext v
    have e := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply] at e
    simp [e]
  have hc := w861415 h1 k
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := (LinearMap.range ((f - μ • 1) ^ k)).mapQ (LinearMap.range ((g - μ • 1) ^ k)) π ?_) ?_
  · rintro _ ⟨v, rfl⟩
    refine ⟨π v, ?_⟩
    have e := LinearMap.congr_fun hc v
    simp only [LinearMap.comp_apply] at e
    exact e.symm
  · intro w
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨v, rfl⟩ := hπ w
    exact ⟨Submodule.Quotient.mk v, rfl⟩

def w663527 (K V : Type*) [Field K] [AddCommGroup V] [Module K[X] V] [Module K V] [IsScalarTower K K[X] V] :
    Module.End K V :=
  (LinearMap.lsmul K[X] V X).restrictScalars K

lemma w740508 {V : Type*} [AddCommGroup V] [Module K[X] V] [Module K V] [IsScalarTower K K[X] V] (v : V) :
    w663527 K V v = (X : K[X]) • v := rfl

lemma w095214 {V W : Type*} [AddCommGroup V] [Module K[X] V] [Module K V] [IsScalarTower K K[X] V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K[X] W] [Module K W] [IsScalarTower K K[X] W]
    [FiniteDimensional K W] (e : V ≃ₗ[K[X]] W) : (w663527 K W).charpoly = (w663527 K V).charpoly := by
  rw [← LinearEquiv.charpoly_conj (e.restrictScalars K) (w663527 K V)]
  congr 1
  ext w
  simp [LinearEquiv.conj_apply, w740508]

lemma w437065 (d : K[X]) (hd : d ≠ 0) [Module.Finite K (K[X] ⧸ Ideal.span {d})] :
    (w663527 K (K[X] ⧸ Ideal.span {d})).charpoly = d * C d.leadingCoeff⁻¹ := by
  let pb := AdjoinRoot.powerBasis hd
  have : Module.Finite K (AdjoinRoot d) := pb.finite
  have hT : w663527 K (K[X] ⧸ Ideal.span {d}) = Algebra.lmul K (AdjoinRoot d) (AdjoinRoot.root d) := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
    show (X : K[X]) • Ideal.Quotient.mk (Ideal.span {d}) q =
      Ideal.Quotient.mk (Ideal.span {d}) X * Ideal.Quotient.mk (Ideal.span {d}) q
    rw [← map_mul]
    rfl
  have hc := charpoly_leftMulMatrix pb
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hd, Algebra.leftMulMatrix_apply,
    LinearMap.charpoly_toMatrix] at hc
  rw [hT]
  exact hc

lemma w437333 (n : ℕ) (d : Fin n → K[X]) (hd : ∀ i, d i ≠ 0)
    [∀ i, Module.Finite K (K[X] ⧸ Ideal.span {d i})] :
    (w663527 K ((i : Fin n) → K[X] ⧸ Ideal.span {d i})).charpoly = ∏ i, d i * C (d i).leadingCoeff⁻¹ := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    apply Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    rw [w095214 (Fin.consLinearEquiv K[X] (fun i => K[X] ⧸ Ideal.span {d i}))]
    have w728137 : w663527 K ((K[X] ⧸ Ideal.span {d 0}) × ((i : Fin n) → K[X] ⧸ Ideal.span {d i.succ})) =
        (w663527 K _).prodMap (w663527 K _) := LinearMap.ext fun _ => rfl
    rw [w728137, LinearMap.charpoly_prodMap, w437065 _ (hd 0),
      ih (fun i => d i.succ) (fun i => hd i.succ), Fin.prod_univ_succ]

lemma w888117 {R S : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [Algebra R S] {n : ℕ} (b : Module.Basis (Fin n) R S) {x : S} (hx : x ≠ 0)
    (hI : Ideal.span {x} ≠ ⊥) :
    Associated (∏ i, Ideal.smithCoeffs b (Ideal.span {x}) hI i) (Algebra.norm R x) := by
  classical
  set I := Ideal.span {x}
  let w744003 := I.ringBasis b hI
  let w582664 := I.selfBasis b hI
  let φ : S →ₗ[R] I :=
    { toFun := fun s => ⟨x * s, I.mul_mem_right s (Ideal.mem_span_singleton_self x)⟩
      map_add' := fun s t => Subtype.ext (mul_add x s t)
      map_smul' := fun r s => Subtype.ext (mul_smul_comm r x s) }
  let ι : I →ₗ[R] S :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Bijective φ := by
    refine ⟨fun s t hst => mul_left_cancel₀ hx (congrArg Subtype.val hst), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨a, Subtype.ext (mul_comm x a)⟩
  let ψ := LinearEquiv.ofBijective φ hφ
  have w758091 : Algebra.lmul R S x = ι ∘ₗ φ := LinearMap.ext fun _ => rfl
  have hdiag : LinearMap.toMatrix w582664 w744003 ι = Matrix.diagonal fun i => Ideal.smithCoeffs b I hI i := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change w744003.repr (w582664 j : S) i = _
    rw [Ideal.selfBasis_def, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm]
  have hunit := LinearEquiv.isUnit_det ψ w744003 w582664
  refine ⟨hunit.unit, ?_⟩
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix w744003, w758091, LinearMap.toMatrix_comp w744003 w582664 w744003, Matrix.det_mul,
    hdiag, Matrix.det_diagonal, IsUnit.unit_spec]
  rfl

lemma w835927 {S : Type*} [CommRing S] [IsDomain S] [Algebra K[X] S]
    [Algebra K S] [IsScalarTower K K[X] S] {n : ℕ} (b : Module.Basis (Fin n) K[X] S) {x : S} (hx : x ≠ 0) :
    ∃ _ : Module.Finite K (S ⧸ Ideal.span {x}),
      Associated (w663527 K (S ⧸ Ideal.span {x})).charpoly (Algebra.norm K[X] x) := by
  have hI : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  set d := Ideal.smithCoeffs b (Ideal.span {x}) hI
  have hd : ∀ i, d i ≠ 0 := Ideal.smithCoeffs_ne_zero b _ hI
  have : ∀ i, Module.Finite K (K[X] ⧸ Ideal.span {d i}) := fun i => (AdjoinRoot.powerBasis (hd i)).finite
  let e := Ideal.quotientEquivPiSpan (Ideal.span {x}) b hI
  have hfin : Module.Finite K (S ⧸ Ideal.span {x}) := Module.Finite.equiv (e.symm.restrictScalars K)
  refine ⟨hfin, ?_⟩
  rw [← w095214 e, w437333 n d hd]
  refine Associated.trans ?_ (w888117 b hx hI)
  refine Associated.prod _ _ _ fun i _ => associated_mul_unit_left (d i) _ ?_
  exact isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hd i))).isUnit

lemma w177083 [IsAlgClosed K] {S : Type*} [CommRing S] [Algebra K[X] S] [Algebra K S]
    [IsScalarTower K K[X] S] {I J : Ideal S} (hIJ : I ≤ J) [Module.Finite K (S ⧸ I)]
    [Module.Finite K (S ⧸ J)] : (w663527 K (S ⧸ J)).charpoly ∣ (w663527 K (S ⧸ I)).charpoly := by
  refine w812076 _ _ ((Ideal.Quotient.factorₐ K[X] hIJ).toLinearMap.restrictScalars K) ?_ ?_
  · intro z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk I s, rfl⟩
  · exact LinearMap.ext fun v => map_smul (Ideal.Quotient.factorₐ K[X] hIJ) (X : K[X]) v

lemma w511261 {S : Type*} [CommRing S] [Algebra K S] {I J : Ideal S} (hIJ : I ≤ J)
    [Module.Finite K (S ⧸ I)] : Module.Finite K (S ⧸ J) := by
  refine Module.Finite.of_surjective (Ideal.Quotient.factorₐ K hIJ).toLinearMap fun z => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk I s, rfl⟩

end Charpoly

theorem w940527 : w003172 := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, hR⟩ := hA.R
  have hprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.w403806
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hprime
  let w427540 := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis w427540
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis w427540
  set x : AdjoinRoot G := AdjoinRoot.mk G (derivative G ^ p) with w099048
  set y : AdjoinRoot G := AdjoinRoot.mk G (v409239 G ^ p) with w198322
  set w : AdjoinRoot G := AdjoinRoot.mk G ((u * derivative G + v * v409239 G) ^ p) with w381514
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * v409239 G)) with w149044
  have hw : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [w381514, w099048, w198322, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have hδ : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos hA.a1 (by have := hA.N2; omega)) (by have := hA.N2; omega)
  have w647932 : Δ ≠ 0 := by
    intro h
    have := hA.w305798
    rw [h, natDegree_zero] at this
    omega
  have w120671 : Φ ≠ 0 := by
    intro h
    have := hR Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    rw [hA.w305798] at this
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [w099048, map_pow, map_pow, ← hA.norm]
  have w653346 : Algebra.norm K[X] w = Φ ^ p := by rw [w381514, map_pow, map_pow]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hnx
    exact pow_ne_zero _ w647932 hnx.symm
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at w653346
    exact pow_ne_zero _ w120671 w653346.symm
  obtain ⟨hfx, w969964⟩ := w835927 (K := K) w427540 hx0
  obtain ⟨hfw, w794466⟩ := w835927 (K := K) w427540 hw0
  set J := Ideal.span {x, w} with w094489
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have w976717 : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) := w511261 hxJ
  have w078771 : (w663527 K (AdjoinRoot G ⧸ J)).charpoly ∣ Δ ^ p :=
    (w177083 hxJ).trans (hnx ▸ w969964.dvd)
  have w736803 : (w663527 K (AdjoinRoot G ⧸ J)).charpoly ∣ Φ ^ p :=
    (w177083 w976717).trans (w653346 ▸ w794466.dvd)
  set γ := gcd Δ Φ with w228540
  have w528902 : γ ≠ 0 := fun h => w647932 ((gcd_eq_zero_iff Δ Φ).mp h).1
  have hcop : IsCoprime (Δ / γ) (Φ / γ) := isCoprime_div_gcd_div_gcd w120671
  obtain ⟨α, β, hαβ⟩ := hcop.pow (m := p) (n := p)
  have w086869 : Δ = γ * (Δ / γ) := (EuclideanDomain.mul_div_cancel' w528902 (gcd_dvd_left Δ Φ)).symm
  have w282888 : Φ = γ * (Φ / γ) := (EuclideanDomain.mul_div_cancel' w528902 (gcd_dvd_right Δ Φ)).symm
  have w036682 : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    set D := Δ / γ
    set F := Φ / γ
    rw [w086869, w282888]
    linear_combination (-(γ ^ p)) * hαβ
  have w227506 : (w663527 K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    w036682 ▸ dvd_add (dvd_mul_of_dvd_right w078771 α) (dvd_mul_of_dvd_right w736803 β)
  have hM : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (w663527 K _), ← natDegree_pow]
    exact natDegree_le_of_dvd w227506 (pow_ne_zero _ w528902)
  have w435839 : γ.natDegree + 2 * N < Δ.natDegree := by
    rw [hA.w305798]
    exact hR γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (w663527 K _), ← natDegree_pow, ← hnx]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated w969964)
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y) with w842274
  let w425015 : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have w441061 : J.restrictScalars K ≤ LinearMap.ker w425015 := by
    intro z hz
    obtain ⟨α', β', rfl⟩ := Ideal.mem_span_pair.mp hz
    rw [LinearMap.mem_ker]
    have hx : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    show Submodule.mkQ _ (Ideal.Quotient.mk (Ideal.span {x}) (α' * x + β' * w)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Ideal.Quotient.mk _ (β' * AdjoinRoot.mk G (v ^ p)), ?_⟩
    rw [LinearMap.mulLeft_apply, hw]
    simp only [map_add, map_mul, hx]
    ring
  let φ : (AdjoinRoot G ⧸ J) →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (J.restrictScalars K).liftQ w425015 w441061 ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have w331115 := LinearMap.finrank_le_finrank_of_surjective hφ
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  rw [hQ] at hsum
  have h1 : p * (γ.natDegree + (2 * N + 1)) ≤ p * Δ.natDegree := Nat.mul_le_mul_left p (by omega)
  rw [mul_add] at h1
  show p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end w439130.D
