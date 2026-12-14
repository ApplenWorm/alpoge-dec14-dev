import P.M51297
import P.M78197

noncomputable section
namespace w403962.w897473
open Polynomial

section Charpoly
variable {K : Type*} [Field K]

private lemma w235325 {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (μ : K) {k : ℕ}
    (hk : f.maxGenEigenspaceIndex μ ≤ k) :
    f.maxGenEigenspace μ = LinearMap.ker ((f - μ • 1) ^ k) := by
  refine le_antisymm ?_ fun v w573381 ↦ (f.mem_maxGenEigenspace μ v).2 ⟨k, w573381⟩
  rw [Module.End.maxGenEigenspace_eq, Module.End.genEigenspace_nat]
  exact fun v w573381 ↦ Module.End.pow_map_zero_of_le hk w573381

private lemma w868200 {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : Module.End K V) :
    Module.finrank K (LinearMap.ker φ) = Module.finrank K (V ⧸ LinearMap.range φ) := by
  have := LinearMap.finrank_range_add_finrank_ker φ
  have := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  omega

private lemma w812076 [IsAlgClosed K] {V W : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : Module.End K V) (g : Module.End K W) (π : V →ₗ[K] W) (hπ : Function.Surjective π)
    (h : g ∘ₗ π = π ∘ₗ f) : g.charpoly ∣ f.charpoly := by
  classical
  refine Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) (LinearMap.charpoly_monic g).ne_zero ?_
  rw [Multiset.le_iff_count]
  intro μ
  rw [count_roots, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq,
    ← LinearMap.finrank_maxGenEigenspace_eq]
  set k := f.maxGenEigenspaceIndex μ + g.maxGenEigenspaceIndex μ
  rw [w235325 f μ (k := k) (Nat.le_add_right _ _),
    w235325 g μ (k := k) (Nat.le_add_left _ _),
    w868200, w868200]
  have hc := Module.End.commute_pow_left_of_commute
    (f := π) (g := f - μ • 1) (g₂ := g - μ • 1)
    (by ext v; simpa using LinearMap.congr_fun h v) k
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := Submodule.mapQ _ _ π ?_) fun w ↦ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨π v, LinearMap.congr_fun hc v⟩
  · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨v, rfl⟩ := hπ w
    exact ⟨Submodule.Quotient.mk v, rfl⟩

private def w663527 (K V : Type*) [Field K] [AddCommGroup V] [Module K[X] V] [Module K V]
    [IsScalarTower K K[X] V] : Module.End K V :=
  (LinearMap.lsmul K[X] V X).restrictScalars K

private lemma w095214 {V W : Type*} [AddCommGroup V] [Module K[X] V] [Module K V]
    [IsScalarTower K K[X] V] [FiniteDimensional K V] [AddCommGroup W] [Module K[X] W]
    [Module K W] [IsScalarTower K K[X] W] [FiniteDimensional K W] (e : V ≃ₗ[K[X]] W) :
    (w663527 K W).charpoly = (w663527 K V).charpoly := by
  rw [← LinearEquiv.charpoly_conj (e.restrictScalars K) (w663527 K V)]
  congr 1
  ext w
  simp [LinearEquiv.conj_apply, w663527]

private lemma w437065 {d : K[X]} (hd : d ≠ 0)
    [Module.Finite K (K[X] ⧸ Ideal.span {d})] :
    (w663527 K (K[X] ⧸ Ideal.span {d})).charpoly = d * C d.leadingCoeff⁻¹ := by
  let pb := AdjoinRoot.powerBasis hd
  have : Module.Finite K (AdjoinRoot d) := pb.finite
  have hT : w663527 K (K[X] ⧸ Ideal.span {d}) =
      Algebra.lmul K (AdjoinRoot d) (AdjoinRoot.root d) := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
    change Ideal.Quotient.mk _ (X * q) = Ideal.Quotient.mk _ X * Ideal.Quotient.mk _ q
    rw [map_mul]
  have hc := charpoly_leftMulMatrix pb
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hd, Algebra.leftMulMatrix_apply,
    LinearMap.charpoly_toMatrix] at hc
  rw [hT]
  exact hc

private lemma w437333 {n : ℕ} (d : Fin n → K[X]) (hd : ∀ i, d i ≠ 0)
    [∀ i, Module.Finite K (K[X] ⧸ Ideal.span {d i})] :
    (w663527 K ((i : Fin n) → K[X] ⧸ Ideal.span {d i})).charpoly =
      ∏ i, d i * C (d i).leadingCoeff⁻¹ := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    refine eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) ?_
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    rw [w095214 (Fin.consLinearEquiv K[X] fun i ↦ K[X] ⧸ Ideal.span {d i}),
      show w663527 K ((K[X] ⧸ Ideal.span {d 0}) ×
          ((i : Fin n) → K[X] ⧸ Ideal.span {d i.succ})) =
        (w663527 K _).prodMap (w663527 K _) from rfl, LinearMap.charpoly_prodMap,
      w437065 (hd 0), ih _ fun i ↦ hd i.succ, Fin.prod_univ_succ]

private lemma w835927 {S : Type*} [CommRing S] [IsDomain S]
    [Algebra K[X] S] [Algebra K S] [IsScalarTower K K[X] S] {n : ℕ}
    (b : Module.Basis (Fin n) K[X] S) {x : S} (hx : x ≠ 0) :
    ∃ _ : Module.Finite K (S ⧸ Ideal.span {x}),
      Associated (w663527 K (S ⧸ Ideal.span {x})).charpoly (Algebra.norm K[X] x) := by
  have hI : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hd := Ideal.smithCoeffs_ne_zero b _ hI
  let e := Ideal.quotientEquivPiSpan (Ideal.span {x}) b hI
  have : Module.Finite K (S ⧸ Ideal.span {x}) := Module.Finite.equiv (e.symm.restrictScalars K)
  refine ⟨this, ?_⟩
  rw [← w095214 e, w437333 _ hd]
  refine .trans (.prod _ _ _ fun i _ ↦ associated_mul_unit_left _ _ ?_)
    (associated_norm_prod_smith b hx).symm
  exact isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 (hd i))).isUnit

private lemma w177083 [IsAlgClosed K] {S : Type*} [CommRing S] [Algebra K[X] S]
    [Algebra K S] [IsScalarTower K K[X] S] {I J : Ideal S} (hIJ : I ≤ J)
    [Module.Finite K (S ⧸ I)] [Module.Finite K (S ⧸ J)] :
    (w663527 K (S ⧸ J)).charpoly ∣ (w663527 K (S ⧸ I)).charpoly :=
  w812076 _ _ ((Ideal.Quotient.factorₐ K[X] hIJ).toLinearMap.restrictScalars K)
    (Ideal.Quotient.factor_surjective hIJ)
    (LinearMap.ext fun v ↦ (map_smul (Ideal.Quotient.factorₐ K[X] hIJ) (X : K[X]) v).symm)

end Charpoly

theorem w940527 : w003172 := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, w740289⟩ := hA.w852237
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.irreducible)
  let w427540 := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := .of_basis w427540
  have : Module.Finite K[X] (AdjoinRoot G) := .of_basis w427540
  set x := AdjoinRoot.mk G (derivative G ^ p) with hx
  set y := AdjoinRoot.mk G (w950630 G ^ p) with hy
  set w := AdjoinRoot.mk G ((u * derivative G + v * w950630 G) ^ p) with hw
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * w950630 G))
  have w706235 : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [hw, hx, hy, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have hΔ : Δ.natDegree = a * N * (N - 1) := hA.w060258
  have w647932 : Δ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) <| by
    have := w740289 1 (one_dvd _) (one_dvd _)
    omega
  have w120671 : Φ ≠ 0 := fun h ↦ by
    have := w740289 Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [hx, map_pow, map_pow, ← hA.w814102]
  have w653346 : Algebra.norm K[X] w = Φ ^ p := by rw [hw, map_pow, map_pow]
  have hx0 : x ≠ 0 := fun h ↦ pow_ne_zero p w647932 (by rw [← hnx, h, Algebra.norm_zero])
  have hw0 : w ≠ 0 := fun h ↦ pow_ne_zero p w120671 (by rw [← w653346, h, Algebra.norm_zero])
  obtain ⟨_, w969964⟩ := w835927 (K := K) w427540 hx0
  obtain ⟨_, w794466⟩ := w835927 (K := K) w427540 hw0
  set J := Ideal.span {x, w}
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have w976717 : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) :=
    Module.Finite.of_surjective ((Ideal.Quotient.factorₐ K hxJ).toLinearMap)
      (Ideal.Quotient.factor_surjective hxJ)
  have w078771 := (w177083 (K := K) hxJ).trans (hnx ▸ w969964.dvd)
  have w736803 := (w177083 (K := K) w976717).trans (w653346 ▸ w794466.dvd)
  set γ := gcd Δ Φ
  have w528902 : γ ≠ 0 := fun h ↦ w647932 ((gcd_eq_zero_iff Δ Φ).mp h).1
  obtain ⟨α, β, hαβ⟩ := (isCoprime_div_gcd_div_gcd w120671).pow (m := p) (n := p)
  have w033262 := EuclideanDomain.mul_div_cancel' w528902 (gcd_dvd_left Δ Φ)
  have w253070 := EuclideanDomain.mul_div_cancel' w528902 (gcd_dvd_right Δ Φ)
  have w739257 : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    rw [← w033262, ← w253070]
    linear_combination (-(γ ^ p)) * hαβ
  have w227506 : (w663527 K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    w739257 ▸ dvd_add (dvd_mul_of_dvd_right w078771 α) (dvd_mul_of_dvd_right w736803 β)
  have w513829 : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (w663527 K _), ← natDegree_pow]
    exact natDegree_le_of_dvd w227506 (pow_ne_zero _ w528902)
  have hγ : γ.natDegree + 2 * N < Δ.natDegree :=
    hΔ ▸ w740289 γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [finrank_quotient_span_eq_natDegree_norm w427540 hx0, hnx, natDegree_pow]
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y)
  let φ : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have w441061 : J.restrictScalars K ≤ LinearMap.ker φ := by
    intro z hz
    obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.mp hz
    have w062960 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    refine (Submodule.Quotient.mk_eq_zero _).2
      ⟨Ideal.Quotient.mk _ (s * AdjoinRoot.mk G (v ^ p)), ?_⟩
    simp only [L, LinearMap.mulLeft_apply, w706235, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, map_add, map_mul, w062960]
    ring
  have w331115 := LinearMap.finrank_le_finrank_of_surjective
    (f := (J.restrictScalars K).liftQ φ w441061 ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap) fun z ↦ by
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  have hmul : p * (γ.natDegree + (2 * N + 1)) ≤ p * Δ.natDegree :=
    Nat.mul_le_mul_left p (by omega)
  rw [hQ] at hsum
  rw [mul_add] at hmul
  change p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end w403962.w897473
