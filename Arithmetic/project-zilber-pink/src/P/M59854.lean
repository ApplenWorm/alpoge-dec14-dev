import Mathlib
import P.M35656
import P.M39160

set_option autoImplicit false
noncomputable section
namespace w581521.w260135
open Filter Topology

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

def w036721 {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (C : Matrix ι ι R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun a b => Matrix.trace (C ^ (a.1 + b.1))

def w436460 {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (C : Matrix ι ι R) : R :=
  (w036721 k C).det

theorem w697883 {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : R →+* S) (k : ℕ) (C : Matrix ι ι R) : φ (w436460 k C) = w436460 k (C.map φ) := by
  unfold w436460
  rw [RingHom.map_det]
  congr 1
  ext a b
  have hp : ∀ n : ℕ, (C.map φ) ^ n = (C ^ n).map φ := fun n => (map_pow φ.mapMatrix C n).symm
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, w036721, Matrix.of_apply, hp,
    Matrix.trace, Matrix.diag, map_sum]

theorem w904028 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Continuous (fun C : Matrix ι ι ℚ_[l] => w436460 k C) := by
  unfold w436460 w036721
  refine Continuous.matrix_det ?_
  exact continuous_pi fun a => continuous_pi fun b => (continuous_pow (a.1 + b.1)).matrix_trace

theorem w735804 {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ) (a : ℂ)
    (ha : a ≠ 0) : v164908 (a • (C - 1)) = v164908 C := by
  unfold v164908
  have h1 : a • (C - 1) = (Units.mk0 a ha) • (C - algebraMap ℂ (Matrix ι ι ℂ) 1) := by
    rw [map_one, Units.smul_def, Units.val_mk0]
  rw [h1, spectrum.unit_smul_eq_smul, ← spectrum.sub_singleton_eq, Set.sub_singleton,
    ← Set.image_smul, Set.image_image, Set.ncard_image_of_injective]
  intro x y hxy
  simp only [Units.smul_def, Units.val_mk0, smul_eq_mul] at hxy
  have := mul_left_cancel₀ ha hxy
  linear_combination this

theorem w572755 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (μ : ℂ) (p : ℕ)
    (hh : ∀ x ∈ f.maxGenEigenspace μ, (f ^ p) x ∈ f.maxGenEigenspace μ) :
    LinearMap.trace ℂ _ ((f ^ p).restrict hh) =
      (Module.finrank ℂ (f.maxGenEigenspace μ) : ℂ) * μ ^ p := by
  have h1 : ∀ x ∈ f.maxGenEigenspace μ, f x ∈ f.maxGenEigenspace μ := fun x hx =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hx
  have key : ∀ n (x : f.maxGenEigenspace μ),
      ((((f.restrict h1) ^ n) x : f.maxGenEigenspace μ) : V) = (f ^ n) x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_coe_apply, ih, pow_succ',
        Module.End.mul_apply]
  have w462571 : (f ^ p).restrict hh = (f.restrict h1) ^ p :=
    LinearMap.ext fun x => Subtype.ext (by rw [LinearMap.restrict_coe_apply, key])
  rw [w462571]
  set g : Module.End ℂ (f.maxGenEigenspace μ) := f.restrict h1 with hg
  set a : Module.End ℂ (f.maxGenEigenspace μ) := algebraMap ℂ _ μ with ha
  have hN : IsNilpotent (g - a) := by
    have := Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f μ
    convert this using 1
    refine LinearMap.ext fun x => Subtype.ext ?_
    change _ = (f - algebraMap ℂ (Module.End ℂ V) μ) (x : V)
    simp [hg, ha, LinearMap.coe_restrict_apply, Module.algebraMap_end_apply]
  have hc : Commute a g := Algebra.commutes μ g
  have hgy : Commute g (g - a) := (Commute.refl g).sub_right hc.symm
  have hay : Commute a (g - a) := hc.sub_right (Commute.refl a)
  have w969259 := Commute.geom_sum₂_mul hc.symm p
  have hnil : IsNilpotent (g ^ p - a ^ p) := by
    rw [← w969259]
    refine Commute.isNilpotent_mul_left ?_ hN
    exact Commute.sum_left _ _ _ fun i _ => (hgy.pow_left i).mul_left (hay.pow_left _)
  have w627932 : LinearMap.trace ℂ _ (g ^ p - a ^ p) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have w630299 : LinearMap.trace ℂ _ (a ^ p) =
      μ ^ p * (Module.finrank ℂ (f.maxGenEigenspace μ) : ℂ) := by
    rw [ha, ← map_pow, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one, smul_eq_mul]
  calc LinearMap.trace ℂ _ (g ^ p)
      = LinearMap.trace ℂ _ (g ^ p - a ^ p) + LinearMap.trace ℂ _ (a ^ p) := by
        rw [← map_add, sub_add_cancel]
    _ = _ := by rw [w627932, w630299, zero_add, mul_comm]

theorem w073903 {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ) :
    ∃ (S : Finset ℂ) (d : ℂ → ℕ), (∀ μ, μ ∈ S ↔ μ ∈ spectrum ℂ C) ∧ (∀ μ ∈ S, d μ ≠ 0) ∧
      ∀ p : ℕ, Matrix.trace (C ^ p) = ∑ μ ∈ S, (d μ : ℂ) * μ ^ p := by
  classical
  set f : Module.End ℂ (ι → ℂ) := Matrix.toLin' C with hf
  have hds : DirectSum.IsInternal (fun μ : ℂ => f.maxGenEigenspace μ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.independent_maxGenEigenspace
      (Module.End.iSup_maxGenEigenspace_eq_top f)
  have hfin : {μ : ℂ | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  have w154699 : spectrum ℂ f = spectrum ℂ C := by
    ext μ
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff_isRoot_charpoly,
      ← LinearMap.charpoly_toMatrix f (Pi.basisFun ℂ ι), LinearMap.toMatrix_eq_toMatrix', hf,
      LinearMap.toMatrix'_toLin', Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hmem : ∀ μ, f.maxGenEigenspace μ ≠ ⊥ ↔ f.HasEigenvalue μ := by
    intro μ
    constructor
    · intro h
      exact (show f.HasUnifEigenvalue μ ⊤ from h).lt zero_lt_one
    · intro h h'
      apply h
      exact eq_bot_iff.mpr (le_trans ((f.genEigenspace μ).monotone (le_top : (1 : ℕ∞) ≤ ⊤))
        (le_of_eq h'))
  have e1 : ∀ M : Matrix ι ι ℂ, LinearMap.trace ℂ (ι → ℂ) (Matrix.toLin' M) = M.trace := by
    intro M
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  have e2 : ∀ p : ℕ, Matrix.toLin' (C ^ p) = f ^ p := by
    intro p
    induction p with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ p ih => rw [pow_succ, Matrix.toLin'_mul, ih, pow_succ]; rfl
  refine ⟨hfin.toFinset, fun μ => Module.finrank ℂ (f.maxGenEigenspace μ), ?_, ?_, ?_⟩
  · intro μ
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, hmem, Module.End.hasEigenvalue_iff_mem_spectrum,
      w154699]
  · intro μ hμ h0
    rw [Set.Finite.mem_toFinset] at hμ
    exact hμ (Submodule.finrank_eq_zero.mp h0)
  · intro p
    rw [← e1, e2, LinearMap.trace_eq_sum_trace_restrict' hds hfin
      (fun μ => Module.End.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).pow_right p) μ)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    exact w572755 f μ p _

theorem w699548 {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ) (m : ℕ) :
    v164908 C ≤ m ↔ ∀ k, m < k → w436460 k C = 0 := by
  classical
  obtain ⟨S, d, hS, hd, w592256⟩ := w073903 C
  have w713276 : v164908 C = S.card := by
    unfold v164908
    rw [show spectrum ℂ C = (S : Set ℂ) from Set.ext fun μ => by simp [hS], Set.ncard_coe_finset]
  let e : Fin S.card ≃ S := S.equivFin.symm
  let v : Fin S.card → ℂ := fun i => ((e i : S) : ℂ)
  have w573381 : Function.Injective v := fun i i' h => e.injective (Subtype.ext h)
  have hfac : ∀ k, w036721 k C = (Matrix.of fun (a : Fin k) (i : Fin S.card) => v i ^ a.1) *
      Matrix.diagonal (fun i => (d (v i) : ℂ)) *
        (Matrix.of fun (i : Fin S.card) (b : Fin k) => v i ^ b.1) := by
    intro k
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.of_apply, w036721]
    rw [w592256, ← Finset.sum_coe_sort S]
    refine (Fintype.sum_equiv e _ _ (fun i => ?_)).symm
    dsimp only [v]
    ring
  have w740289 : ∀ k, S.card < k → w436460 k C = 0 := by
    intro k hk
    by_contra h0
    have hu : IsUnit (w036721 k C) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h0)
    have h1 := Matrix.rank_of_isUnit _ hu
    have h2 : (w036721 k C).rank ≤ S.card := by
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _))
    rw [h1, Fintype.card_fin] at h2
    omega
  have w619423 : w436460 S.card C ≠ 0 := by
    unfold w436460
    rw [hfac]
    have hW : (Matrix.of fun (a : Fin S.card) (i : Fin S.card) => v i ^ a.1) =
        (Matrix.vandermonde v).transpose := by
      ext a i; simp [Matrix.vandermonde_apply]
    have hW' : (Matrix.of fun (i : Fin S.card) (b : Fin S.card) => v i ^ b.1) =
        Matrix.vandermonde v := by
      ext i b; simp [Matrix.vandermonde_apply]
    rw [hW, hW', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    have hV : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr w573381
    have hD : ∏ i, (d (v i) : ℂ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hd _ (e i).2)
    exact mul_ne_zero (mul_ne_zero hV hD) hV
  rw [w713276]
  constructor
  · intro h k hk
    exact w740289 k (by omega)
  · intro h
    by_contra hlt
    exact w619423 (h _ (not_le.mp hlt))

theorem w509262 {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (x : Fin r → Matrix ι ι ℂ)
    (k : ℕ) (h : ∀ t : Fin r → ℕ, w436460 k (∑ i, (t i : ℂ) • x i) = 0) (z : Fin r → ℂ) :
    w436460 k (∑ i, z i • x i) = 0 := by
  classical
  set Y : Matrix ι ι (MvPolynomial (Fin r) ℂ) :=
    ∑ i, (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) •
      (x i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin r) ℂ) with w948063
  have hY : ∀ w : Fin r → ℂ, Y.map (MvPolynomial.eval w) = ∑ i, w i • x i := by
    intro w
    ext a b
    simp [w948063, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply]
  have hQ : w436460 k Y = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℂ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective) ?_
    intro w hw
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_range, true_implies] at hw
    choose t ht using hw
    have hwt : w = fun i => (t i : ℂ) := funext fun i => (ht i).symm
    have := w697883 (MvPolynomial.eval w) k Y
    rw [hY, hwt] at this
    rw [map_zero, hwt, this]
    exact h t
  have := w697883 (MvPolynomial.eval z) k Y
  rw [hQ, map_zero, hY] at this
  exact this.symm

theorem w590552 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : ℚ_[l] →+* ℂ) (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ)
    (hG : ∀ g ∈ G, v164908 (g.map j) ≤ m)
    (L : List (Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l])) (hL : ∀ p ∈ L, w435135 p.1 p.2)
    (w406982 : ∀ p ∈ L, p.1 ∈ G) : ∀ k, m < k → w436460 k (L.map Prod.snd).sum = 0 := by
  intro k hk
  have hlim := w224668 L hL
  have hc := ((w904028 (l := l) (ι := ι) k).tendsto _).comp hlim
  have w579418 : ∀ n : ℕ,
      w436460 k (((l : ℚ_[l]) ^ n)⁻¹ • ((L.map fun p : Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l] => p.1 ^ l ^ n).prod - 1)) = 0 := by
    intro n
    have hmem : (L.map fun p : Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l] => p.1 ^ l ^ n).prod ∈ G := by
      apply Submonoid.list_prod_mem
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact pow_mem (w406982 p hp) _
    have hc0 : j ((l : ℚ_[l]) ^ n)⁻¹ ≠ 0 := by
      rw [map_inv₀]
      exact inv_ne_zero ((map_ne_zero j).mpr
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)))
    have w428092 : (((l : ℚ_[l]) ^ n)⁻¹ • ((L.map fun p : Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l] => p.1 ^ l ^ n).prod - 1)).map j =
        j ((l : ℚ_[l]) ^ n)⁻¹ • (((L.map fun p : Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l] => p.1 ^ l ^ n).prod).map j - 1) := by
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_mul, map_sub]
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    apply j.injective
    rw [map_zero, w697883, w428092]
    refine (w699548 _ m).mp ?_ k hk
    rw [w735804 _ _ hc0]
    exact hG _ hmem
  refine tendsto_nhds_unique hc ?_
  have w990265 : ((fun C : Matrix ι ι ℚ_[l] => w436460 k C) ∘ fun n : ℕ =>
      ((l : ℚ_[l]) ^ n)⁻¹ • ((L.map fun p : Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l] => p.1 ^ l ^ n).prod - 1)) = fun _ => (0 : ℚ_[l]) :=
    funext fun n => w579418 n
  rw [w990265]
  exact tendsto_const_nhds

theorem w394944 : w005709 := by
  intro l _ ι _ _ j G m hG A hA
  classical
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.mp hA
  have hg : ∀ i, ∃ h ∈ G, ∃ B, w435135 h B ∧ (g i : Matrix ι ι ℂ) = B.map j := fun i => (g i).2
  choose h w739744 B hB hgB using hg
  rw [w699548]
  intro k hk
  have hs : ∑ i, f i • (g i : Matrix ι ι ℂ) = ∑ i, f i • (B i).map j :=
    Finset.sum_congr rfl fun i _ => by rw [hgB i]
  rw [hs]
  refine w509262 (fun i => (B i).map j) k (fun t => ?_) f
  show w436460 k (∑ i, (t i : ℂ) • (B i).map j) = 0
  have e : ∑ i, (t i : ℂ) • (B i).map j = (∑ i, t i • B i).map j := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.map_apply, map_sum, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul, nsmul_eq_mul]
  set L : List (Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l]) :=
    List.ofFn fun i => (h i ^ t i, t i • B i) with w546845
  have hL : ∀ p ∈ L, w435135 p.1 p.2 := by
    intro p hp
    rw [w546845, List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    exact w516237 (h i) (B i) (hB i) (t i)
  have w406982 : ∀ p ∈ L, p.1 ∈ G := by
    intro p hp
    rw [w546845, List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    exact pow_mem (w739744 i) _
  have hsum : (L.map Prod.snd).sum = ∑ i, t i • B i := by
    simp [w546845, List.map_ofFn, List.sum_ofFn]
  have w005232 := w590552 j G m hG L hL w406982 k hk
  rw [hsum] at w005232
  rw [e, ← w697883, w005232, map_zero]

theorem w302044 : w938007 := w398236 w394944

end w581521.w260135
