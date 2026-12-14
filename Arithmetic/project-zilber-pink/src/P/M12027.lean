import Mathlib
import P.M32929

set_option autoImplicit false

namespace w581521.w209888
open Matrix Module

def w166204 {n : ℕ} (_ : w148367 n) : Type := Fin n → ℝ

section
variable {n : ℕ} (L : w148367 n)

instance : AddCommGroup (w166204 L) := inferInstanceAs (AddCommGroup (Fin n → ℝ))
instance : Module ℝ (w166204 L) := inferInstanceAs (Module ℝ (Fin n → ℝ))
instance : Module.Finite ℝ (w166204 L) := inferInstanceAs (Module.Finite ℝ (Fin n → ℝ))
instance : LieRing (w166204 L) where
  bracket u v := (ad L ℝ u *ᵥ v : Fin n → ℝ)
  add_lie u v w := (congrArg (· *ᵥ (w : Fin n → ℝ)) (w581521.L.w512220 (L := L) (R := ℝ) u v)).trans
    (Matrix.add_mulVec _ _ _)
  lie_add u v w := Matrix.mulVec_add _ _ _
  lie_self u := w581521.L.w567354 (L := L) (R := ℝ) u
  leibniz_lie u v w := w581521.L.v511422 (L := L) u v w
instance : LieAlgebra ℝ (w166204 L) where
  lie_smul c u v := Matrix.mulVec_smul _ _ _

theorem w697297 (u v : w166204 L) : ⁅u, v⁆ = (ad L ℝ u *ᵥ v : Fin n → ℝ) := rfl

theorem w405268 (u v : w166204 L) (k : ℕ) :
    ((LieAlgebra.ad ℝ (w166204 L) u) ^ k) v = ((ad L ℝ u) ^ k *ᵥ v : Fin n → ℝ) := by
  induction k with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    exact (Matrix.one_mulVec _).symm
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show ad L ℝ u *ᵥ (ad L ℝ u ^ k *ᵥ v) = _
    rw [pow_succ']
    exact Matrix.mulVec_mulVec _ _ _

theorem w098526 (u : w166204 L) :
    (LieAlgebra.ad ℝ (w166204 L) u : Module.End ℝ (w166204 L)) = Matrix.toLin' (ad L ℝ u) := by
  ext v
  rfl

theorem w204732 (u : w166204 L) :
    finrank ℝ (LieSubalgebra.engel ℝ u) = (ad L ℝ u).charpoly.natTrailingDegree := by
  calc finrank ℝ (LieSubalgebra.engel ℝ u)
      = finrank ℝ ((LieAlgebra.ad ℝ (w166204 L) u).maxGenEigenspace 0) := rfl
    _ = (LieAlgebra.ad ℝ (w166204 L) u).charpoly.natTrailingDegree :=
        LinearMap.finrank_maxGenEigenspace_zero_eq _
    _ = (Matrix.toLin' (ad L ℝ u)).charpoly.natTrailingDegree :=
        congrArg (fun f => LinearMap.charpoly f |>.natTrailingDegree) (w098526 L u)
    _ = (ad L ℝ u).charpoly.natTrailingDegree := congrArg Polynomial.natTrailingDegree (Matrix.charpoly_toLin' _)

theorem w043235 {A : w427199 n ℝ} (h : A ^ 3 = -A) (m : ℕ) : A ^ (2 * m + 1) = (-1 : ℝ) ^ m • A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, pow_add, ih, smul_mul_assoc, (pow_succ' A 2).symm, h, pow_succ]
    simp [smul_neg, neg_smul, mul_comm]

theorem w435396 {A : w427199 n ℝ} (h : A ^ 3 = -A) {v : w295602 n ℝ} {k : ℕ} (hk : A ^ k *ᵥ v = 0) : A *ᵥ v = 0 := by
  have e : A ^ (2 * k + 1) *ᵥ v = 0 := by
    rw [show 2 * k + 1 = (k + 1) + k by ring, pow_add, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]
  rw [w043235 h, Matrix.smul_mulVec] at e
  exact (smul_eq_zero.1 e).resolve_left (pow_ne_zero _ (by norm_num))

theorem w514769 (t x : w295602 n ℝ) (htx : ad L ℝ t *ᵥ x = 0) (hx : ad L ℝ x ^ 3 = -ad L ℝ x)
    (w159613 : ∀ a b : ℝ, (ad L ℝ t).charpoly.natTrailingDegree ≤ (ad L ℝ (a • t + b • x)).charpoly.natTrailingDegree)
    (v : w295602 n ℝ) (w573381 : ad L ℝ t *ᵥ v = 0) : ad L ℝ x *ᵥ v = 0 := by
  let t' : w166204 L := t
  let x' : w166204 L := x
  have hxt : ⁅x', t'⁆ = 0 := by rw [← lie_skew]; show -(ad L ℝ t *ᵥ x) = 0; rw [htx, neg_zero]
  have w483835 : ⁅t', x'⁆ = 0 := htx
  let U : LieSubalgebra ℝ (w166204 L) :=
    { (Submodule.span ℝ {t', x'} : Submodule ℝ (w166204 L)) with
      lie_mem' := by
        intro u w hu hw
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
        obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hw
        have : ⁅a • t' + b • x', c • t' + d • x'⁆ = 0 := by
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hxt, w483835, smul_zero, add_zero]
        rw [this]
        exact Submodule.zero_mem _ }
  have mU : ∀ a b : ℝ, a • t' + b • x' ∈ U := fun a b => Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
  have w410407 : t' ∈ U := by simpa using mU 1 0
  have xU : x' ∈ U := by simpa using mU 0 1
  have hLK : finrank ℝ (w166204 L) ≤ Cardinal.mk ℝ := by
    rw [Cardinal.mk_real]
    exact (Cardinal.nat_lt_continuum _).le
  have hle : U ≤ LieSubalgebra.engel ℝ t' := by
    intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    rw [LieSubalgebra.mem_engel_iff]
    refine ⟨1, ?_⟩
    rw [pow_one, LieAlgebra.ad_apply]
    simp only [lie_add, lie_smul, lie_self, w483835, smul_zero, add_zero]
  have hbot := LieAlgebra.engel_isBot_of_isMin hLK U ⟨LieSubalgebra.engel ℝ t', t', w410407, rfl⟩ hle (by
    rintro ⟨_, y, hy, rfl⟩ w593853
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
    have h1 : LieSubalgebra.engel ℝ (a • t' + b • x') ≤ LieSubalgebra.engel ℝ t' := w593853
    have h2 : finrank ℝ (LieSubalgebra.engel ℝ t') ≤ finrank ℝ (LieSubalgebra.engel ℝ (a • t' + b • x')) := by
      rw [w204732, w204732]
      exact w159613 a b
    have : (LieSubalgebra.engel ℝ (a • t' + b • x')).toSubmodule = (LieSubalgebra.engel ℝ t').toSubmodule :=
      Submodule.eq_of_le_of_finrank_le h1 h2
    show LieSubalgebra.engel ℝ t' ≤ LieSubalgebra.engel ℝ (a • t' + b • x')
    exact ((LieSubalgebra.toSubmodule_inj _ _).1 this).ge)
  have hv' : (show w166204 L from v) ∈ LieSubalgebra.engel ℝ t' :=
    (LieSubalgebra.mem_engel_iff ℝ t' _).2 ⟨1, by rw [pow_one]; exact w573381⟩
  have := hbot ⟨LieSubalgebra.engel ℝ x', x', xU, rfl⟩ hv'
  obtain ⟨k, hk⟩ := (LieSubalgebra.mem_engel_iff ℝ x' _).1 this
  rw [w405268] at hk
  exact w435396 hx hk

end

noncomputable def w616231 {n : ℕ} (L : w148367 n) (j : ℕ) : MvPolynomial (Fin n) ℚ :=
  (ad L (MvPolynomial (Fin n) ℚ) (fun i => MvPolynomial.X i)).charpoly.coeff j

theorem w576546 {n : ℕ} (L : w148367 n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin n → R) :
    (ad L R u).map f = ad L S (f ∘ u) := by
  ext i j
  simp [ad, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply]

theorem w054753 {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (j : ℕ) (y : Fin n → K) :
    MvPolynomial.aeval y (w616231 L j) = (ad L K y).charpoly.coeff j := by
  have e := Matrix.charpoly_map (ad L (MvPolynomial (Fin n) ℚ) (fun i => MvPolynomial.X i))
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom
  rw [w576546] at e
  have e2 : ((MvPolynomial.aeval y : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom ∘ fun i => MvPolynomial.X i) = y := by
    funext i
    simp
  rw [e2] at e
  rw [e, Polynomial.coeff_map]
  rfl

theorem w899420 {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)) (P : MvPolynomial (Fin n) ℚ)
    (h : ∀ a ∈ V, MvPolynomial.eval a P = 0) (y : Fin n → ℝ)
    (hy : y ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (V : Set (Fin n → ℚ)))) :
    MvPolynomial.aeval y P = 0 := by
  classical
  let d := Module.finrank ℚ V
  let b := Module.finBasis ℚ V
  let v : Fin d → Fin n → ℚ := fun k => (b k : Fin n → ℚ)
  let Q : MvPolynomial (Fin d) ℚ := MvPolynomial.aeval (fun i => ∑ k, MvPolynomial.C (v k i) * MvPolynomial.X k) P
  have hQ : ∀ (K : Type) [Field K] [CharZero K] (s : Fin d → K),
      MvPolynomial.aeval s Q = MvPolynomial.aeval (fun i => ∑ k, s k * (v k i : K)) P := by
    intro K _ _ s
    simp only [Q]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hf : (fun i => (MvPolynomial.aeval s) (∑ k, MvPolynomial.C (v k i) * MvPolynomial.X k)) =
        fun i => ∑ k, s k * (v k i : K) := by
      funext i
      simp [map_sum, mul_comm]
    rw [hf]
  have w828684 : Q = 0 := by
    apply MvPolynomial.funext
    intro s
    have := hQ ℚ s
    simp only [MvPolynomial.coe_aeval_eq_eval, map_zero] at this ⊢
    rw [show MvPolynomial.eval s Q = MvPolynomial.aeval s Q from rfl, this]
    refine h _ ?_
    have : (fun i => ∑ k, s k * (v k i : ℚ)) = ((∑ k, s k • b k : V) : Fin n → ℚ) := by
      funext i
      simp [v, Finset.sum_apply]
    simp only [Rat.cast_id]
    rw [this]
    exact Submodule.coe_mem _
  have w477261 : Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (V : Set (Fin n → ℚ))) ≤
      Submodule.span ℝ (Set.range fun k i => (v k i : ℝ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have e := b.sum_repr ⟨a, ha⟩
    have e' : a = ∑ k, (b.repr ⟨a, ha⟩ k) • v k := by
      have := congrArg Subtype.val e
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [e']
    have : (fun i => ((∑ k, (b.repr ⟨a, ha⟩ k) • v k) i : ℝ)) = ∑ k, ((b.repr ⟨a, ha⟩ k : ℚ) : ℝ) • fun i => (v k i : ℝ) := by
      funext i
      simp [Finset.sum_apply]
    show (fun i => ((∑ k, (b.repr ⟨a, ha⟩ k) • v k) i : ℝ)) ∈ _
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (w477261 hy)
  have := hQ ℝ s
  rw [w828684, map_zero] at this
  rw [← hs]
  have w694113 : (∑ k, s k • fun i => (v k i : ℝ)) = fun i => ∑ k, s k * (v k i : ℝ) := by
    funext i
    simp [Finset.sum_apply]
  rw [w694113]
  exact this.symm

end w581521.w209888
