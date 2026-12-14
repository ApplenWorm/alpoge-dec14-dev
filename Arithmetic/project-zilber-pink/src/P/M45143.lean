import Mathlib
import P.M81238

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix Complex NumberField w581521.w209888
open w692049 (w793557 w277309)
open E (w870640 w265173 v734540)
open w581521.Lie (v298013 w059037)
open Polynomial

section w713451
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K]

theorem w008574 (x y : w295602 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem w366678 (c : K) (x : w295602 n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem w389172 : ad L K (0 : w295602 n K) = 0 := by simp [ad]

theorem w685670 (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem w485725 (x y : w295602 n K) (k : Fin n) :
    w059037 L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [w059037, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem w023946 (x y : w295602 n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem w792098 (c : K) (M : w427199 n K) (v : w295602 n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem w148862 (x y : w295602 n K) :
    ad L K (w059037 L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (w059037 L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, w485725, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := w023946 L x y
  have w694113 : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [w023946, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, w694113, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, w685670]

theorem w094480 (x y v : w295602 n K) :
    ad L K x *ᵥ w059037 L K y v = w059037 L K (ad L K x *ᵥ y) v + w059037 L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (w148862 L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [w059037] at h ⊢
  rw [h]; abel

theorem w065415 (x y v : w295602 n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (w573381 : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ w059037 L K y v = (a + b) • w059037 L K y v := by
  rw [w094480, hy, w573381]
  simp only [w059037, w366678, w792098, Matrix.mulVec_smul, add_smul]

theorem w706459 (y y' v : w295602 n K) : w059037 L K (y + y') v = w059037 L K y v + w059037 L K y' v := by
  simp [w059037, w008574, Matrix.add_mulVec]

theorem w221093 (y v v' : w295602 n K) : w059037 L K y (v + v') = w059037 L K y v + w059037 L K y v' := by
  simp [w059037, Matrix.mulVec_add]

theorem w928378 (c : K) (y v : w295602 n K) : w059037 L K (c • y) v = c • w059037 L K y v := by
  simp [w059037, w366678, w792098]

theorem w836565 (c : K) (y v : w295602 n K) : w059037 L K y (c • v) = c • w059037 L K y v := by
  simp [w059037, Matrix.mulVec_smul]

theorem w749320 (v : w295602 n K) : w059037 L K 0 v = 0 := by simp [w059037, w389172]
theorem w473406 (v : w295602 n K) : w059037 L K v 0 = 0 := by simp [w059037]

theorem w058654 (y y' v : w295602 n K) : w059037 L K (y - y') v = w059037 L K y v - w059037 L K y' v := by
  have := w706459 L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem w955683 (y v v' : w295602 n K) : w059037 L K y (v - v') = w059037 L K y v - w059037 L K y v' := by
  simp [w059037, Matrix.mulVec_sub]

theorem w450217 (c c' b : w295602 n K) :
    w059037 L K (w059037 L K c c') b = w059037 L K c (w059037 L K c' b) - w059037 L K c' (w059037 L K c b) := by
  have h := w148862 L c c'
  simp only [w059037] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end w713451


theorem w882705 {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (x : w295602 n K) : w059037 L K x x = 0 := by
  ext k
  rw [w485725, Pi.zero_apply]
  have h : ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt i j k]; push_cast; ring
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

def w993446 {n : ℕ} (_L : w148367 n) (K : Type) : Type := Fin n → K

section w993446
variable {n : ℕ} (L : w148367 n) (K : Type) [Field K] [CharZero K]

instance w993446.w194842 : LieRing (w993446 L K) :=
  { (inferInstance : AddCommGroup (Fin n → K)) with
    bracket := fun x y => w059037 L K x y
    add_lie := fun x y z => w706459 L x y z
    lie_add := fun x y z => w221093 L x y z
    lie_self := fun x => w882705 L x
    leibniz_lie := fun x y z => w094480 L x y z }

instance w993446.w328458 : LieAlgebra K (w993446 L K) :=
  { (inferInstance : Module K (Fin n → K)) with
    lie_smul := fun c x y => w836565 L c x y }

instance w993446.w608120 : FiniteDimensional K (w993446 L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

theorem w390033 (x y : w993446 L K) : ⁅x, y⁆ = (w059037 L K x y : w993446 L K) := rfl

theorem w318875 (M : w427199 n K) : LinearMap.trace K (Fin n → K) M.mulVecLin = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

theorem w323133 (x y : w993446 L K) :
    killingForm K (w993446 L K) x y = (ad L K x * ad L K y).trace := by
  rw [killingForm_apply_apply, ← w318875, Matrix.mulVecLin_mul]
  rfl

theorem w395831 (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast).trace = (((L.c i * L.c j).trace : ℤ) : K) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem w239931 (hp : (w715738 L).Nonempty) : (w825663 L K).det ≠ 0 := by
  obtain ⟨J, w513829⟩ := hp
  let w078149 : w427199 n ℤ := Matrix.of fun i j => (L.c i * L.c j).trace
  have hk : ∀ (R : Type) [CommRing R], w825663 L R = (Int.castRingHom R).mapMatrix w078149 := by
    intro R _; ext i j; simp [w825663, w078149]
  have h1 := w513829.2.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul, hk ℝ, ← RingHom.map_det] at h1
  have w512847 : w078149.det ≠ 0 := by
    intro h0; apply h1; simp [h0]
  rw [hk K, ← RingHom.map_det, eq_intCast]
  exact_mod_cast w512847

theorem w588417 (hp : (w715738 L).Nonempty) : LieAlgebra.IsKilling K (w993446 L K) := by
  refine ⟨(LieSubmodule.eq_bot_iff _).mpr fun x hx => ?_⟩
  rw [LieIdeal.mem_killingCompl] at hx
  have w573381 : w825663 L K *ᵥ x = 0 := by
    ext i
    have := hx (show w993446 L K from Pi.single i 1) (LieSubmodule.mem_top _)
    erw [w323133, w023946, Matrix.trace_sum] at this
    simp only [Matrix.trace_sum, Matrix.trace_smul, w395831, Pi.single_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, w825663, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    simp [ite_mul, Finset.sum_ite_eq', mul_comm]
  exact Matrix.eq_zero_of_mulVec_eq_zero (w239931 L K hp) w573381
end w993446

def w323676 {n : ℕ} {L : w148367 n} {K : Type} (y : w993446 L K) : w295602 n K := y

def w026301 {n : ℕ} (L : w148367 n) (K : Type) [Field K] [CharZero K] : w993446 L K →ₗ[K] w295602 n K where
  toFun := w323676
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem w691757 {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] : w323676 (0 : w993446 L K) = 0 := rfl
section w463723
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem w683418 {f : Module.End K V} {μ : K} {v : V} (w573381 : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨w573381, h0⟩)

theorem w362643 [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (w573381 : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨w573381, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem w915206 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (w081924 : ∀ a b, P a → P b → P (a + b)) (w022294 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) w022294 h0 w081924
end w463723


section w839681
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def w936836 (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def w580700 (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (w936836 f) id μ

theorem w625124 (f : Module.End K V) {μ : K} (hμ : μ ∈ w936836 f) : (w580700 f μ).eval μ = 1 := by
  show (Lagrange.basis (w936836 f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := w936836 f) (Set.injOn_id _) hμ

theorem w855500 (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ w936836 f) :
    (w580700 f μ).eval ν = 0 := by
  show (Lagrange.basis (w936836 f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := w936836 f) h hν

theorem w404441 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ w936836 f, aeval f (w580700 f μ) v := by
  refine w915206 hD (P := fun v => v = ∑ μ ∈ w936836 f, aeval f (w580700 f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [w683418 hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ w936836 f := w362643 hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [w855500 f hμ hν, zero_smul])
      (fun h => absurd hν h), w625124 f hν, one_smul]

theorem w277293 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (w580700 f μ) v ∈ f.eigenspace μ := by
  refine w915206 hD (P := fun v => aeval f (w580700 f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [w683418 hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [w855500 f hμν (w362643 hw h0), zero_smul]; exact zero_mem _

theorem w966074 {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem w481594 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ w936836 f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (w580700 f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [w404441 hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (w277293 hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end w839681


section w635587
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (w993446 L K)] (H : LieSubalgebra K (w993446 L K)) [H.IsCartanSubalgebra]

theorem w721686 (z : H) {χ : H → K} {y : w993446 L K} (hy : y ∈ rootSpace H χ) :
    ad L K (w323676 (z : w993446 L K)) *ᵥ w323676 y = χ z • w323676 y := by
  have := lie_eq_smul_of_mem_rootSpace hy z
  rw [LieSubalgebra.coe_bracket_of_module] at this
  exact congrArg w323676 this

theorem w384889 : ⨆ χ : Weight K H (w993446 L K), (rootSpace H χ).toSubmodule = ⊤ := by
  rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]

theorem w126978 {P : w993446 L K → Prop} (h0 : P 0) (w081924 : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (w993446 L K)), ∀ y ∈ rootSpace H χ, P y) (v : w993446 L K) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [w384889 H]; exact Submodule.mem_top)
    (fun χ y hy => hm χ y hy) h0 w081924

theorem w798186 {P : w295602 n K → Prop} (h0 : P 0) (w081924 : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (w993446 L K)), ∀ y ∈ rootSpace H χ, P (w323676 y)) (v : w295602 n K) : P v :=
  w126978 H (P := fun y => P (w323676 y)) h0 w081924 hm v

theorem w715716 (z : H) (hz : ∀ χ : Weight K H (w993446 L K), ∃ k : ℤ, χ z = k) :
    v817048 L (w323676 (z : w993446 L K)) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  refine w798186 H (P := fun v => v ∈ v817048 L (w323676 (z : w993446 L K))) (zero_mem _)
    (fun a b ha hb => add_mem ha hb) ?_ v
  intro χ y hy
  obtain ⟨k, hk⟩ := hz χ
  have : w323676 y ∈ wt L (w323676 (z : w993446 L K)) k := by
    show w323676 y ∈ Module.End.eigenspace (ad L K (w323676 (z : w993446 L K))).mulVecLin (k : K)
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, w721686 H z hy, hk]
  exact (le_iSup (fun i : ℤ => wt L (w323676 (z : w993446 L K)) i) k) this

variable {H} in
theorem w998325 {I : w579530 n K} (hI : w831843 L I = ⊤) {χ : Weight K H (w993446 L K)} {a : H}
    (ha : w323676 (a : w993446 L K) ∈ I) (hχ : χ a ≠ 0) : ∀ y ∈ rootSpace H χ, w323676 y ∈ I := by
  intro y hy
  have hy' : ad L K (w323676 (a : w993446 L K)) *ᵥ w323676 y ∈ I := by
    have w286368 : w323676 y ∈ w831843 L I := by rw [hI]; exact Submodule.mem_top
    simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at w286368
    exact w286368 _ ha
  rw [w721686 H a hy] at hy'
  have := I.smul_mem (χ a)⁻¹ hy'
  rwa [smul_smul, inv_mul_cancel₀ hχ, one_smul] at this

def w577926 (I : w579530 n K) : Finset (Weight K H (w993446 L K)) :=
  Finset.univ.filter fun α => α.IsNonZero ∧ ∀ y ∈ rootSpace H α, w323676 y ∈ I

variable {H} in
theorem w844686 {I : w579530 n K} (hI : w831843 L I = ⊤) {α : Weight K H (w993446 L K)} (hα : α ∈ w577926 H I) :
    w323676 ((coroot α : H) : w993446 L K) ∈ I := by
  have hm := (mem_corootSpace (α : H → K) (x := coroot α)).mp (coroot_mem_corootSpace α)
  have := (Submodule.span_le (p := I.comap (w026301 L K))).mpr ?_ hm
  · exact this
  rintro _ ⟨y, hy, z, hz, rfl⟩
  have hyI := (Finset.mem_filter.mp hα).2.2 y hy
  have w815141 : w323676 z ∈ w831843 L I := by rw [hI]; exact Submodule.mem_top
  simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at w815141
  exact w815141 _ hyI

def w409064 (α : Weight K H (w993446 L K)) : ℕ := (Fintype.equivFin (Weight K H (w993446 L K)) α : ℕ)

theorem w845907 : Function.Injective (w409064 H) := fun a b h =>
  (Fintype.equivFin _).injective (Fin.ext h)

def w997758 (α χ : Weight K H (w993446 L K)) : ℤ := chainBotCoeff α χ - chainTopCoeff α χ

theorem w858184 (α χ : Weight K H (w993446 L K)) : χ (coroot α) = (w997758 H α χ : K) := by
  rw [apply_coroot_eq_cast, w997758]

def w408379 (I : w579530 n K) (χ : Weight K H (w993446 L K)) : ℤ[X] :=
  ∑ α ∈ w577926 H I, Polynomial.C (w997758 H α χ) * Polynomial.X ^ w409064 H α

variable {H} in
theorem w550477 {I : w579530 n K} {χ : Weight K H (w993446 L K)} (hχ : χ ∈ w577926 H I) : w408379 H I χ ≠ 0 := by
  intro h0
  have hc := congrArg (fun p => p.coeff (w409064 H χ)) h0
  simp only [w408379, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single χ (fun α _ hα => if_neg (fun h => hα (w845907 H h).symm))
    (fun h => absurd hχ h), if_pos rfl] at hc
  have h2 : χ (coroot χ) = 2 := root_apply_coroot (Finset.mem_filter.mp hχ).2.1
  rw [w858184, hc] at h2
  norm_num at h2

theorem w569950 (I : w579530 n K) : ∃ t : ℕ, ∀ χ ∈ w577926 H I, (w408379 H I χ).eval (t : ℤ) ≠ 0 := by
  have hQ : (∏ χ ∈ w577926 H I, w408379 H I χ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun χ hχ => w550477 hχ
  by_contra h
  push Not at h
  apply hQ
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (t : ℤ)) Nat.cast_injective fun t => ?_
  obtain ⟨χ, hχ, h0⟩ := h t
  show Polynomial.IsRoot _ _
  rw [Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hχ h0

def w773315 (I : w579530 n K) (t : ℕ) : H := ∑ α ∈ w577926 H I, ((t : K) ^ w409064 H α) • coroot α

theorem w401711 (I : w579530 n K) (t : ℕ) (χ : Weight K H (w993446 L K)) :
    χ (w773315 H I t) = (((w408379 H I χ).eval (t : ℤ) : ℤ) : K) := by
  rw [← Weight.toLinear_apply, w773315, map_sum]
  simp only [map_smul, Weight.toLinear_apply, w858184, smul_eq_mul, w408379, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  push_cast
  exact Finset.sum_congr rfl fun α _ => by ring

variable {H} in
theorem w433750 {I : w579530 n K} (hI : w831843 L I = ⊤) (t : ℕ) : w323676 ((w773315 H I t : H) : w993446 L K) ∈ I := by
  have : ((w773315 H I t : H) : w993446 L K) =
      ∑ α ∈ w577926 H I, ((t : K) ^ w409064 H α) • ((coroot α : H) : w993446 L K) := by
    simp [w773315]
  show ((w773315 H I t : H) : w993446 L K) ∈ I.comap (w026301 L K)
  rw [this]
  exact Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (w844686 hI hα)
end w635587

section w561128
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (w993446 L K)] {H : LieSubalgebra K (w993446 L K)} [H.IsCartanSubalgebra]

def w277344 (H : LieSubalgebra K (w993446 L K)) [H.IsCartanSubalgebra] (I : w579530 n K) (t : ℕ) : Module.End K (w295602 n K) :=
  (ad L K (w323676 ((w773315 H I t : H) : w993446 L K))).mulVecLin

theorem w448689 {I : w579530 n K} (hI : w831843 L I = ⊤) {χ β : Weight K H (w993446 L K)} (hχ : χ ∈ w577926 H I)
    (hβ : β.IsNonZero) (w800312 : β ∉ w577926 H I) : χ (coroot β) = 0 := by
  have h1 : β (coroot χ) = 0 := by
    by_contra h
    exact w800312 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ, w998325 hI (w844686 hI hχ) h⟩)
  have h2 := LieModule.traceForm_comm K H (w993446 L K) (coroot χ) (coroot β)
  rw [traceForm_coroot, traceForm_coroot, h1] at h2
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero] at h2
  have w713276 := inv_ne_zero (root_apply_cartanEquivDual_symm_ne_zero (Finset.mem_filter.mp hχ).2.1)
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact (mul_eq_zero.mp h).resolve_left w713276

theorem w943051 {χ : Weight K H (w993446 L K)} (h : ¬ χ.IsNonZero) (a : H) : χ a = 0 := by
  have h' : χ.IsZero := by simpa [Weight.IsNonZero] using h
  exact congrFun h' a

theorem w305716 {I : w579530 n K} (hI : w831843 L I = ⊤) (y : H) (hy : w323676 (y : w993446 L K) ∈ I) :
    w323676 (y : w993446 L K) ∈ Submodule.span K
      (((w577926 H I).image fun α => w323676 ((coroot α : H) : w993446 L K)) : Set (w295602 n K)) := by
  let ι : H →ₗ[K] w295602 n K := (w026301 L K).comp (H.incl : H →ₗ[K] w993446 L K)
  have hι : ∀ z : H, ι z = w323676 (z : w993446 L K) := fun _ => rfl
  have htop : ⨆ α : Weight K H (w993446 L K), ⨆ (_ : α.IsNonZero), (K ∙ coroot α) = (⊤ : Submodule K H) := by
    have := congrArg LieSubmodule.toSubmodule (biSup_corootSpace_eq_top (K := K) (H := H) (L := w993446 L K))
    simpa only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule,
      coe_corootSpace_eq_span_singleton] using this
  let w383021 : Submodule K H := Submodule.span K ((fun α => coroot α) '' ((w577926 H I : Finset _) : Set (Weight K H (w993446 L K))))
  let w851666 : Submodule K H := Submodule.span K ((fun α => coroot α) '' {β : Weight K H (w993446 L K) | β.IsNonZero ∧ β ∉ w577926 H I})
  have hle : (⊤ : Submodule K H) ≤ w383021 ⊔ w851666 := by
    rw [← htop]
    refine iSup_le fun α => iSup_le fun hα => ?_
    rw [Submodule.span_singleton_le_iff_mem]
    by_cases w743886 : α ∈ w577926 H I
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨α, w743886, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨α, ⟨hα, w743886⟩, rfl⟩)
  obtain ⟨w223984, hy1, y2, hy2, hsum⟩ := Submodule.mem_sup.mp (hle (Submodule.mem_top : y ∈ ⊤))
  have w721042 : w383021 ≤ I.comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact w844686 hI (Finset.mem_coe.mp hα)
  have w608029 : ι y2 ∈ I := by
    have : y2 = y - w223984 := by rw [← hsum]; abel
    rw [this, map_sub]
    exact sub_mem hy (w721042 hy1)
  have hz : ∀ χ : Weight K H (w993446 L K), χ y2 = 0 := by
    intro χ
    by_cases w549795 : χ.IsNonZero
    · by_cases w277272 : χ ∈ w577926 H I
      · have w315701 : w851666 ≤ LinearMap.ker (Weight.toLinear K H (w993446 L K) χ) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨β, ⟨hβ, w800312⟩, rfl⟩
          show Weight.toLinear K H (w993446 L K) χ (coroot β) = 0
          rw [Weight.toLinear_apply]
          exact w448689 hI w277272 hβ w800312
        have := w315701 hy2
        rwa [LinearMap.mem_ker, Weight.toLinear_apply] at this
      · by_contra h
        exact w277272 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w549795, w998325 hI w608029 h⟩)
    · exact w943051 w549795 y2
  have w338511 : y2 = 0 := by
    have hm : y2 ∈ ⨅ χ : Weight K H (w993446 L K), χ.ker := by
      refine Submodule.mem_iInf _ |>.mpr fun χ => ?_
      simp only [Weight.ker, LinearMap.mem_ker, Weight.toLinear_apply]
      exact hz χ
    rw [iInf_ker_weight_eq_bot] at hm
    exact (Submodule.mem_bot K).mp hm
  have w315725 : y = w223984 := by rw [← hsum, w338511, add_zero]
  have w525757 : w383021 ≤ (Submodule.span K
      (((w577926 H I).image fun α => w323676 ((coroot α : H) : w993446 L K)) : Set (w295602 n K))).comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hα)))
  rw [← hι, w315725]
  exact w525757 hy1

theorem w939156 {I : w579530 n K} (hI : w831843 L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ w577926 H I, χ (w773315 H I t) ≠ 0)
    {α : Weight K H (w993446 L K)} (hα : α ∈ w577926 H I) (v : w295602 n K) :
    ad L K (w323676 ((coroot α : H) : w993446 L K)) *ᵥ aeval (w277344 H I t) (w580700 (w277344 H I t) 0) v = 0 := by
  refine w798186 H (P := fun v => ad L K (w323676 ((coroot α : H) : w993446 L K)) *ᵥ
      aeval (w277344 H I t) (w580700 (w277344 H I t) 0) v = 0) (by simp)
    (fun a b ha hb => by rw [map_add, Matrix.mulVec_add, ha, hb, add_zero]) ?_ v
  intro χ y hy
  have w446436 : w323676 y ∈ (w277344 H I t).eigenspace (χ (w773315 H I t)) := by
    rw [Module.End.mem_eigenspace_iff, w277344, Matrix.mulVecLin_apply, w721686 H _ hy]
  show ad L K (w323676 ((coroot α : H) : w993446 L K)) *ᵥ aeval (w277344 H I t) (w580700 (w277344 H I t) 0) (w323676 y) = 0
  rw [w683418 w446436]
  by_cases hy0 : w323676 y = 0
  · rw [hy0, smul_zero, Matrix.mulVec_zero]
  have hS := w362643 w446436 hy0
  by_cases w030013 : χ (w773315 H I t) = 0
  · have w859501 : χ (coroot α) = 0 := by
      by_cases w549795 : χ.IsNonZero
      · by_contra h
        exact hreg χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w549795, w998325 hI (w844686 hI hα) h⟩) w030013
      · exact w943051 w549795 _
    rw [Matrix.mulVec_smul, w721686 H _ hy, w859501, zero_smul, smul_zero]
  · rw [w855500 _ (Ne.symm w030013) hS, zero_smul, Matrix.mulVec_zero]

theorem w592229 {I : w579530 n K} (hI : w831843 L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ w577926 H I, χ (w773315 H I t) ≠ 0)
    (v : w295602 n K) (w573381 : v ∈ I) :
    aeval (w277344 H I t) (w580700 (w277344 H I t) 0) v ∈ Submodule.span K
      (((w577926 H I).image fun α => w323676 ((coroot α : H) : w993446 L K)) : Set (w295602 n K)) := by
  set S := Submodule.span K
      (((w577926 H I).image fun α => w323676 ((coroot α : H) : w993446 L K)) : Set (w295602 n K)) with w677583
  have hnorm : ∀ m x : w993446 L K, w323676 m ∈ I → w323676 ⁅m, x⁆ ∈ I := by
    intro m x hm
    have hxn : w323676 x ∈ w831843 L I := by rw [hI]; exact Submodule.mem_top
    simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hxn
    exact hxn _ hm
  let I' : LieIdeal K (w993446 L K) :=
    { toSubmodule := I.comap (w026301 L K)
      lie_mem := fun {x m} hm => by
        show w323676 ⁅x, m⁆ ∈ I
        rw [← lie_skew]
        exact I.neg_mem (hnorm m x hm) }
  have w040659 := lieIdeal_eq_inf_cartan_sup_biSup_rootSpace (H := H) I'
  have hv' : (show w993446 L K from v) ∈ (I'.restr H).toSubmodule := w573381
  rw [w040659, LieSubmodule.sup_toSubmodule] at hv'
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
  rw [LieSubmodule.inf_toSubmodule] at hy
  have w023029 : v = w323676 (y + z) := hyz.symm
  change v = w323676 y + w323676 z at w023029
  rw [w023029, map_add]
  refine add_mem ?_ ?_
  ·
    have hyI : w323676 y ∈ I := (Submodule.mem_inf.mp hy).1
    have w157985 : y ∈ H := (Submodule.mem_inf.mp hy).2
    have w751357 : w277344 H I t (w323676 y) = 0 := by
      have h0 : ⁅(w773315 H I t : H), (⟨y, w157985⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
      have := congrArg (fun w : H => w323676 (w : w993446 L K)) h0
      simp only [LieSubalgebra.coe_bracket] at this
      exact this
    have w446436 : w323676 y ∈ (w277344 H I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact w751357
    rw [w683418 w446436]
    by_cases hy0 : w323676 y = 0
    · rw [hy0, smul_zero]; exact zero_mem _
    rw [w625124 _ (w362643 w446436 hy0), one_smul]
    exact w305716 hI ⟨y, w157985⟩ hyI
  ·
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (w277344 H I t) (w580700 (w277344 H I t) 0) (w323676 z) ∈ S)
      hz (fun α z hz => ?_) (by rw [w691757, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (w277344 H I t) (w580700 (w277344 H I t) 0) (w323676 a + w323676 b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (w277344 H I t) (w580700 (w277344 H I t) 0) (w323676 z) ∈ S)
      hz (fun hle z hz => ?_) (by rw [w691757, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (w277344 H I t) (w580700 (w277344 H I t) 0) (w323676 a + w323676 b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    have w989088 : α.val ∈ w577926 H I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, LieSubalgebra.isNonZero_coe_root α, fun y hy => hle hy⟩
    have w446436 : w323676 z ∈ (w277344 H I t).eigenspace (α.val (w773315 H I t)) := by
      rw [Module.End.mem_eigenspace_iff, w277344, Matrix.mulVecLin_apply, w721686 H _ hz]
    rw [w683418 w446436]
    by_cases w333658 : w323676 z = 0
    · rw [w333658, smul_zero]; exact zero_mem _
    rw [w855500 _ (Ne.symm (hreg _ w989088)) (w362643 w446436 w333658), zero_smul]
    exact zero_mem _
theorem w031189 : w077090 := by
  intro n L K _ _ _ I w557215 hI
  haveI := w588417 L K w557215
  obtain ⟨x0, hx0⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := K) (L := w993446 L K)
  haveI : (LieSubalgebra.engel K x0).IsCartanSubalgebra := hx0
  have w504272 : w831843 L I = ⊤ := hI.1.2
  obtain ⟨t, ht⟩ := w569950 (LieSubalgebra.engel K x0) I
  have hreg : ∀ χ ∈ w577926 (LieSubalgebra.engel K x0) I, χ (w773315 (LieSubalgebra.engel K x0) I t) ≠ 0 :=
    fun χ hχ => by rw [w401711]; exact_mod_cast ht χ hχ
  have w347743 := w715716 (LieSubalgebra.engel K x0) _ fun χ => ⟨_, w401711 (LieSubalgebra.engel K x0) I t χ⟩
  have hP0 : ∀ b, w059037 L K (w323676 ((w773315 (LieSubalgebra.engel K x0) I t : LieSubalgebra.engel K x0) : w993446 L K)) b = 0 →
      aeval (w277344 (LieSubalgebra.engel K x0) I t) (w580700 (w277344 (LieSubalgebra.engel K x0) I t) 0) b = b := by
    intro b hb
    have hbe : b ∈ (w277344 (LieSubalgebra.engel K x0) I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact hb
    rw [w683418 hbe]
    by_cases h0 : b = 0
    · simp [h0]
    rw [w625124 _ (w362643 hbe h0), one_smul]
  refine ⟨_, w433750 w504272 t, w347743, (w577926 (LieSubalgebra.engel K x0) I).image fun α =>
    w323676 ((LieAlgebra.IsKilling.coroot α : LieSubalgebra.engel K x0) : w993446 L K), ?_, ?_⟩
  · intro a ha
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨w844686 w504272 hα, w715716 _ _ fun χ => ⟨_, w858184 _ α χ⟩, fun b hb => ?_⟩
    rw [← hP0 b hb]
    exact w939156 w504272 t hreg hα b
  · intro b hb w751357
    rw [← hP0 b w751357]
    exact w592229 w504272 t hreg b hb
end w561128

end w581521.E7
