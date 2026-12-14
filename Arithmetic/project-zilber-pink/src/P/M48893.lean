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

theorem w487094 (x y : w295602 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem w503101 (c : K) (x : w295602 n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem w307493 : ad L K (0 : w295602 n K) = 0 := by simp [ad]

theorem w895451 (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem w923526 (x y : w295602 n K) (k : Fin n) :
    w059037 L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [w059037, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem w735836 (x y : w295602 n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem w913429 (c : K) (M : w427199 n K) (v : w295602 n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem w321354 (x y : w295602 n K) :
    ad L K (w059037 L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (w059037 L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, w923526, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := w735836 L x y
  have w694113 : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [w735836, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, w694113, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, w895451]

theorem w834725 (x y v : w295602 n K) :
    ad L K x *ᵥ w059037 L K y v = w059037 L K (ad L K x *ᵥ y) v + w059037 L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (w321354 L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [w059037] at h ⊢
  rw [h]; abel

theorem w287767 (x y v : w295602 n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (w573381 : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ w059037 L K y v = (a + b) • w059037 L K y v := by
  rw [w834725, hy, w573381]
  simp only [w059037, w503101, w913429, Matrix.mulVec_smul, add_smul]

theorem w432794 (y y' v : w295602 n K) : w059037 L K (y + y') v = w059037 L K y v + w059037 L K y' v := by
  simp [w059037, w487094, Matrix.add_mulVec]

theorem w128709 (y v v' : w295602 n K) : w059037 L K y (v + v') = w059037 L K y v + w059037 L K y v' := by
  simp [w059037, Matrix.mulVec_add]

theorem w444619 (c : K) (y v : w295602 n K) : w059037 L K (c • y) v = c • w059037 L K y v := by
  simp [w059037, w503101, w913429]

theorem w140697 (c : K) (y v : w295602 n K) : w059037 L K y (c • v) = c • w059037 L K y v := by
  simp [w059037, Matrix.mulVec_smul]

theorem w858760 (v : w295602 n K) : w059037 L K 0 v = 0 := by simp [w059037, w307493]
theorem w942566 (v : w295602 n K) : w059037 L K v 0 = 0 := by simp [w059037]

theorem w031382 (y y' v : w295602 n K) : w059037 L K (y - y') v = w059037 L K y v - w059037 L K y' v := by
  have := w432794 L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem w456330 (y v v' : w295602 n K) : w059037 L K y (v - v') = w059037 L K y v - w059037 L K y v' := by
  simp [w059037, Matrix.mulVec_sub]

theorem w379839 (c c' b : w295602 n K) :
    w059037 L K (w059037 L K c c') b = w059037 L K c (w059037 L K c' b) - w059037 L K c' (w059037 L K c b) := by
  have h := w321354 L c c'
  simp only [w059037] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end w713451

section w652157
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem w076665 {f : Module.End K V} {μ : K} {v : V} (w573381 : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨w573381, h0⟩)

theorem w326735 [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (w573381 : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨w573381, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem w338176 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (w081924 : ∀ a b, P a → P b → P (a + b)) (w022294 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) w022294 h0 w081924
end w652157

theorem w765461 {n : ℕ} {K : Type} [Field K] (M : w427199 n K) (p : K[X]) (v : w295602 n K) :
    aeval M p *ᵥ v = aeval M.mulVecLin p v := by
  have h : (Matrix.toLinAlgEquiv' M : Module.End K (w295602 n K)) = M.mulVecLin :=
    LinearMap.ext fun w => by rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply]
  rw [← h, Polynomial.aeval_algHom_apply, Matrix.toLinAlgEquiv'_apply]


section w436476
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def w811670 (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def w410522 (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (w811670 f) id μ

theorem w718292 (f : Module.End K V) {μ : K} (hμ : μ ∈ w811670 f) : (w410522 f μ).eval μ = 1 := by
  show (Lagrange.basis (w811670 f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := w811670 f) (Set.injOn_id _) hμ

theorem w102801 (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ w811670 f) :
    (w410522 f μ).eval ν = 0 := by
  show (Lagrange.basis (w811670 f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := w811670 f) h hν

theorem w460552 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ w811670 f, aeval f (w410522 f μ) v := by
  refine w338176 hD (P := fun v => v = ∑ μ ∈ w811670 f, aeval f (w410522 f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [w076665 hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ w811670 f := w326735 hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [w102801 f hμ hν, zero_smul])
      (fun h => absurd hν h), w718292 f hν, one_smul]

theorem w878342 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (w410522 f μ) v ∈ f.eigenspace μ := by
  refine w338176 hD (P := fun v => aeval f (w410522 f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [w076665 hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [w102801 f hμν (w326735 hw h0), zero_smul]; exact zero_mem _

theorem w164814 {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem w355732 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ w811670 f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (w410522 f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [w460552 hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (w878342 hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end w436476

theorem w892443 (i : ℤ) : (1 / 2 : ℚ) ≠ i := by
  intro h
  have h2 : ((1 : ℤ) : ℚ) = ((2 * i : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

theorem w997588 {K : Type} [Field K] [CharZero K] (μ : K) (hμ : ∀ i : ℤ, μ ≠ i) :
    ∃ φ : K →ₗ[ℚ] ℚ, φ 1 = 1 ∧ ∀ i : ℤ, φ μ ≠ i := by
  obtain ⟨w425015, w254759⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  by_cases hq : ∃ q : ℚ, (q : K) = μ
  · obtain ⟨q, rfl⟩ := hq
    refine ⟨w425015, w254759, fun i hi => ?_⟩
    have w125346 : w425015 (q : K) = q := by
      rw [← Rat.smul_one_eq_cast, map_smul, w254759, smul_eq_mul, mul_one]
    rw [w125346] at hi
    exact hμ i (by rw [hi]; push_cast; rfl)
  · have w217862 : μ ∉ Submodule.span ℚ {(1 : K)} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      exact hq ⟨a, by rw [← ha, Rat.smul_one_eq_cast]⟩
    obtain ⟨ψ, w368977, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem w217862 inferInstance
    have w368949 : ψ 1 = 0 := by
      have : ψ 1 ∈ (Submodule.span ℚ {(1 : K)}).map ψ :=
        Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      rw [hψ] at this; exact (Submodule.mem_bot ℚ).mp this
    refine ⟨w425015 + ((1 / 2 - w425015 μ) / ψ μ) • ψ, ?_, fun i => ?_⟩
    · simp [w254759, w368949]
    · have : (w425015 + ((1 / 2 - w425015 μ) / ψ μ) • ψ) μ = 1 / 2 := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [this]; exact w892443 i

theorem w152078 {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {N : ℕ} (hN : 0 < N) :
    ∃ ζ : K, IsPrimitiveRoot ζ N := by
  haveI : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (cyclotomic N K) (degree_cyclotomic_pos N K hN).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).mp hz⟩

theorem w888727 {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (S : Finset K) :
    0 < ∏ μ ∈ S, (φ μ).den ∧ ∀ μ ∈ S, ((⌊((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ⌋ : ℤ) : ℚ) =
      ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ := by
  refine ⟨Finset.prod_pos fun μ _ => (φ μ).den_pos, fun μ hμ => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun ν => (φ ν).den) hμ
  have : ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ = ((m * (φ μ).num : ℤ) : ℚ) := by
    rw [hm]; push_cast
    rw [mul_comm ((φ μ).den : ℚ) (m : ℚ), mul_assoc, mul_comm ((φ μ).den : ℚ), Rat.mul_den_eq_num]
  rw [this, Int.floor_intCast]

section w226046
attribute [local instance] Classical.propDecidable

theorem w639251 {n : ℕ} {K : Type} [Field K] (M : w427199 n K) (μ : K) (v : w295602 n K) :
    v ∈ Module.End.eigenspace M.mulVecLin μ ↔ M *ᵥ v = μ • v := by
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

theorem w355925 {n : ℕ} {K : Type} [Field K] {A B : w427199 n K} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext_of_mulVec_single fun i => h _

theorem w951803 : w128163 := by
  intro n L K _ _ _ I w199563 hI A x hxI hsep hadj hnot
  set M := ad L K x with hM
  set f : Module.End K (w295602 n K) := M.mulVecLin with hf
  have hsA : Module.End.IsSemisimple (A.mulVecLin : Module.End K (w295602 n K)) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
      (LinearMap.ext fun v => by rw [← w765461, minpoly.aeval]; simp)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hadj
  obtain ⟨q, w190203⟩ := hadj
  have hq : aeval A q = M := w190203
  have hfq : f = aeval A.mulVecLin q :=
    LinearMap.ext fun v => by rw [← w765461, hq, hf, Matrix.mulVecLin_apply]
  have hD : ⨆ μ, f.eigenspace μ = ⊤ := by
    rw [hfq]; exact (hsA.aeval q).iSup_eigenspace_eq_top
  have hIf : ∀ w ∈ I, f w ∈ I := by
    intro w hw
    have hw' : w ∈ w831843 L I := by rw [hI.1.2]; exact Submodule.mem_top
    simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap] at hw'
    exact hw' x hxI
  obtain ⟨w, hwI, w554415⟩ := SetLike.not_le_iff_exists.mp hnot
  have w972973 : w ∉ ⨆ i : ℤ, f.eigenspace (i : K) := w554415
  obtain ⟨w702372, w427329, w802420, hw0⟩ := w355732 hD w972973
  set w579066 := aeval f (w410522 f w702372) w with w747560
  have w705429 : w579066 ∈ I := w164814 I hIf _ w hwI
  have w998132 : w579066 ∈ f.eigenspace w702372 := w878342 hD w702372 w
  obtain ⟨φ, hφ1, w837136⟩ := w997588 w702372 w802420
  obtain ⟨w128625, hNe⟩ := w888727 φ (w811670 f)
  set N := ∏ μ ∈ w811670 f, (φ μ).den with hN
  obtain ⟨ζ, hζ⟩ := w152078 (K := K) w128625
  have w396909 : ζ ≠ 0 := hζ.ne_zero w128625.ne'
  let e : K → ℤ := fun μ => ⌊(N : ℚ) * φ μ⌋
  let c : K → K := fun μ => ζ ^ (e μ)
  have he : ∀ μ ∈ w811670 f, ((e μ : ℤ) : ℚ) = N * φ μ := hNe
  have w374281 : ∀ μ ν, μ ∈ w811670 f → ν ∈ w811670 f → μ + ν ∈ w811670 f → c (μ + ν) = c μ * c ν := by
    intro μ ν hμ hν hμν
    have : e (μ + ν) = e μ + e ν := by
      have h1 := he _ hμν; have h2 := he _ hμ; have h3 := he _ hν
      rw [map_add, mul_add, ← h2, ← h3] at h1
      exact_mod_cast h1
    simp only [c, this, zpow_add₀ w396909]
  have w872304 : ∀ μ ∈ w811670 f, c μ ^ N = 1 := by
    intro μ _
    simp only [c]
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have w571522 : ∀ i : ℤ, ((i : K)) ∈ w811670 f → c i = 1 := by
    intro i hi
    have w096076 : φ (i : K) = i := by
      have : (i : K) = (i : ℚ) • (1 : K) := by rw [Rat.smul_one_eq_cast, Rat.cast_intCast]
      rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
    have : e i = N * i := by
      have h1 := he _ hi
      rw [w096076] at h1
      exact_mod_cast h1
    simp only [c, this]
    rw [_root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have w745877 : c w702372 ≠ 1 := by
    intro h1
    rw [hζ.zpow_eq_one_iff_dvd] at h1
    obtain ⟨k, hk⟩ := h1
    apply w837136 k
    have h2 := he _ w427329
    rw [hk] at h2
    push_cast at h2
    have w595136 : (N : ℚ) ≠ 0 := by exact_mod_cast w128625.ne'
    exact (mul_left_cancel₀ w595136 h2).symm
  let p : K[X] := ∑ μ ∈ w811670 f, Polynomial.C (c μ) * w410522 f μ
  have hp : ∀ μ ∈ w811670 f, p.eval μ = c μ := by
    intro μ hμ
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by rw [w102801 f hν hμ, mul_zero])
      (fun h => absurd hμ h), w718292 f hμ, mul_one]
  set T : w427199 n K := aeval M p with hT
  have w933533 : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = p.eval μ • v := by
    intro μ v w573381
    rw [hT, w765461]; exact w076665 w573381 p
  have w665134 : T ^ N = 1 := by
    refine w355925 fun v => ?_
    rw [Matrix.one_mulVec]
    refine w338176 hD (P := fun v => T ^ N *ᵥ v = v) (by simp) (fun a b ha hb => by
      rw [Matrix.mulVec_add, ha, hb]) (fun μ v w573381 => ?_) v
    rw [hT, ← map_pow, w765461, w076665 w573381, Polynomial.eval_pow]
    by_cases h0 : v = 0
    · simp [h0]
    rw [hp μ (w326735 w573381 h0), w872304 μ (w326735 w573381 h0), one_smul]
  have w425619 : ∀ y v, T *ᵥ w059037 L K y v = w059037 L K (T *ᵥ y) (T *ᵥ v) := by
    intro y
    refine w338176 hD (P := fun y => ∀ v, T *ᵥ w059037 L K y v = w059037 L K (T *ᵥ y) (T *ᵥ v))
      (fun v => by simp [w858760]) (fun a b ha hb v => by
        rw [w432794, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, w432794]) ?_ y
    intro μ y hy v
    refine w338176 hD (P := fun v => T *ᵥ w059037 L K y v = w059037 L K (T *ᵥ y) (T *ᵥ v))
      (by simp [w942566]) (fun a b ha hb => by
        rw [w128709, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, w128709]) ?_ v
    intro ν v w573381
    have w751357 : w059037 L K y v ∈ f.eigenspace (μ + ν) := by
      rw [w639251] at hy w573381 ⊢
      exact w287767 L x y v μ ν hy w573381
    rw [w933533 _ _ w751357, w933533 _ _ hy, w933533 _ _ w573381, w444619, w140697, smul_smul]
    by_cases w055743 : w059037 L K y v = 0
    · simp [w055743]
    have hy0 : y ≠ 0 := fun h => w055743 (by rw [h, w858760])
    have w961853 : v ≠ 0 := fun h => w055743 (by rw [h, w942566])
    have hμ := w326735 hy hy0
    have hν := w326735 w573381 w961853
    have hμν := w326735 w751357 w055743
    rw [hp _ hμ, hp _ hν, hp _ hμν, w374281 μ ν hμ hν hμν, mul_comm]
  have w935882 : IsUnit T := IsUnit.of_pow_eq_one w665134 w128625.ne'
  have w803736 : v298013 L T := by
    refine ⟨w935882, fun y => w355925 fun v => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact w425619 y v
  have hsplit : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = v ∨ ∃ u, v = T *ᵥ u - u := by
    intro μ v w573381
    by_cases h1 : p.eval μ = 1
    · left; rw [w933533 _ _ w573381, h1, one_smul]
    · right
      refine ⟨(p.eval μ - 1)⁻¹ • v, ?_⟩
      rw [Matrix.mulVec_smul, w933533 _ _ w573381, smul_smul, ← sub_smul]
      have : p.eval μ - 1 ≠ 0 := sub_ne_zero.mpr h1
      rw [show (p.eval μ - 1)⁻¹ * p.eval μ - (p.eval μ - 1)⁻¹ = (p.eval μ - 1)⁻¹ * (p.eval μ - 1) by ring,
        inv_mul_cancel₀ this, one_smul]
  refine ⟨T, Polynomial.aeval_mem_adjoin_singleton K M, w803736, isOfFinOrder_iff_pow_eq_one.mpr ⟨N, w128625, w665134⟩, ?_, ?_⟩
  · intro v w573381
    refine Submodule.iSup_induction _ (motive := fun v => T *ᵥ v = v) w573381 (fun i v w573381 => ?_) (by simp)
      (fun a b ha hb => by rw [Matrix.mulVec_add, ha, hb])
    have hv' : v ∈ f.eigenspace (i : K) := w573381
    rw [w933533 _ _ hv']
    by_cases h0 : v = 0
    · simp [h0]
    have hi := w326735 hv' h0
    rw [hp _ hi, w571522 i hi, one_smul]
  · intro 𝔫 hsub hm
    let J : w579530 n K := sInf {V : w579530 n K | Lie.Sub L V ∧ ∀ v, T *ᵥ v - v ∈ V}
    have w108903 : J ≤ 𝔫 := sInf_le ⟨hsub, hm⟩
    have w812727 : ∀ v, T *ᵥ v - v ∈ J := fun v => Submodule.mem_sInf.mpr fun V hV => hV.2 v
    have w023720 : Lie.Sub L J := by
      intro a ha b hb
      exact Submodule.mem_sInf.mpr fun V hV => hV.1 a (Submodule.mem_sInf.mp ha V hV) b (Submodule.mem_sInf.mp hb V hV)
    have hfix : ∀ b, T *ᵥ b = b → ∀ c' ∈ J, w059037 L K c' b ∈ J := by
      intro b hb
      let w914706 : w295602 n K →ₗ[K] w295602 n K :=
        { toFun := fun c' => w059037 L K c' b
          map_add' := fun _ _ => w432794 L _ _ _
          map_smul' := fun _ _ => w444619 L _ _ _ }
      let w219439 : w579530 n K := J ⊓ J.comap w914706
      have w285842 : J ≤ w219439 := by
        refine sInf_le ⟨?_, fun v => ⟨w812727 v, ?_⟩⟩
        · rintro a ⟨haJ, w239411⟩ a' ⟨w156298, w528091⟩
          refine ⟨w023720 a haJ a' w156298, ?_⟩
          show w059037 L K (w059037 L K a a') b ∈ J
          rw [w379839]
          exact sub_mem (w023720 a haJ _ w528091) (w023720 a' w156298 _ w239411)
        · show w059037 L K (T *ᵥ v - v) b ∈ J
          rw [w031382, ← hb, ← w425619, hb]
          exact w812727 _
      exact fun c' hc' => (w285842 hc').2
    have w264725 : ∀ z c', c' ∈ J → w059037 L K c' z ∈ J := by
      intro z
      refine w338176 hD (P := fun z => ∀ c', c' ∈ J → w059037 L K c' z ∈ J)
        (fun c' _ => by rw [w942566]; exact zero_mem _)
        (fun a b ha hb c' hc' => by rw [w128709]; exact add_mem (ha c' hc') (hb c' hc')) ?_ z
      intro μ z hz c' hc'
      rcases hsplit μ z hz with h | ⟨u, rfl⟩
      · exact hfix z h c' hc'
      · exact w023720 c' hc' _ (w812727 u)
    have w456192 : w831843 L (J ⊓ I) = ⊤ := by
      refine eq_top_iff.mpr fun z _ => ?_
      simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro c' hc'
      refine ⟨w264725 z c' hc'.1, ?_⟩
      have hz : z ∈ w831843 L I := by rw [hI.1.2]; exact Submodule.mem_top
      simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hz
      exact hz c' hc'.2
    have w713276 : J ⊓ I ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨w579066, ⟨?_, w705429⟩, hw0⟩
      rcases hsplit w702372 w579066 w998132 with h | ⟨u, hu⟩
      · exfalso
        rw [w933533 _ _ w998132, hp _ w427329] at h
        have : (c w702372 - 1) • w579066 = 0 := by rw [sub_smul, h, one_smul, sub_self]
        exact hw0 ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr w745877))
      · rw [hu]; exact w812727 u
    exact le_trans (hI.2 ⟨w713276, w456192⟩ inf_le_right) (le_trans inf_le_left w108903)
end w226046

end w581521.E7
