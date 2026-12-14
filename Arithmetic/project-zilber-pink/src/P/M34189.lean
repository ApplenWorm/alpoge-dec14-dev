import Mathlib
import P.M55511

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix w581521.L LieModule LieAlgebra

section w052580
variable {n : ℕ} (L : w148367 n)

def w769309 (_L : w148367 n) : Type := Fin n → ℂ
instance w769309.w517436 : AddCommGroup (w769309 L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance w769309.v144078 : Module ℂ (w769309 L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance w769309.v460242 : FiniteDimensional ℂ (w769309 L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def w769309.v : w769309 L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance w769309.w797567 : LieRing (w769309 L) :=
  { w769309.w517436 L with
    bracket := fun x y => (w769309.v L).symm (ad L ℂ (w769309.v L x) *ᵥ w769309.v L y)
    add_lie := fun x y z => by
      apply (w769309.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, w512220, add_mulVec]
    lie_add := fun x y z => by
      apply (w769309.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (w769309.v L).injective
      simp only [map_zero, w567354]
    leibniz_lie := fun x y z => by
      apply (w769309.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact v511422 (L := L) _ _ _ }
instance w769309.la : LieAlgebra ℂ (w769309 L) :=
  { w769309.v144078 L with
    lie_smul := fun c x y => by
      apply (w769309.v L).injective
      show w769309.v L ((w769309.v L).symm (ad L ℂ (w769309.v L x) *ᵥ w769309.v L (c • y))) =
        w769309.v L (c • (w769309.v L).symm (ad L ℂ (w769309.v L x) *ᵥ w769309.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem w769309.w059037 (x y : w769309 L) : w769309.v L ⁅x, y⁆ = ad L ℂ (w769309.v L x) *ᵥ w769309.v L y :=
  LinearEquiv.apply_symm_apply _ _

theorem w769309.v027078 (x y : w769309 L) : killingForm ℂ (w769309 L) x y = w769309.v L x ⬝ᵥ w825663 L ℂ *ᵥ w769309.v L y := by
  rw [killingForm_apply_apply, w891079]
  have h : (LieAlgebra.ad ℂ (w769309 L) x ∘ₗ LieAlgebra.ad ℂ (w769309 L) y) =
      (w769309.v L).symm.conj (Matrix.toLin' (ad L ℂ (w769309.v L x) * ad L ℂ (w769309.v L y))) := by
    apply LinearMap.ext; intro w
    apply (w769309.v L).injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm, Matrix.toLin'_apply, w769309.w059037, mulVec_mulVec]
  rw [h, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

theorem w769309.v935165 (hk : (w825663 L ℂ).det ≠ 0) : LieAlgebra.IsKilling ℂ (w769309 L) := by
  refine ⟨?_⟩
  ext x
  rw [LieIdeal.mem_killingCompl]
  constructor
  · intro h
    have h1 : w825663 L ℂ *ᵥ w769309.v L x = 0 := by
      funext i
      have := h ((w769309.v L).symm (Pi.single i 1)) (LieSubmodule.mem_top _)
      rw [w769309.v027078, LinearEquiv.apply_symm_apply] at this
      simpa [dotProduct, Pi.single_apply] using this
    have hu : IsUnit (w825663 L ℂ).det := isUnit_iff_ne_zero.2 hk
    have : w769309.v L x = 0 := by
      have e : (w825663 L ℂ)⁻¹ *ᵥ (w825663 L ℂ *ᵥ w769309.v L x) = w769309.v L x := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      rw [← e, h1, mulVec_zero]
    refine (LieSubmodule.mem_bot x).2 ?_
    exact (w769309.v L).injective (this.trans (map_zero _).symm)
  · intro h y _
    rw [(LieSubmodule.mem_bot x).1 h, map_zero]

end w052580

section Decomp
variable {n : ℕ} (L : w148367 n)

structure w083028 (T : Submodule ℂ (Fin n → ℂ)) (m : ℕ) (z : Fin m → Fin n → ℂ) (α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ) : Prop where
  w085426 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0
  w481399 : ∀ y, (∀ s ∈ T, ad L ℂ s *ᵥ y = 0) → y ∈ T
  w648953 : ∀ s ∈ T, ∀ i, ad L ℂ s *ᵥ z i = α i s • z i
  w395834 : ∀ y, ∃ c : Fin m → ℂ, y - ∑ i, c i • z i ∈ T
  ind : ∀ c : Fin m → ℂ, ∑ i, c i • z i ∈ T → c = 0

variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem w879198.v719382 (i : Fin m) (a : ℂ) (w : Fin m → Fin n → ℂ) :
    ∑ k, (Pi.single i a : Fin m → ℂ) k • w k = a • w i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem w083028.w502878 (hd : w083028 L T m z α) (i : Fin m) (a : ℂ) (h : a • z i ∈ T) : a = 0 := by
  have := congrFun (hd.ind (Pi.single i a) (by rwa [w879198.v719382])) i
  simpa using this

theorem w083028.w524362 (hd : w083028 L T m z α) {i j : Fin m} (hij : i ≠ j) (a b : ℂ) (h : a • z i + b • z j ∈ T) :
    a = 0 ∧ b = 0 := by
  have e := hd.ind (Pi.single i a + Pi.single j b) (by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, w879198.v719382]; exact h)
  have e1 := congrFun e i
  have e2 := congrFun e j
  simp [hij, Ne.symm hij] at e1 e2
  exact ⟨e1, e2⟩

theorem w083028.w096560 (hd : w083028 L T m z α) (i : Fin m) : z i ≠ 0 := by
  intro h0
  have := hd.w502878 i 1 (by rw [one_smul, h0]; exact T.zero_mem)
  exact one_ne_zero this

theorem w083028.nz (hd : w083028 L T m z α) (i : Fin m) : ∃ s ∈ T, α i s ≠ 0 := by
  by_contra hc
  push Not at hc
  have hz : z i ∈ T := hd.w481399 _ fun s hs => by rw [hd.w648953 s hs i, hc s hs, zero_smul]
  exact one_ne_zero (hd.w502878 i 1 (by rwa [one_smul]))

def w443953 (w085426 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : LieSubalgebra ℂ (w769309 L) :=
  { T.comap (w769309.v L).toLinearMap with
    lie_mem' := fun {a b} ha hb => by
      show w769309.v L ⁅a, b⁆ ∈ T
      rw [w769309.w059037, w085426 (w769309.v L a) ha (w769309.v L b) hb]; exact T.zero_mem }

theorem w443953.v509008 (w085426 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) (a : w769309 L) :
    a ∈ w443953 (L := L) w085426 ↔ w769309.v L a ∈ T := Iff.rfl

instance w443953.w659745 (w085426 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : IsLieAbelian (w443953 (L := L) w085426) :=
  ⟨fun a b => by
    apply Subtype.ext
    apply (w769309.v L).injective
    rw [LieSubalgebra.coe_bracket, w769309.w059037, w085426 (w769309.v L a) a.2 (w769309.v L b) b.2]
    simp⟩

theorem w083028.w506135 (hd : w083028 L T m z α) : (w443953 hd.w085426).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  obtain ⟨c, hc⟩ := hd.w395834 (w769309.v L x)
  have key : ∀ i, ∀ s ∈ T, c i * α i s = 0 := by
    intro i s hs
    have h1 := hx ((w769309.v L).symm s) (by rw [w443953.v509008, LinearEquiv.apply_symm_apply]; exact hs)
    rw [w443953.v509008, w769309.w059037, LinearEquiv.apply_symm_apply, w605519] at h1
    have h2 : ad L ℂ s *ᵥ w769309.v L x ∈ T := by simpa using T.neg_mem h1
    have h3 : ad L ℂ s *ᵥ w769309.v L x = ∑ i, (c i * α i s) • z i := by
      have : w769309.v L x = (w769309.v L x - ∑ i, c i • z i) + ∑ i, c i • z i := by abel
      rw [this, mulVec_add, hd.w085426 _ hs _ hc, zero_add, mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_smul, hd.w648953 s hs i, smul_smul]
    rw [h3] at h2
    exact congrFun (hd.ind _ h2) i
  have c0 : c = 0 := by
    funext i
    obtain ⟨s, hs, w713276⟩ := hd.nz i
    exact (mul_eq_zero.1 (key i s hs)).resolve_right w713276
  rw [w443953.v509008]
  simpa [c0] using hc

theorem w083028.v509008 (hd : w083028 L T m z α) (χ : w443953 hd.w085426 → ℂ) (i : Fin m) (hχ : ∀ h, χ h = α i (w769309.v L h)) :
    (w769309.v L).symm (z i) ∈ genWeightSpace (w769309 L) χ := by
  rw [mem_genWeightSpace]
  intro h
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply, hχ]
  apply (w769309.v L).injective
  rw [map_sub, map_smul, LieSubalgebra.coe_bracket_of_module, w769309.w059037, LinearEquiv.apply_symm_apply, map_zero,
    hd.w648953 (w769309.v L h) h.2 i, sub_self]

def w083028.v204373 (hd : w083028 L T m z α) (i : Fin m) : Weight ℂ (w443953 hd.w085426) (w769309 L) where
  toFun h := α i (w769309.v L h)
  genWeightSpace_ne_bot' := by
    intro h0
    have h1 := hd.v509008 _ i fun _ => rfl
    rw [h0, LieSubmodule.mem_bot] at h1
    apply hd.w096560 i
    simpa using congrArg (w769309.v L) h1

theorem w083028.w529462 (hd : w083028 L T m z α) (i : Fin m) (h : w443953 hd.w085426) : hd.v204373 i h = α i (w769309.v L h) := rfl

theorem w083028.w719280 (hd : w083028 L T m z α) (i : Fin m) : (hd.v204373 i).IsNonZero := by
  intro h0
  obtain ⟨s, hs, w713276⟩ := hd.nz i
  have := congrFun h0 ⟨(w769309.v L).symm s, by rw [w443953.v509008, LinearEquiv.apply_symm_apply]; exact hs⟩
  apply w713276
  simpa [w083028.w529462] using this

end Decomp

section Roots
open LieAlgebra.IsKilling

theorem w879198.w659556 {K w435135 : Type} [Field K] [CharZero K] [LieRing w435135] [LieAlgebra K w435135] [LieAlgebra.IsKilling K w435135]
    [FiniteDimensional K w435135] {H : LieSubalgebra K w435135} [H.IsCartanSubalgebra] [IsTriangularizable K H w435135]
    (α β : Weight K H w435135) (hα : α.IsNonZero) : chainLength α β + 1 ≤ Module.finrank K w435135 := by
  classical
  let f : Finset.Icc (-(chainBotCoeff α β : ℤ)) (chainTopCoeff α β) → (H → K) := fun k => (k : ℤ) • (α : H → K) + β
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨h, hh⟩ : ∃ h, α h ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hα (funext hc)
    have := congrFun hab h
    simp only [f, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, add_left_inj] at this
    have e : ((a : ℤ) : K) = (b : ℤ) := mul_right_cancel₀ hh this
    exact Subtype.ext (by exact_mod_cast e)
  have hind : iSupIndep fun k => ((genWeightSpace w435135 (f k) : LieSubmodule K H w435135) : Submodule K w435135) :=
    (LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace (R := K) (L := H) (M := w435135))).comp hf
  have w713276 : ∀ k, ((genWeightSpace w435135 (f k) : LieSubmodule K H w435135) : Submodule K w435135) ≠ ⊥ := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    have := (rootSpace_zsmul_add_ne_bot_iff α β hα k).2 ⟨hk.2, by omega⟩
    rwa [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at this
  have h1 := hind.subtype_ne_bot_le_finrank
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv w713276), Fintype.card_coe, Int.card_Icc] at h1
  rw [← chainTopCoeff_add_chainBotCoeff]
  omega

variable {n : ℕ} {L : w148367 n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem w083028.inj (hd : w083028 L T m z α) (hk : (w825663 L ℂ).det ≠ 0) (i j : Fin m) (h : ∀ s ∈ T, α i s = α j s) :
    i = j := by
  haveI := w769309.v935165 L hk
  haveI := hd.w506135
  by_contra hij
  have h1 := finrank_rootSpace_eq_one (hd.v204373 i) (hd.w719280 i)
  have hi : (w769309.v L).symm (z i) ∈ rootSpace (w443953 hd.w085426) (hd.v204373 i) := hd.v509008 _ i fun _ => rfl
  have hj : (w769309.v L).symm (z j) ∈ rootSpace (w443953 hd.w085426) (hd.v204373 i) :=
    hd.v509008 _ j fun x => by rw [w083028.w529462]; exact h _ x.2
  have w802658 : (⟨_, hi⟩ : rootSpace (w443953 hd.w085426) (hd.v204373 i)) ≠ 0 := by
    intro h0
    apply hd.w096560 i
    have := congrArg (fun x : rootSpace (w443953 hd.w085426) (hd.v204373 i) => w769309.v L (x : w769309 L)) h0
    simpa using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ w802658).1 h1 ⟨_, hj⟩
  have e := congrArg (fun x : rootSpace (w443953 hd.w085426) (hd.v204373 i) => w769309.v L (x : w769309 L)) hc
  simp only [LieSubmodule.coe_smul, map_smul, LinearEquiv.apply_symm_apply] at e
  have := hd.w524362 hij c (-1) (by rw [e, neg_one_smul, add_neg_cancel]; exact T.zero_mem)
  exact one_ne_zero (neg_eq_zero.1 this.2)

theorem w083028.w890122 (hd : w083028 L T m z α) (hk : (w825663 L ℂ).det ≠ 0) (i j : Fin m)
    (hneg : ∀ s ∈ T, α j s = -α i s) (hkf : z i ⬝ᵥ w825663 L ℂ *ᵥ z j ≠ 0) :
    α i (ad L ℂ (z i) *ᵥ z j) ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * α k (ad L ℂ (z i) *ᵥ z j) = a * α i (ad L ℂ (z i) *ᵥ z j) ∧
      |a| ≤ n := by
  haveI := w769309.v935165 L hk
  haveI := hd.w506135
  set H := w443953 hd.w085426
  have he : (w769309.v L).symm (z i) ∈ rootSpace H (hd.v204373 i) := hd.v509008 _ i fun _ => rfl
  have hf : (w769309.v L).symm (z j) ∈ rootSpace H (-(hd.v204373 i)) :=
    hd.v509008 _ j fun x => by rw [Pi.neg_apply, w083028.w529462]; exact (hneg _ x.2).symm
  have hl := lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf
  obtain ⟨t, ht⟩ : ∃ t : H, t = (cartanEquivDual H).symm (hd.v204373 i) := ⟨_, rfl⟩
  rw [← ht] at hl
  have hc : ad L ℂ (z i) *ᵥ z j = (z i ⬝ᵥ w825663 L ℂ *ᵥ z j) • w769309.v L (t : w769309 L) := by
    have := congrArg (w769309.v L) hl
    rwa [w769309.w059037, map_smul, w769309.v027078, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
  have hti : hd.v204373 i t ≠ 0 := by rw [ht]; exact root_apply_cartanEquivDual_symm_ne_zero (hd.w719280 i)
  have w107972 : ∀ k, α k (ad L ℂ (z i) *ᵥ z j) = (z i ⬝ᵥ w825663 L ℂ *ᵥ z j) * hd.v204373 k t := by
    intro k; rw [hc, map_smul, smul_eq_mul, w083028.w529462]
  refine ⟨by rw [w107972]; exact mul_ne_zero hkf hti, fun k => ?_⟩
  refine ⟨(chainLength (hd.v204373 i) (hd.v204373 k) : ℤ) - 2 * chainTopCoeff (hd.v204373 i) (hd.v204373 k), ?_, ?_⟩
  · have w734129 := apply_coroot_eq_cast' (hd.v204373 i) (hd.v204373 k)
    have w784771 : (hd.v204373 k) (coroot (hd.v204373 i)) = 2 * (hd.v204373 i t)⁻¹ * hd.v204373 k t := by
      have hcd : coroot (hd.v204373 i) = 2 • ((hd.v204373 i) t)⁻¹ • t := by rw [ht]; rfl
      have e1 : (hd.v204373 k) (coroot (hd.v204373 i)) = Weight.toLinear ℂ H (w769309 L) (hd.v204373 k) (coroot (hd.v204373 i)) := rfl
      have e2 : (hd.v204373 k) t = Weight.toLinear ℂ H (w769309 L) (hd.v204373 k) t := rfl
      rw [e1, e2, hcd, map_nsmul, map_smul, smul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    rw [w107972, w107972, ← w734129, w784771]
    field_simp
  · have h1 := w879198.w659556 (hd.v204373 i) (hd.v204373 k) (hd.w719280 i)
    have h2 := chainTopCoeff_le_chainLength (hd.v204373 i) (hd.v204373 k)
    have h3 : Module.finrank ℂ (w769309 L) = n := by
      show Module.finrank ℂ (Fin n → ℂ) = n
      simp
    rw [h3] at h1
    rw [abs_le]; constructor <;> omega

end Roots

section w462757
open Polynomial
variable {n : ℕ}

theorem w879198.w521163 (Δ : w427199 n ℂ) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) (k : ℕ) : (Δ ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem w879198.w926841 (Δ : w427199 n ℂ) (p : ℂ[X]) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) :
    aeval Δ p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec,
      w879198.w521163 Δ h, smul_smul]

def w879198.v424999 (Δ : w427199 n ℂ) (S : Finset ℂ) (l : ℂ) : w427199 n ℂ := aeval Δ (Lagrange.basis S id l)

theorem w879198.w102866 (Δ : w427199 n ℂ) {S : Finset ℂ} (hS : S.Nonempty) : ∑ l ∈ S, w879198.v424999 Δ S l = 1 := by
  simp only [w879198.v424999, ← map_sum]
  rw [Lagrange.sum_basis (Set.injOn_id _) hS, map_one]

theorem w879198.w931152 (Δ : w427199 n ℂ) {S : Finset ℂ} (hn : aeval Δ (Lagrange.nodal S id) = 0) {l : ℂ} (hl : l ∈ S) :
    (Δ - l • 1) * w879198.v424999 Δ S l = 0 := by
  have e1 : Δ - l • 1 = aeval Δ (X - C l) := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have e2 : (X - C l) * Lagrange.basis S id l = C (Lagrange.nodalWeight S id l) * Lagrange.nodal S id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hl, Lagrange.nodal_eq_mul_nodal_erase hl]
    have hx : (X - C l : ℂ[X]) ≠ 0 := X_sub_C_ne_zero l
    simp only [id_eq]
    rw [mul_div_cancel_left₀ _ hx]
    ring
  rw [e1, w879198.v424999, ← map_mul, e2, map_mul, hn, mul_zero]

theorem w879198.w252737 (Δ : w427199 n ℂ) {S : Finset ℂ} {l μ : ℂ} (hl : l ∈ S) (hμ : μ ∈ S) {v : Fin n → ℂ}
    (h : Δ *ᵥ v = μ • v) : w879198.v424999 Δ S l *ᵥ v = if μ = l then v else 0 := by
  rw [w879198.v424999, w879198.w926841 Δ _ h]
  split_ifs with hm
  · subst hm
    have := Lagrange.eval_basis_self (s := S) (v := (id : ℂ → ℂ)) (Set.injOn_id _) hl
    simp only [id_eq] at this
    rw [this, one_smul]
  · have := Lagrange.eval_basis_of_ne (s := S) (v := id) (Ne.symm hm) hμ
    simp only [id] at this
    rw [this, zero_smul]

end w462757

section Delta
open Polynomial
variable {n : ℕ} (δ : w427199 n ℚ)

def w879198.w685942 : w427199 n ℂ := δ.map (Rat.cast : ℚ → ℂ)
def w879198.v657442 : Finset ℂ := ((minpoly ℚ δ).aroots ℂ).toFinset
def w879198.E (l : ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (w879198.w685942 δ - l • 1).mulVecLin

theorem w879198.w191126 {l : ℂ} {v : Fin n → ℂ} : v ∈ w879198.E δ l ↔ w879198.w685942 δ *ᵥ v = l • v := by
  rw [w879198.E, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

theorem w879198.w945358 (p : ℚ[X]) : aeval (w879198.w685942 δ) p = (aeval δ p).map (Rat.cast : ℚ → ℂ) := by
  have h := Polynomial.aeval_algHom_apply ((Algebra.ofId ℚ ℂ).mapMatrix (m := Fin n)) δ p
  have e : ∀ M : w427199 n ℚ, (Algebra.ofId ℚ ℂ).mapMatrix M = M.map (Rat.cast : ℚ → ℂ) := fun M => by
    ext i j; simp
  rw [e, e] at h
  exact h

theorem w879198.int : IsIntegral ℚ δ := IsIntegral.of_finite ℚ δ

theorem w879198.v324197 : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _

theorem w879198.w657904 (hsep : (minpoly ℚ δ).Separable) :
    Lagrange.nodal (w879198.v657442 δ) id = (minpoly ℚ δ).map (algebraMap ℚ ℂ) := by
  classical
  have w295639 := (minpoly.monic (w879198.int δ)).map (algebraMap ℚ ℂ)
  have hcard := splits_iff_card_roots.1 (w879198.v324197 δ)
  have w728137 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq w295639 hcard
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots hsep.map
  rw [Lagrange.nodal_eq, w879198.v657442, aroots_def, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
  simpa using w728137

theorem w879198.w241443 (hsep : (minpoly ℚ δ).Separable) : aeval (w879198.w685942 δ) (Lagrange.nodal (w879198.v657442 δ) id) = 0 := by
  rw [w879198.w657904 δ hsep, aeval_map_algebraMap, w879198.w945358, minpoly.aeval]
  ext i j; simp

theorem w879198.w094216 {l : ℂ} : l ∈ w879198.v657442 δ ↔ aeval l (minpoly ℚ δ) = 0 := by
  rw [w879198.v657442, Multiset.mem_toFinset, mem_aroots]
  exact ⟨fun h => h.2, fun h => ⟨(minpoly.ne_zero (w879198.int δ)), h⟩⟩

theorem w879198.w680342 (hsep : (minpoly ℚ δ).Separable) : (w879198.v657442 δ).card = (minpoly ℚ δ).natDegree := by
  classical
  rw [w879198.v657442, aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
    splits_iff_card_roots.1 (w879198.v324197 δ), natDegree_map]

theorem w879198.w646982 (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) : (w879198.v657442 δ).Nonempty := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← Finset.card_pos, w879198.w680342 δ hsep]
  exact minpoly.natDegree_pos (w879198.int δ)

theorem w879198.w603000 {l : ℂ} (hl : l ∈ w879198.v657442 δ) : ∃ v ≠ 0, w879198.w685942 δ *ᵥ v = l • v := by
  have h1 : aeval l δ.charpoly = 0 := by
    obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
    rw [hq, map_mul, (w879198.w094216 δ).1 hl, zero_mul]
  have h2 : (w879198.w685942 δ).charpoly.eval l = 0 := by
    have e : w879198.w685942 δ = δ.map (Rat.castHom ℂ) := rfl
    have e2 : (Rat.castHom ℂ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [e, Matrix.charpoly_map, eval_map, e2, ← aeval_def]
    exact h1
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h2
  obtain ⟨v, w573381, h⟩ := h2
  refine ⟨v, w573381, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at h
  rw [← h]
  simp [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

theorem w879198.w198786 (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ w879198.v657442 δ) (y : Fin n → ℂ) :
    w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ y ∈ w879198.E δ l := by
  have h := congrArg (· *ᵥ y) (w879198.w931152 (w879198.w685942 δ) (w879198.w241443 δ hsep) hl)
  simp only [← mulVec_mulVec, zero_mulVec] at h
  rw [w879198.E, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact h

theorem w879198.w870169 {l : ℂ} (hl : l ∈ w879198.v657442 δ) {v : Fin n → ℂ} (w573381 : v ∈ w879198.E δ l) :
    w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ v = v := by
  rw [w879198.w252737 _ hl hl ((w879198.w191126 δ).1 w573381), if_pos rfl]

theorem w879198.w679240 {l μ : ℂ} (hl : l ∈ w879198.v657442 δ) (hμ : μ ∈ w879198.v657442 δ) (w713276 : μ ≠ l) {v : Fin n → ℂ}
    (w573381 : v ∈ w879198.E δ μ) : w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ v = 0 := by
  rw [w879198.w252737 _ hl hμ ((w879198.w191126 δ).1 w573381), if_neg w713276]

theorem w879198.w094944 (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ w879198.v657442 δ) :
    (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l).trace = (Module.finrank ℂ (w879198.E δ l) : ℂ) := by
  have hp : LinearMap.IsProj (w879198.E δ l) (Matrix.toLin' (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l)) :=
    ⟨fun y => by rw [Matrix.toLin'_apply]; exact w879198.w198786 δ hsep hl y,
     fun v w573381 => by rw [Matrix.toLin'_apply]; exact w879198.w870169 δ hl w573381⟩
  rw [← Matrix.trace_toLin'_eq, hp.trace]

theorem w879198.w584098 (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) :
    ∑ l ∈ w879198.v657442 δ, Module.finrank ℂ (w879198.E δ l) = n := by
  have h := congrArg Matrix.trace (w879198.w102866 (w879198.w685942 δ) (w879198.w646982 δ hsep hn))
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at h
  rw [Finset.sum_congr rfl fun l hl => w879198.w094944 δ hsep hl] at h
  exact_mod_cast h

end Delta

section w632472
variable {n : ℕ}

def w879198.v083616 (x : Fin n → ℚ) : Fin n → ℂ := fun i => ((x i : ℝ) : ℂ)

theorem w879198.w224523 (x : Fin n → ℚ) (i : Fin n) : w879198.v083616 x i = (x i : ℂ) := by
  simp [w879198.v083616]

theorem w879198.v410805 (q : ℚ) (z : ℂ) : (q : ℂ) * z = q • z := by
  rw [Rat.smul_def]

theorem w879198.w613361 {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℚ) (v : Fin n → ℂ) (h : M.map (Rat.cast : ℚ → ℂ) *ᵥ v = 0) :
    v ∈ Submodule.span ℂ (w879198.v083616 '' {a | M *ᵥ a = 0}) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  let F := Finset.univ.biUnion fun i => (b.repr (v i)).support
  let w : _ → Fin n → ℚ := fun k i => b.repr (v i) k
  have hw : ∀ k, M *ᵥ w k = 0 := by
    intro k; funext q
    have := congrArg (fun u => b.repr (u q) k) h
    simp only [Pi.zero_apply, map_zero, Finsupp.coe_zero, Matrix.mulVec, dotProduct, Matrix.map_apply,
      w879198.v410805, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at this
    exact this
  have w573381 : v = ∑ k ∈ F, b k • w879198.v083616 (w k) := by
    funext i
    have e := b.linearCombination_repr (v i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (v i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (b k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, w879198.w224523, mul_comm, w879198.v410805]
  rw [w573381]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w k, hw k, rfl⟩)

theorem w879198.w099224 {r : ℕ} (u : Fin r → Fin n → ℚ) (hu : LinearIndependent ℚ u) :
    LinearIndependent ℂ fun k => w879198.v083616 (u k) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg k
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ (g k)]
  intro φ
  refine hu (fun k => φ (g k)) ?_ k
  funext i
  have := congrArg (fun u => φ (u i)) hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w879198.w224523, Pi.zero_apply, map_zero, map_sum] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (g k), w879198.v410805, map_smul, smul_eq_mul, mul_comm]

theorem w879198.w721235 (W : Submodule ℚ (Fin n → ℚ)) :
    Module.finrank ℚ W ≤ Module.finrank ℂ (Submodule.span ℂ (w879198.v083616 '' (W : Set (Fin n → ℚ)))) := by
  let w188202 := Module.finBasis ℚ W
  have hli := w879198.w099224 (fun k => (w188202 k : Fin n → ℚ)) (w188202.linearIndependent.map' W.subtype W.ker_subtype)
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  rw [← h1]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨_, (w188202 k).2, rfl⟩

end w632472

section Setup
open Polynomial
variable {n : ℕ} (L : w148367 n) (δ : w427199 n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))

structure w879198.v568754 : Prop where
  hk : (w825663 L ℚ).det ≠ 0
  hδ : ∀ x, δ * ad L ℚ x = ad L ℚ (δ *ᵥ x) * δ
  w557112 : δ.det ≠ 0
  ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  hc : (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) = 𝔱
  hsep : (minpoly ℚ δ).Separable
  hreg : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  hn : 0 < n

variable {L δ 𝔱}

def w879198.T (𝔱 : Submodule ℚ (Fin n → ℚ)) : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (w879198.v083616 '' (𝔱 : Set (Fin n → ℚ)))

theorem w879198.w936306 (x : Fin n → ℚ) : w879198.v083616 x = fun i => (x i : ℂ) := funext fun i => w879198.w224523 x i

theorem w879198.w822446 (x : Fin n → ℚ) : ad L ℂ (w879198.v083616 x) = (ad L ℚ x).map (Rat.cast : ℚ → ℂ) := by
  ext i j
  simp [ad, w879198.w224523, Matrix.sum_apply]

theorem w879198.w654371 (x : Fin n → ℚ) : w879198.w685942 δ *ᵥ w879198.v083616 x = w879198.v083616 (δ *ᵥ x) := by
  rw [w879198.w936306, w879198.w936306]
  funext i
  have h := (Rat.castHom ℂ).map_mulVec δ x i
  simpa [w879198.w685942, Function.comp_def] using h.symm

theorem w879198.w742600 (hs : w879198.v568754 L δ 𝔱) (v : Fin n → ℂ) : w879198.w685942 δ * ad L ℂ v = ad L ℂ (w879198.w685942 δ *ᵥ v) * w879198.w685942 δ := by
  let f : (Fin n → ℂ) →ₗ[ℂ] w427199 n ℂ := (LinearMap.mulLeft ℂ (w879198.w685942 δ)).comp (w447472 L ℂ)
  let g : (Fin n → ℂ) →ₗ[ℂ] w427199 n ℂ := (LinearMap.mulRight ℂ (w879198.w685942 δ)).comp ((w447472 L ℂ).comp (Matrix.toLin' (w879198.w685942 δ)))
  have hfg : f = g := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    have e : (Pi.basisFun ℂ (Fin n)) i = w879198.v083616 (Pi.single i 1) := by
      funext j; simp only [Pi.basisFun_apply, w879198.w224523, Pi.single_apply]; split_ifs <;> simp
    simp only [f, g, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.toLin'_apply,
      e, ← w945512, w879198.w654371, w879198.w822446]
    have h := congrArg (fun M : w427199 n ℚ => M.map (Rat.castHom ℂ)) (hs.hδ (Pi.single i 1))
    rw [Matrix.map_mul, Matrix.map_mul] at h
    simp only [Rat.coe_castHom] at h
    exact h
  have := LinearMap.congr_fun hfg v
  simpa [f, g, ← w945512] using this

theorem w879198.w525087 (hs : w879198.v568754 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ w879198.E δ a) (hw : w ∈ w879198.E δ b) :
    ad L ℂ u *ᵥ w ∈ w879198.E δ (a * b) := by
  rw [w879198.w191126] at *
  rw [mulVec_mulVec, w879198.w742600 hs, ← mulVec_mulVec, hw, hu, w758509, mulVec_smul, smul_mulVec, smul_smul, mul_comm]

theorem w879198.w935568 (hs : w879198.v568754 L δ 𝔱) : w879198.T 𝔱 ≤ w879198.E δ 1 := by
  rw [w879198.T, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, w879198.w191126, w879198.w654371, (hs.ht a).1 ha, one_smul]

theorem w879198.w435526 (hs : w879198.v568754 L δ 𝔱) : w879198.E δ 1 ≤ w879198.T 𝔱 := by
  intro v w573381
  rw [w879198.w191126, one_smul] at w573381
  have h : (δ - 1).map (Rat.cast : ℚ → ℂ) *ᵥ v = 0 := by
    have e : (δ - 1).map (Rat.cast : ℚ → ℂ) = w879198.w685942 δ - 1 := by
      ext i j; simp [w879198.w685942, Matrix.one_apply]; split_ifs <;> simp
    rw [e, sub_mulVec, w573381, one_mulVec, sub_self]
  have := w879198.w613361 (δ - 1) v h
  have e2 : {a | (δ - 1) *ᵥ a = 0} = (𝔱 : Set (Fin n → ℚ)) := by
    ext a; simp [sub_mulVec, sub_eq_zero, hs.ht a]
  rwa [e2] at this

theorem w879198.w536771 (hs : w879198.v568754 L δ 𝔱) : w879198.E δ 1 = w879198.T 𝔱 := le_antisymm (w879198.w435526 hs) (w879198.w935568 hs)

theorem w879198.w234078 (hs : w879198.v568754 L δ 𝔱) {μ : ℂ} {v : Fin n → ℂ} (w573381 : v ≠ 0) (h : w879198.w685942 δ *ᵥ v = μ • v) :
    μ ∈ w879198.v657442 δ := by
  have e := w879198.w926841 (w879198.w685942 δ) (Lagrange.nodal (w879198.v657442 δ) id) h
  rw [w879198.w241443 δ hs.hsep, zero_mulVec, eq_comm, smul_eq_zero] at e
  rcases e with e | e
  · rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at e
    obtain ⟨l, hl, e⟩ := e
    rw [id, sub_eq_zero] at e
    rwa [e]
  · exact absurd e w573381

theorem w879198.w108912 (hs : w879198.v568754 L δ 𝔱) : 𝔱 ≠ ⊥ := by
  intro h0
  have h1 := hs.hc
  rw [h0] at h1
  have : (⨅ x ∈ (⊥ : Submodule ℚ (Fin n → ℚ)), LinearMap.ker (ad L ℚ x).mulVecLin) = ⊤ := by
    apply eq_top_iff.2
    intro y _
    simp only [Submodule.mem_iInf, Submodule.mem_bot, LinearMap.mem_ker]
    rintro x rfl
    simp [w611040]
  have e := h1.symm.trans this
  have hn := hs.hn
  have : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℚ) ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := by rw [e]; trivial
  rw [Submodule.mem_bot] at this
  have := congrFun this ⟨0, hn⟩
  simp at this

theorem w879198.v841465 (hs : w879198.v568754 L δ 𝔱) : (1 : ℂ) ∈ w879198.v657442 δ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (w879198.w108912 hs)
  refine w879198.w234078 hs (v := w879198.v083616 a) ?_ ?_
  · intro h0; apply ha0; funext i
    have := congrFun h0 i
    rw [w879198.w224523] at this
    simpa using this
  · rw [w879198.w654371, (hs.ht a).1 ha, one_smul]

theorem w879198.w605011 (hs : w879198.v568754 L δ 𝔱) {l : ℂ} (hl : l ∈ w879198.v657442 δ) : 1 ≤ Module.finrank ℂ (w879198.E δ l) := by
  obtain ⟨v, w573381, h⟩ := w879198.w603000 δ hl
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h0
  apply w573381
  have : v ∈ w879198.E δ l := (w879198.w191126 δ).2 h
  rwa [h0, Submodule.mem_bot] at this

theorem w879198.w729559 (hs : w879198.v568754 L δ 𝔱) {l : ℂ} (hl : l ∈ w879198.v657442 δ) (h1 : l ≠ 1) :
    Module.finrank ℂ (w879198.E δ l) = 1 := by
  classical
  have hsum := w879198.w584098 δ hs.hsep hs.hn
  rw [← Finset.add_sum_erase _ _ (w879198.v841465 hs)] at hsum
  have hr : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (w879198.E δ 1) := by rw [w879198.w536771 hs]; exact w879198.w721235 𝔱
  have hcard := w879198.w680342 δ hs.hsep
  have hce : ((w879198.v657442 δ).erase 1).card = (w879198.v657442 δ).card - 1 := Finset.card_erase_of_mem (w879198.v841465 hs)
  have hreg := hs.hreg
  have hle : ∑ μ ∈ (w879198.v657442 δ).erase 1, Module.finrank ℂ (w879198.E δ μ) ≤ ((w879198.v657442 δ).erase 1).card := by omega
  by_contra w713276
  have hlt : ((w879198.v657442 δ).erase 1).card < ∑ μ ∈ (w879198.v657442 δ).erase 1, Module.finrank ℂ (w879198.E δ μ) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_lt_sum (fun μ hμ => w879198.w605011 hs (Finset.mem_of_mem_erase hμ)) ⟨l, Finset.mem_erase.2 ⟨h1, hl⟩, ?_⟩
    have := w879198.w605011 hs hl
    omega
  omega

end Setup

section w850933
open Polynomial
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem w879198.w423015 {l : ℂ} (hl : l ∈ w879198.v657442 δ) : w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l ≠ 0 := by
  obtain ⟨v, w573381, h⟩ := w879198.w603000 δ hl
  intro h0; apply w573381
  rw [← w879198.w870169 δ hl ((w879198.w191126 δ).2 h), h0, zero_mulVec]

def w879198.w476996 (δ : w427199 n ℚ) (l : ℂ) : Fin n → ℂ :=
  if h : ∃ j, w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ Pi.single j 1 ≠ 0 then w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ Pi.single h.choose 1
  else 0

theorem w879198.w895438 {l : ℂ} (hl : l ∈ w879198.v657442 δ) : w879198.w476996 δ l ≠ 0 := by
  have h : ∃ j, w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply w879198.w423015 hl
    ext i j
    have := congrFun (hc j) i
    simpa [Matrix.mulVec_single_one] using this
  rw [w879198.w476996, dif_pos h]
  exact h.choose_spec

theorem w879198.w261069 (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ w879198.v657442 δ) : w879198.w476996 δ l ∈ w879198.E δ l := by
  rw [w879198.w476996]
  split_ifs with h
  · exact w879198.w198786 δ hsep hl _
  · exact (w879198.E δ l).zero_mem

theorem w879198.w639836 (hs : w879198.v568754 L δ 𝔱) {l : ℂ} (hl : l ∈ w879198.v657442 δ) (h1 : l ≠ 1) {w : Fin n → ℂ} (hw : w ∈ w879198.E δ l) :
    ∃ c : ℂ, w = c • w879198.w476996 δ l := by
  have hz : (⟨_, w879198.w261069 hs.hsep hl⟩ : w879198.E δ l) ≠ 0 := fun h0 => w879198.w895438 hl (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hz).1 (w879198.w729559 hs hl h1) ⟨w, hw⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

def w879198.v599770 (L : w148367 n) (δ : w427199 n ℚ) (l : ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  if h : ∃ k, w879198.w476996 δ l k ≠ 0 then
    { toFun := fun y => (ad L ℂ y *ᵥ w879198.w476996 δ l) h.choose / w879198.w476996 δ l h.choose
      map_add' := fun y y' => by simp only [w512220, add_mulVec, Pi.add_apply, add_div]
      map_smul' := fun c y => by simp only [w758509, smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
  else 0

theorem w879198.w951696 {l c : ℂ} (hl : l ∈ w879198.v657442 δ) {y : Fin n → ℂ} (h : ad L ℂ y *ᵥ w879198.w476996 δ l = c • w879198.w476996 δ l) :
    w879198.v599770 L δ l y = c := by
  have h0 : ∃ k, w879198.w476996 δ l k ≠ 0 := by
    by_contra hc; push Not at hc; exact w879198.w895438 hl (funext hc)
  rw [w879198.v599770, dif_pos h0]
  show (ad L ℂ y *ᵥ w879198.w476996 δ l) h0.choose / w879198.w476996 δ l h0.choose = c
  rw [h, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self h0.choose_spec, mul_one]

theorem w879198.w425031 (hs : w879198.v568754 L δ 𝔱) {l : ℂ} (hl : l ∈ w879198.v657442 δ) (h1 : l ≠ 1) {s : Fin n → ℂ} (hs' : s ∈ w879198.T 𝔱) :
    ad L ℂ s *ᵥ w879198.w476996 δ l = w879198.v599770 L δ l s • w879198.w476996 δ l := by
  have hm : ad L ℂ s *ᵥ w879198.w476996 δ l ∈ w879198.E δ l := by
    have := w879198.w525087 hs (a := 1) (b := l) (by rw [w879198.w536771 hs]; exact hs') (w879198.w261069 hs.hsep hl)
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := w879198.w639836 hs hl h1 hm
  rw [w879198.w951696 hl hc, hc]

theorem w879198.w085426 (hs : w879198.v568754 L δ 𝔱) {s s' : Fin n → ℂ} (h : s ∈ w879198.T 𝔱) (h' : s' ∈ w879198.T 𝔱) : ad L ℂ s *ᵥ s' = 0 := by
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0 := by
    intro a ha b hb
    have : b ∈ (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) := by rw [hs.hc]; exact hb
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    exact this a ha
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction h' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [w879198.w822446, w879198.w936306]
      funext i
      have := (Rat.castHom ℂ).map_mulVec (ad L ℚ a) b i
      rw [base a ha b hb] at this
      simpa [Function.comp_def] using this.symm
    | zero => exact mulVec_zero _
    | add y y' _ _ hy hy' => rw [mulVec_add, hy, hy', add_zero]
    | smul c y _ hy => rw [mulVec_smul, hy, smul_zero]
  | zero => rw [w611040, zero_mulVec]
  | add x x' _ _ hx hx' => rw [w512220, add_mulVec, hx, hx', add_zero]
  | smul c x _ hx => rw [w758509, smul_mulVec, hx, smul_zero]

end w850933

section w070497
open Polynomial
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem w879198.w481399 (hs : w879198.v568754 L δ 𝔱) (y : Fin n → ℂ) (hy : ∀ s ∈ w879198.T 𝔱, ad L ℂ s *ᵥ y = 0) : y ∈ w879198.T 𝔱 := by
  classical
  let w320200 := Module.finBasis ℚ 𝔱
  let M : Matrix (Fin (Module.finrank ℚ 𝔱) × Fin n) (Fin n) ℚ := Matrix.of fun p j => ad L ℚ (w320200 p.1 : Fin n → ℚ) p.2 j
  have h1 : M.map (Rat.cast : ℚ → ℂ) *ᵥ y = 0 := by
    funext p
    have := congrFun (hy (w879198.v083616 (w320200 p.1)) (Submodule.subset_span ⟨_, (w320200 p.1).2, rfl⟩)) p.2
    rw [w879198.w822446] at this
    simpa [M, Matrix.mulVec, dotProduct, Matrix.map_apply] using this
  have h2 := w879198.w613361 M y h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a, ?_, rfl⟩
  have hk : ∀ k, ad L ℚ (w320200 k : Fin n → ℚ) *ᵥ a = 0 := by
    intro k; funext i
    have := congrFun (show M *ᵥ a = 0 from ha) (k, i)
    simpa [M, Matrix.mulVec, dotProduct] using this
  show a ∈ 𝔱
  rw [← hs.hc]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  intro x hx
  have e : x = ∑ k, (w320200.repr ⟨x, hx⟩ k) • (w320200 k : Fin n → ℚ) := by
    have := congrArg Subtype.val (w320200.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  rw [e, w963047, sum_mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [w758509, smul_mulVec, hk, smul_zero]

def w879198.v532899 (δ : w427199 n ℚ) : Finset ℂ := (w879198.v657442 δ).erase 1
def w879198.lam (δ : w427199 n ℚ) (i : Fin (w879198.v532899 δ).card) : ℂ := ((w879198.v532899 δ).equivFin.symm i : ℂ)

theorem w879198.w614172 (i : Fin (w879198.v532899 δ).card) : w879198.lam δ i ∈ w879198.v532899 δ := ((w879198.v532899 δ).equivFin.symm i).2
theorem w879198.w025532 (i : Fin (w879198.v532899 δ).card) : w879198.lam δ i ∈ w879198.v657442 δ := Finset.mem_of_mem_erase (w879198.w614172 i)
theorem w879198.w942575 (i : Fin (w879198.v532899 δ).card) : w879198.lam δ i ≠ 1 := Finset.ne_of_mem_erase (w879198.w614172 i)
theorem w879198.w039000 : Function.Injective (w879198.lam δ) := fun i j h =>
  (w879198.v532899 δ).equivFin.symm.injective (Subtype.ext h)
theorem w879198.w701297 {l : ℂ} (hl : l ∈ w879198.v532899 δ) : ∃ i, w879198.lam δ i = l :=
  ⟨(w879198.v532899 δ).equivFin ⟨l, hl⟩, by simp [w879198.lam]⟩
theorem w879198.w602208 {V : Type} [AddCommMonoid V] (f : ℂ → V) : ∑ i, f (w879198.lam δ i) = ∑ l ∈ w879198.v532899 δ, f l := by
  rw [← Finset.sum_coe_sort (w879198.v532899 δ)]
  exact Fintype.sum_equiv (w879198.v532899 δ).equivFin.symm _ _ (fun i => rfl)

theorem w879198.w378915 (hs : w879198.v568754 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) :
    w879198.w685942 δ *ᵥ w879198.w476996 δ (w879198.lam δ i) = w879198.lam δ i • w879198.w476996 δ (w879198.lam δ i) :=
  (w879198.w191126 δ).1 (w879198.w261069 hs.hsep (w879198.w025532 i))

theorem w879198.v989340 (hs : w879198.v568754 L δ 𝔱) : w083028 L (w879198.T 𝔱) (w879198.v532899 δ).card (fun i => w879198.w476996 δ (w879198.lam δ i))
    (fun i => w879198.v599770 L δ (w879198.lam δ i)) where
  w085426 s h1 s' h2 := w879198.w085426 hs h1 h2
  w481399 y hy := w879198.w481399 hs y hy
  w648953 s h i := w879198.w425031 hs (w879198.w025532 i) (w879198.w942575 i) h
  w395834 y := by
    have hc : ∀ i, ∃ c : ℂ, w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i) *ᵥ y = c • w879198.w476996 δ (w879198.lam δ i) := fun i =>
      w879198.w639836 hs (w879198.w025532 i) (w879198.w942575 i) (w879198.w198786 δ hs.hsep (w879198.w025532 i) y)
    choose c hc using hc
    refine ⟨c, ?_⟩
    have h1 : y = w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) 1 *ᵥ y + ∑ l ∈ w879198.v532899 δ, w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ y := by
      have := congrArg (· *ᵥ y) (w879198.w102866 (w879198.w685942 δ) (w879198.w646982 δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      rw [← Finset.add_sum_erase _ _ (w879198.v841465 hs)] at this
      exact this.symm
    have h2 : ∑ i, c i • w879198.w476996 δ (w879198.lam δ i) = ∑ l ∈ w879198.v532899 δ, w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ y := by
      rw [← w879198.w602208]
      exact Finset.sum_congr rfl fun i _ => (hc i).symm
    rw [h2, sub_eq_iff_eq_add.2 h1, ← w879198.w536771 hs]
    exact w879198.w198786 δ hs.hsep (w879198.v841465 hs) y
  ind c hc := by
    funext j
    have e1 : w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ j) *ᵥ ∑ i, c i • w879198.w476996 δ (w879198.lam δ i) = c j • w879198.w476996 δ (w879198.lam δ j) := by
      rw [mulVec_sum, Finset.sum_eq_single j]
      · rw [mulVec_smul, w879198.w252737 _ (w879198.w025532 j) (w879198.w025532 j) (w879198.w378915 hs j), if_pos rfl]
      · intro i _ hij
        rw [mulVec_smul, w879198.w252737 _ (w879198.w025532 j) (w879198.w025532 i) (w879198.w378915 hs i),
          if_neg (w879198.w039000.ne hij), smul_zero]
      · simp
    have e2 := w879198.w679240 δ (w879198.w025532 j) (w879198.v841465 hs) (Ne.symm (w879198.w942575 j))
      (by rw [w879198.w536771 hs]; exact hc)
    rw [e1, smul_eq_zero] at e2
    exact e2.resolve_right (w879198.w895438 (w879198.w025532 j))

end w070497

section Pos
open Complex
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem w879198.w750184 (B : w427199 n ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ B.map ofReal *ᵥ z).re = (fun i => (z i).re) ⬝ᵥ B *ᵥ (fun i => (z i).re) +
      (fun i => (z i).im) ⬝ᵥ B *ᵥ (fun i => (z i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, Matrix.map_apply,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

theorem w879198.w955518 (B : w427199 n ℝ) (hB : B.PosDef) {z : Fin n → ℂ} (hz : z ≠ 0) : 0 < (star z ⬝ᵥ B.map ofReal *ᵥ z).re := by
  rw [w879198.w750184]
  have key : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ B *ᵥ u ∧ (u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u) := by
    intro u
    have hp : u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u := fun hu => by simpa using hB.dotProduct_mulVec_pos hu
    refine ⟨?_, hp⟩
    by_cases hu : u = 0
    · simp [hu]
    · exact (hp hu).le
  by_cases hu : (fun i => (z i).re) = 0
  · have w573381 : (fun i => (z i).im) ≠ 0 := by
      intro w573381; apply hz; funext i
      have h1 := congrFun hu i; have h2 := congrFun w573381 i
      exact Complex.ext h1 h2
    linarith [(key (fun i => (z i).re)).1, (key _).2 w573381]
  · linarith [(key _).2 hu, (key (fun i => (z i).im)).1]

theorem w879198.v892633 (hs : w879198.v568754 L δ 𝔱) (x : Fin n → ℝ) (hx : x ∈ w715738 L) (hfix : w879198.w685942 δ *ᵥ v337716 x = v337716 x)
    {l : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : w879198.w685942 δ *ᵥ z = l • z) : ‖l‖ = 1 := by
  set B : w427199 n ℝ := -(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2))
  set Δ := w879198.w685942 δ
  set A := ad L ℂ (v337716 x)
  have hBc : B.map ofReal = -(w825663 L ℂ * (1 + (2 : ℂ) • A ^ 2)) := by
    have e : B.map ofReal = (Complex.ofRealHom).mapMatrix B := rfl
    rw [e, two_smul]
    simp only [B, two_smul, map_neg, map_mul, map_add, map_one, map_pow, RingHom.mapMatrix_apply]
    rw [w325980, show A = (ad L ℝ x).map ofReal from w108612 x]
    rfl
  have w557112 : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.w557112
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 w557112)
  have hk : Δᵀ * w825663 L ℂ * Δ = w825663 L ℂ := w954675.w825663 (fun v => w879198.w742600 hs v) hinv
  have hA : Δ * A = A * Δ := by rw [w879198.w742600 hs, hfix]
  have hA2 : Δ * (1 + (2 : ℂ) • A ^ 2) = (1 + (2 : ℂ) • A ^ 2) * Δ := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, ← mul_assoc, hA,
      mul_assoc, hA, ← mul_assoc]
  have w925080 : Δᵀ * B.map ofReal * Δ = B.map ofReal := by
    rw [hBc, Matrix.mul_neg, Matrix.neg_mul]
    simp only [mul_assoc]
    rw [← hA2]
    simp only [← mul_assoc]
    rw [hk]
  set Q : (Fin n → ℂ) → ℂ := fun w => star w ⬝ᵥ B.map ofReal *ᵥ w
  have w254445 : ∀ w, star (Δ *ᵥ w) = Δ *ᵥ star w := by
    intro w; funext i
    simp [Δ, w879198.w685942, mulVec, dotProduct, Matrix.map_apply]
  have hQ : Q (Δ *ᵥ z) = Q z := by
    simp only [Q]
    rw [w254445, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w925080]
  have hQl : Q (Δ *ᵥ z) = (starRingEnd ℂ l * l) * Q z := by
    simp only [Q]
    rw [h, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc]
    rfl
  have hpos := w879198.w955518 B hx.2 hz
  have w307765 : Q z ≠ 0 := fun h0 => by simp only [Q] at h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  have e : starRingEnd ℂ l * l = 1 := by
    have := hQ.symm.trans hQl
    have := mul_right_cancel₀ w307765 (this.symm.trans (one_mul (Q z)).symm)
    exact this
  have e2 : Complex.normSq l = 1 := by
    have := congrArg Complex.re e
    rw [mul_comm, Complex.mul_conj] at this
    exact_mod_cast this
  rw [← Real.sqrt_one, ← e2, Complex.norm_def]

end Pos



section Pair
open w581521
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem w879198.w873726 (σ : ℂ →+* ℂ) {l : ℂ} (hl : l ∈ w879198.v657442 δ) : σ l ∈ w879198.v657442 δ := by
  rw [w879198.w094216] at hl ⊢
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom l (minpoly ℚ δ)
  rw [hl, map_zero] at this
  exact this

theorem w879198.w385314 {l : ℂ} (h : ‖l‖ = 1) : l ≠ 0 := by rintro rfl; simp at h

theorem w879198.w211766 {l : ℂ} (h : ‖l‖ = 1) : star l = l⁻¹ := by
  refine (inv_eq_of_mul_eq_one_left ?_).symm
  rw [show star l = (starRingEnd ℂ) l from rfl, Complex.conj_mul', h]; norm_num

structure w879198.w947202 (L : w148367 n) (δ : w427199 n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ)) : Prop where
  hs : w879198.v568754 L δ 𝔱
  w633647 : (w825663 L ℂ).det ≠ 0
  hu : ∀ l ∈ w879198.v657442 δ, ‖l‖ = 1

theorem w879198.w767653 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : star (w879198.lam δ i) ∈ w879198.v532899 δ := by
  refine Finset.mem_erase.2 ⟨fun h => w879198.w942575 i ?_, w879198.w873726 (starRingEnd ℂ) (w879198.w025532 i)⟩
  have := congrArg star h; rwa [star_star, star_one] at this

def w879198.w571971 (δ : w427199 n ℚ) (i : Fin (w879198.v532899 δ).card) : Fin (w879198.v532899 δ).card :=
  if h : star (w879198.lam δ i) ∈ w879198.v532899 δ then (w879198.w701297 h).choose else i

theorem w879198.w050949 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : w879198.lam δ (w879198.w571971 δ i) = star (w879198.lam δ i) := by
  rw [w879198.w571971, dif_pos (w879198.w767653 hy i)]; exact (w879198.w701297 (w879198.w767653 hy i)).choose_spec

theorem w879198.w576983 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : w879198.w571971 δ (w879198.w571971 δ i) = i :=
  w879198.w039000 (by rw [w879198.w050949 hy, w879198.w050949 hy, star_star])

theorem w879198.w233244 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : w879198.lam δ i * w879198.lam δ (w879198.w571971 δ i) = 1 := by
  have h := hy.hu _ (w879198.w025532 i)
  rw [w879198.w050949 hy, w879198.w211766 h, mul_inv_cancel₀ (w879198.w385314 h)]

theorem w879198.v112887 (hy : w879198.w947202 L δ 𝔱) {i j : Fin (w879198.v532899 δ).card} (h : w879198.lam δ i * w879198.lam δ j = 1) : j = w879198.w571971 δ i :=
  w879198.w039000 (by rw [w879198.w050949 hy, w879198.w211766 (hy.hu _ (w879198.w025532 i))]; exact eq_inv_of_mul_eq_one_right h)

theorem w879198.w671202 (hs : w879198.v568754 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ w879198.E δ a) (hw : w ∈ w879198.E δ b) :
    (a * b) * (u ⬝ᵥ w825663 L ℂ *ᵥ w) = u ⬝ᵥ w825663 L ℂ *ᵥ w := by
  set Δ := w879198.w685942 δ
  have w557112 : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.w557112
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 w557112)
  have hk : Δᵀ * w825663 L ℂ * Δ = w825663 L ℂ := w954675.w825663 (fun v => w879198.w742600 hs v) hinv
  rw [w879198.w191126] at hu hw
  calc (a * b) * (u ⬝ᵥ w825663 L ℂ *ᵥ w) = (Δ *ᵥ u) ⬝ᵥ w825663 L ℂ *ᵥ (Δ *ᵥ w) := by
        rw [hu, hw]; simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    _ = u ⬝ᵥ (Δᵀ * w825663 L ℂ * Δ) *ᵥ w := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
    _ = _ := by rw [hk]

theorem w879198.w307892 (hs : w879198.v568754 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ w879198.E δ a) (hw : w ∈ w879198.E δ b)
    (h : a * b ≠ 1) : u ⬝ᵥ w825663 L ℂ *ᵥ w = 0 := by
  have := w879198.w671202 hs hu hw
  by_contra h0
  exact h (mul_right_cancel₀ h0 (this.trans (one_mul _).symm))

theorem w879198.v027078 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) :
    w879198.w476996 δ (w879198.lam δ i) ⬝ᵥ w825663 L ℂ *ᵥ w879198.w476996 δ (w879198.lam δ (w879198.w571971 δ i)) ≠ 0 := by
  intro h0
  have hd := w879198.v989340 hy.hs
  have w264725 : ∀ y, w879198.w476996 δ (w879198.lam δ i) ⬝ᵥ w825663 L ℂ *ᵥ y = 0 := by
    intro y
    obtain ⟨c, hc⟩ := hd.w395834 y
    have ht : w879198.w476996 δ (w879198.lam δ i) ⬝ᵥ w825663 L ℂ *ᵥ (y - ∑ j, c j • w879198.w476996 δ (w879198.lam δ j)) = 0 := by
      apply w879198.w307892 hy.hs (a := w879198.lam δ i) (b := 1) (w879198.w261069 hy.hs.hsep (w879198.w025532 i))
      · rw [w879198.w536771 hy.hs]; exact hc
      · rw [mul_one]; exact w879198.w942575 i
    have hz : ∀ j, w879198.w476996 δ (w879198.lam δ i) ⬝ᵥ w825663 L ℂ *ᵥ w879198.w476996 δ (w879198.lam δ j) = 0 := by
      intro j
      by_cases hj : j = w879198.w571971 δ i
      · subst hj; exact h0
      · exact w879198.w307892 hy.hs (w879198.w261069 hy.hs.hsep (w879198.w025532 i)) (w879198.w261069 hy.hs.hsep (w879198.w025532 j))
          (fun e => hj (w879198.v112887 hy e))
    have e : y = (y - ∑ j, c j • w879198.w476996 δ (w879198.lam δ j)) + ∑ j, c j • w879198.w476996 δ (w879198.lam δ j) := by abel
    rw [e, mulVec_add, dotProduct_add, ht, zero_add, Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [mulVec_smul, dotProduct_smul, hz, smul_zero]
  have w573381 : w879198.w476996 δ (w879198.lam δ i) ᵥ* w825663 L ℂ = 0 := by
    funext k; have := w264725 (Pi.single k 1); rw [dotProduct_mulVec, dotProduct_single, mul_one] at this; exact this
  exact w879198.w895438 (w879198.w025532 i) (Matrix.eq_zero_of_vecMul_eq_zero hy.w633647 w573381)

theorem w879198.v480196 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) :
    ∀ s ∈ w879198.T 𝔱, w879198.v599770 L δ (w879198.lam δ (w879198.w571971 δ i)) s = -w879198.v599770 L δ (w879198.lam δ i) s := by
  intro s hs'
  have e := w519622 (L := L) s (w879198.w476996 δ (w879198.lam δ i)) (w879198.w476996 δ (w879198.lam δ (w879198.w571971 δ i)))
  rw [w879198.w425031 hy.hs (w879198.w025532 i) (w879198.w942575 i) hs', w879198.w425031 hy.hs (w879198.w025532 _) (w879198.w942575 _) hs',
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
  have w450000 := w879198.v027078 hy i
  have : (w879198.v599770 L δ (w879198.lam δ (w879198.w571971 δ i)) s + w879198.v599770 L δ (w879198.lam δ i) s) *
      (w879198.w476996 δ (w879198.lam δ i) ⬝ᵥ w825663 L ℂ *ᵥ w879198.w476996 δ (w879198.lam δ (w879198.w571971 δ i))) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · linear_combination h
  · exact absurd h w450000

end Pair

section w806347
open w581521
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem w879198.w677503 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : w879198.w571971 δ i ≠ i := by
  intro h
  obtain ⟨s, hs', w713276⟩ := (w879198.v989340 hy.hs).nz i
  have hne' : w879198.v599770 L δ (w879198.lam δ i) s ≠ 0 := w713276
  have := w879198.v480196 hy i s hs'
  rw [h] at this
  exact hne' (by linear_combination this / 2)

def w879198.v130047 (L : w148367 n) (δ : w427199 n ℚ) (i : Fin (w879198.v532899 δ).card) : Fin n → ℂ :=
  ad L ℂ (w879198.w476996 δ (w879198.lam δ i)) *ᵥ w879198.w476996 δ (w879198.lam δ (w879198.w571971 δ i))
def w879198.v604374 (L : w148367 n) (δ : w427199 n ℚ) (i : Fin (w879198.v532899 δ).card) : ℂ := w879198.v599770 L δ (w879198.lam δ i) (w879198.v130047 L δ i)

theorem w879198.v722287 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) :
    w879198.v604374 L δ i ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * w879198.v599770 L δ (w879198.lam δ k) (w879198.v130047 L δ i) = a * w879198.v604374 L δ i ∧ |a| ≤ n :=
  (w879198.v989340 hy.hs).w890122 hy.w633647 i (w879198.w571971 δ i) (w879198.v480196 hy i) (w879198.v027078 hy i)

theorem w879198.w189263 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : w879198.v130047 L δ i ∈ w879198.T 𝔱 := by
  have := w879198.w525087 hy.hs (w879198.w261069 hy.hs.hsep (w879198.w025532 i)) (w879198.w261069 hy.hs.hsep (w879198.w025532 (w879198.w571971 δ i)))
  rw [w879198.w233244 hy, w879198.w536771 hy.hs] at this; exact this

theorem w879198.w121797 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : w879198.v604374 L δ (w879198.w571971 δ i) = w879198.v604374 L δ i := by
  have e : w879198.v130047 L δ (w879198.w571971 δ i) = -w879198.v130047 L δ i := by
    simp only [w879198.v130047]; rw [w879198.w576983 hy, w605519]
  simp only [w879198.v604374]; rw [e, map_neg, w879198.v480196 hy i _ (w879198.w189263 hy i), neg_neg]

def w879198.v081207 (L : w148367 n) (δ : w427199 n ℚ) (i : Fin (w879198.v532899 δ).card) : ℂ :=
  if i < w879198.w571971 δ i then 2 / w879198.v604374 L δ i else 1

theorem w879198.w107252 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) :
    w879198.v081207 L δ i * w879198.v081207 L δ (w879198.w571971 δ i) * w879198.v604374 L δ i = 2 := by
  have h0 := (w879198.v722287 hy i).1
  by_cases h : i < w879198.w571971 δ i
  · have h' : ¬ w879198.w571971 δ i < w879198.w571971 δ (w879198.w571971 δ i) := by rw [w879198.w576983 hy]; exact lt_asymm h
    rw [w879198.v081207, if_pos h, w879198.v081207, if_neg h']; field_simp
  · have h' : w879198.w571971 δ i < w879198.w571971 δ (w879198.w571971 δ i) := by
      rw [w879198.w576983 hy]; exact lt_of_le_of_ne (not_lt.1 h) (w879198.w677503 hy i)
    rw [w879198.v081207, if_neg h, w879198.v081207, if_pos h', w879198.w121797 hy]; field_simp

theorem w879198.w692929 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : w879198.v081207 L δ i ≠ 0 := by
  intro h; have := w879198.w107252 hy i; rw [h] at this; simp at this

def w879198.z (L : w148367 n) (δ : w427199 n ℚ) (i : Fin (w879198.v532899 δ).card) : Fin n → ℂ := w879198.v081207 L δ i • w879198.w476996 δ (w879198.lam δ i)

theorem w879198.w643224 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : w879198.z L δ i ∈ w879198.E δ (w879198.lam δ i) :=
  Submodule.smul_mem _ _ (w879198.w261069 hy.hs.hsep (w879198.w025532 i))

theorem w879198.w698356 (i : Fin (w879198.v532899 δ).card) :
    ad L ℂ (w879198.z L δ i) *ᵥ w879198.z L δ (w879198.w571971 δ i) = (w879198.v081207 L δ i * w879198.v081207 L δ (w879198.w571971 δ i)) • w879198.v130047 L δ i := by
  simp only [w879198.z, w879198.v130047, w758509, smul_mulVec, mulVec_smul, smul_smul]; rw [mul_comm]

def w879198.A (hy : w879198.w947202 L δ 𝔱) (i j : Fin (w879198.v532899 δ).card) : ℤ := Classical.choose ((w879198.v722287 hy i).2 j)

theorem w879198.w257505 (hy : w879198.w947202 L δ 𝔱) (i j : Fin (w879198.v532899 δ).card) :
    w879198.v599770 L δ (w879198.lam δ j) (ad L ℂ (w879198.z L δ i) *ᵥ w879198.z L δ (w879198.w571971 δ i)) = w879198.A hy i j ∧ |w879198.A hy i j| ≤ n := by
  obtain ⟨e, hb⟩ := Classical.choose_spec ((w879198.v722287 hy i).2 j)
  refine ⟨?_, hb⟩
  rw [w879198.w698356, map_smul, smul_eq_mul]
  have hm := w879198.w107252 hy i
  have h0 := (w879198.v722287 hy i).1
  have e' : 2 * w879198.v599770 L δ (w879198.lam δ j) (w879198.v130047 L δ i) = (w879198.A hy i j : ℂ) * w879198.v604374 L δ i := e
  linear_combination (w879198.v081207 L δ i * w879198.v081207 L δ (w879198.w571971 δ i) / 2) * e' + ((w879198.A hy i j : ℂ) / 2) * hm

theorem w879198.w193314 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : w879198.A hy i i = 2 := by
  obtain ⟨e, -⟩ := Classical.choose_spec ((w879198.v722287 hy i).2 i)
  have h0 := (w879198.v722287 hy i).1
  have : ((w879198.A hy i i : ℤ) : ℂ) = 2 := by
    rw [w879198.A]; apply mul_right_cancel₀ h0; rw [← e]; rfl
  exact_mod_cast this

def w879198.R (hy : w879198.w947202 L δ 𝔱) : w288919 L (K := ℂ) (w879198.T 𝔱) where
  m := (w879198.v532899 δ).card
  z := w879198.z L δ
  π i := w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)
  α i := w879198.v599770 L δ (w879198.lam δ i)
  w571971 := w879198.w571971 δ
  A := w879198.A hy
  dec y := by
    have hs := hy.hs
    refine ⟨?_, fun i => ?_⟩
    · have h1 : y = w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) 1 *ᵥ y + ∑ l ∈ w879198.v532899 δ, w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ y := by
        have := congrArg (· *ᵥ y) (w879198.w102866 (w879198.w685942 δ) (w879198.w646982 δ hs.hsep hs.hn))
        simp only [one_mulVec, sum_mulVec] at this
        rw [← Finset.add_sum_erase _ _ (w879198.v841465 hs)] at this
        exact this.symm
      have h2 : ∑ i, w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i) *ᵥ y = ∑ l ∈ w879198.v532899 δ, w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ y :=
        w879198.w602208 (fun l => w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ y)
      rw [h2]
      have e : y - ∑ l ∈ w879198.v532899 δ, w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ y = w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) 1 *ᵥ y := by
        rw [sub_eq_iff_eq_add]; exact h1
      rw [e, ← w879198.w536771 hs]; exact w879198.w198786 δ hs.hsep (w879198.v841465 hs) y
    · obtain ⟨c, hc⟩ := w879198.w639836 hs (w879198.w025532 i) (w879198.w942575 i) (w879198.w198786 δ hs.hsep (w879198.w025532 i) y)
      rw [hc, show w879198.z L δ i = w879198.v081207 L δ i • w879198.w476996 δ (w879198.lam δ i) from rfl,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (w879198.w692929 hy i))]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  w314679 i := by
    have hs := hy.hs
    refine ⟨smul_ne_zero (w879198.w692929 hy i) (w879198.w895438 (w879198.w025532 i)), w879198.w870169 δ (w879198.w025532 i) (w879198.w643224 hy i),
      fun j hj => w879198.w679240 δ (w879198.w025532 j) (w879198.w025532 i) (fun e => hj (w879198.w039000 e.symm)) (w879198.w643224 hy i),
      fun s h => w879198.w679240 δ (w879198.w025532 i) (w879198.v841465 hs) (w879198.w942575 i).symm (by rw [w879198.w536771 hs]; exact h)⟩
  w648953 s h := by
    refine ⟨fun s' h' => w879198.w085426 hy.hs h h', fun i => ⟨?_, w879198.v480196 hy i s h⟩⟩
    simp only [w879198.z, mulVec_smul]
    rw [w879198.w425031 hy.hs (w879198.w025532 i) (w879198.w942575 i) h, smul_comm]
  inj i j h := (w879198.v989340 hy.hs).inj hy.w633647 i j h
  co i := ⟨by rw [w879198.w698356]; exact Submodule.smul_mem _ _ (w879198.w189263 hy i), w879198.w193314 hy i,
    fun j => w879198.w257505 hy i j⟩

end w806347

section Maps
open w581521 Polynomial
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem w879198.w141434 (l : ℂ) : w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l ∈ Algebra.adjoin ℂ {w926680.w871141 δ} :=
  Polynomial.aeval_mem_adjoin_singleton ℂ (w879198.w685942 δ)

theorem w879198.w045393 (σ : ℂ →+* ℂ) (M : w427199 n ℂ) (w : Fin n → ℂ) : M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec σ M w i).symm

theorem w879198.w049662 (σ : ℂ →+* ℂ) : (w879198.w685942 δ).map σ = w879198.w685942 δ := by
  ext i j; simp [w879198.w685942]

theorem w879198.w967072 (σ : ℂ →+* ℂ) {l : ℂ} {w : Fin n → ℂ} (hw : w ∈ w879198.E δ l) : σ ∘ w ∈ w879198.E δ (σ l) := by
  rw [w879198.w191126] at hw ⊢
  rw [← w879198.w049662 (δ := δ) σ, w879198.w045393, hw]
  funext i; simp

theorem w879198.w427815 (hs : w879198.v568754 L δ 𝔱) {l : ℂ} (hl : l ∈ w879198.v657442 δ) (M : w427199 n ℂ) (h1 : ∀ v ∈ w879198.E δ l, M *ᵥ v = v)
    (h0 : ∀ μ ∈ w879198.v657442 δ, μ ≠ l → ∀ v ∈ w879198.E δ μ, M *ᵥ v = 0) : M = w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l := by
  have key : ∀ N : w427199 n ℂ, (∀ v ∈ w879198.E δ l, N *ᵥ v = v) → (∀ μ ∈ w879198.v657442 δ, μ ≠ l → ∀ v ∈ w879198.E δ μ, N *ᵥ v = 0) →
      ∀ y, N *ᵥ y = w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l *ᵥ y := by
    intro N g1 w586492 y
    have hy : y = ∑ μ ∈ w879198.v657442 δ, w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) μ *ᵥ y := by
      have := congrArg (· *ᵥ y) (w879198.w102866 (w879198.w685942 δ) (w879198.w646982 δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      exact this.symm
    conv_lhs => rw [hy]
    rw [Matrix.mulVec_sum, ← Finset.add_sum_erase _ _ hl, g1 _ (w879198.w198786 δ hs.hsep hl y)]
    rw [Finset.sum_eq_zero fun μ hμ => w586492 μ (Finset.mem_of_mem_erase hμ) (Finset.ne_of_mem_erase hμ) _
      (w879198.w198786 δ hs.hsep (Finset.mem_of_mem_erase hμ) y), add_zero]
  have e := key M h1 h0
  ext i j
  have := congrFun (e (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem w879198.w005483 (hs : w879198.v568754 L δ 𝔱) (σ : ℂ ≃+* ℂ) {l : ℂ} (hl : l ∈ w879198.v657442 δ) :
    (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l).map σ = w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (σ l) := by
  have w721173 : σ l ∈ w879198.v657442 δ := w879198.w873726 σ.toRingHom hl
  have back : ∀ {μ : ℂ} {v : Fin n → ℂ}, v ∈ w879198.E δ μ → σ.symm ∘ v ∈ w879198.E δ (σ.symm μ) ∧ v = σ ∘ (σ.symm ∘ v) :=
    fun w573381 => ⟨w879198.w967072 σ.symm.toRingHom w573381, by funext i; simp⟩
  apply w879198.w427815 hs w721173
  · intro v w573381
    obtain ⟨hw, e⟩ := back w573381
    rw [σ.symm_apply_apply] at hw
    have h := w879198.w045393 σ.toRingHom (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l) (σ.symm ∘ v)
    rw [w879198.w870169 δ hl hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    rw [e2] at h; exact h
  · intro μ hμ w713276 v w573381
    obtain ⟨hw, e⟩ := back w573381
    have h2 : σ.symm μ ≠ l := fun h => w713276 (by rw [← h, σ.apply_symm_apply])
    have h := w879198.w045393 σ.toRingHom (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l) (σ.symm ∘ v)
    rw [w879198.w679240 δ hl (w879198.w873726 σ.symm.toRingHom hμ) h2 hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    have w694113 : (σ.toRingHom : ℂ → ℂ) ∘ (0 : Fin n → ℂ) = 0 := by funext i; simp
    rw [e2, w694113] at h; exact h

end Maps

section w647378
open w581521 Polynomial
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem w879198.w713358 (S : Subring ℂ) (M : w427199 n ℂ) (hM : ∀ k i j, (M ^ k) i j ∈ S) (p : ℂ[X])
    (hp : ∀ k, p.coeff k ∈ S) (i j : Fin n) : aeval M p i j ∈ S := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  exact S.sum_mem fun k _ => by rw [Matrix.smul_apply, smul_eq_mul]; exact S.mul_mem (hp k) (hM k i j)

theorem w879198.w222958 (k : ℕ) (i j : Fin n) : (w879198.w685942 δ ^ k) i j = ((δ ^ k) i j : ℂ) := by
  rw [show w879198.w685942 δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← map_pow]; rfl

theorem w879198.w566108 (K : Subfield ℂ) {S : Finset ℂ} (hS : ∀ μ ∈ S, μ ∈ K) (l : ℂ) (hl : l ∈ K) (k : ℕ) :
    (Lagrange.basis S id l).coeff k ∈ K := by
  have hC : ∀ c ∈ K, C c ∈ liftsRing K.subtype := fun c hc => by
    rw [← lifts_iff_liftsRing]; exact ⟨C ⟨c, hc⟩, by simp⟩
  have hX : (X : ℂ[X]) ∈ liftsRing K.subtype := by rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
  have : Lagrange.basis S id l ∈ liftsRing K.subtype := by
    unfold Lagrange.basis
    refine Subring.prod_mem _ fun μ hμ => ?_
    have hμ' := hS μ (Finset.mem_of_mem_erase hμ)
    unfold Lagrange.basisDivisor
    exact Subring.mul_mem _ (hC _ (K.inv_mem (K.sub_mem hl hμ'))) (Subring.sub_mem _ hX (hC _ hμ'))
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem w879198.w731404 (K : Subfield ℂ) (hK : ∀ μ ∈ w879198.v657442 δ, μ ∈ K) {l : ℂ} (hl : l ∈ w879198.v657442 δ) (i j : Fin n) :
    w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l i j ∈ K :=
  w879198.w713358 K.toSubring _ (fun k i j => by rw [w879198.w222958]; exact SubfieldClass.ratCast_mem K _) _
    (w879198.w566108 K hK l (hK l hl)) i j

theorem w879198.w956544 (K : Subfield ℂ) {M : w427199 n ℂ} {v : Fin n → ℂ} (hM : ∀ i j, M i j ∈ K) (w573381 : ∀ j, v j ∈ K)
    (i : Fin n) : (M *ᵥ v) i ∈ K := by
  simp only [mulVec, dotProduct]; exact K.sum_mem fun j _ => K.mul_mem (hM i j) (w573381 j)

theorem w879198.w000949 (K : Subfield ℂ) (hK : ∀ μ ∈ w879198.v657442 δ, μ ∈ K) {l : ℂ} (hl : l ∈ w879198.v657442 δ) (k : Fin n) :
    w879198.w476996 δ l k ∈ K := by
  unfold w879198.w476996; split_ifs with h
  · exact w879198.w956544 K (w879198.w731404 K hK hl) (fun j => by rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]) k
  · exact K.zero_mem

theorem w879198.w816301 (K : Subfield ℂ) {v : Fin n → ℂ} (w573381 : ∀ j, v j ∈ K) (i j : Fin n) : ad L ℂ v i j ∈ K := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact K.sum_mem fun k _ => K.mul_mem (w573381 k) (intCast_mem K _)

theorem w879198.w340842 (K : Subfield ℂ) (hK : ∀ μ ∈ w879198.v657442 δ, μ ∈ K) {l : ℂ} (hl : l ∈ w879198.v657442 δ) {y : Fin n → ℂ}
    (hy : ∀ j, y j ∈ K) : w879198.v599770 L δ l y ∈ K := by
  unfold w879198.v599770; split_ifs with h
  · show (ad L ℂ y *ᵥ w879198.w476996 δ l) h.choose / w879198.w476996 δ l h.choose ∈ K
    exact K.div_mem (w879198.w956544 K (w879198.w816301 K hy) (w879198.w000949 K hK hl) _) (w879198.w000949 K hK hl _)
  · simp only [LinearMap.zero_apply]; exact K.zero_mem

theorem w879198.w226548 (K : Subfield ℂ) (hK : ∀ μ ∈ w879198.v657442 δ, μ ∈ K) (i : Fin (w879198.v532899 δ).card) (k : Fin n) :
    w879198.z L δ i k ∈ K := by
  have hz := fun j => w879198.w000949 K hK (w879198.w025532 (δ := δ) j)
  have w890153 : w879198.v081207 L δ i ∈ K := by
    unfold w879198.v081207; split_ifs
    · have h2 : (2 : ℂ) ∈ K := by simpa [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
      exact K.div_mem h2 (w879198.w340842 K hK (w879198.w025532 i) (w879198.w956544 K (w879198.w816301 K (hz i)) (hz (w879198.w571971 δ i))))
    · exact K.one_mem
  simp only [w879198.z, Pi.smul_apply, smul_eq_mul]
  exact K.mul_mem w890153 (hz i k)

theorem w879198.w525248 (μ : ℂ) (h : μ ∈ w879198.v657442 δ) : μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
  IntermediateField.subset_adjoin ℚ _ ((mem_rootSet).2 ⟨minpoly.ne_zero (w879198.int δ), (w879198.w094216 δ).1 h⟩)

end w647378

section w235750
open w581521 Polynomial
variable {n : ℕ} {δ : w427199 n ℚ} {N : ℕ} {A : w427199 n ℤ}

theorem w879198.w358741 {s : Finset ℂ} {r : ℂ → ℂ} (h : ∀ l ∈ s, IsIntegral ℤ (r l)) (k : ℕ) :
    IsIntegral ℤ ((∏ l ∈ s, (X - C (r l))).coeff k) := by
  have : (∏ l ∈ s, (X - C (r l))) ∈ liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
    refine Subring.prod_mem _ fun l hl => Subring.sub_mem _ ?_ ?_
    · rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
    · rw [← lifts_iff_liftsRing]; exact ⟨C ⟨r l, h l hl⟩, by simp only [coe_mapRingHom, map_C]; rfl⟩
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem w879198.w751243 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) : A.map (Int.cast : ℤ → ℂ) = (N : ℂ) • w879198.w685942 δ := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
  simp only [w879198.w685942, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact_mod_cast this

theorem w879198.w720443 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (hl : l ∈ w879198.v657442 δ) :
    IsIntegral ℤ ((N : ℂ) * l) := by
  obtain ⟨v, w961853, w573381⟩ := w879198.w603000 δ hl
  have hAv : A.map (Int.castRingHom ℂ) *ᵥ v = ((N : ℂ) * l) • v := by
    rw [show A.map (Int.castRingHom ℂ) = A.map (Int.cast : ℤ → ℂ) from rfl, w879198.w751243 hA, smul_mulVec, w573381, smul_smul]
  have h1 := Matrix.aeval_self_charpoly (A.map (Int.castRingHom ℂ))
  rw [Matrix.charpoly_map] at h1
  have h2 := w879198.w926841 _ (A.charpoly.map (Int.castRingHom ℂ)) hAv
  rw [h1, zero_mulVec] at h2
  have h3 : aeval ((N : ℂ) * l) (A.charpoly.map (Int.castRingHom ℂ)) = 0 := by
    rcases smul_eq_zero.1 h2.symm with h | h
    · exact h
    · exact absurd h w961853
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  rw [aeval_def, eval₂_map] at h3
  rw [← h3]; congr 1

theorem w879198.w426605 (hsep : (minpoly ℚ δ).Separable) :
    (minpoly ℚ δ).map (algebraMap ℚ ℂ) = ∏ l ∈ w879198.v657442 δ, (X - C l) := by
  have hm : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Monic := (minpoly.monic (w879198.int δ)).map _
  have hc := (splits_iff_card_roots).1 (w879198.v324197 δ)
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots (hsep.map)
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc]
  rw [Finset.prod_eq_multiset_prod]
  congr 2
  rw [w879198.v657442, aroots, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]

theorem w879198.w254167 (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∏ l ∈ w879198.v657442 δ, (X - C ((N : ℂ) * l)) =
      (C ((N : ℚ) ^ (w879198.v657442 δ).card) * (minpoly ℚ δ).comp (C ((N : ℚ)⁻¹) * X)).map (algebraMap ℚ ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Polynomial.map_mul, map_C, Polynomial.map_comp, w879198.w426605 hsep, prod_comp, Polynomial.map_mul, map_C, map_X]
  simp only [sub_comp, X_comp, C_comp, map_pow, map_natCast, map_inv₀, C_pow]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [show ((N : ℂ[X])) = C (N : ℂ) from (map_natCast C N).symm, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hN', C_1, one_mul, ← C_mul]

theorem w879198.w430933 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) (k : ℕ) :
    ∃ z : ℤ, (∏ l ∈ w879198.v657442 δ, (X - C ((N : ℂ) * l))).coeff k = (z : ℂ) := by
  have hi := w879198.w358741 (r := fun l => (N : ℂ) * l) (fun l hl => w879198.w720443 hA hl) k
  rw [w879198.w254167 hN hsep, coeff_map] at hi ⊢
  have hq := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).1 hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨z, by rw [← hz]; simp⟩

theorem w879198.w476834 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∃ G : ℤ[X], G.map (Int.castRingHom ℂ) = ∏ l ∈ w879198.v657442 δ, (X - C ((N : ℂ) * l)) ∧
      G.natDegree = (w879198.v657442 δ).card := by
  have hl : (∏ l ∈ w879198.v657442 δ, (X - C ((N : ℂ) * l))) ∈ lifts (Int.castRingHom ℂ) := by
    rw [lifts_iff_coeff_lifts]; intro k
    obtain ⟨z, hz⟩ := w879198.w430933 hA hN hsep k
    exact ⟨z, by rw [hz]; simp⟩
  have hm : (∏ l ∈ w879198.v657442 δ, (X - C ((N : ℂ) * l))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  obtain ⟨G, hG, hd, -⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨G, hG, ?_⟩
  rw [hd, natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

end w235750

section Res
open w581521 Polynomial
variable {n : ℕ} {δ : w427199 n ℚ} {N : ℕ} {A : w427199 n ℤ}

theorem w879198.w307346 (δ : w427199 n ℚ) (N : ℕ) : ∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ)) =
    (((w879198.v657442 δ).val.map (fun μ => (N : ℂ) * μ)).map (fun a => X - C a)).prod := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

theorem w879198.w157141 (hN : 0 < N) {l : ℂ} (hl : l ∈ w879198.v657442 δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ)))) =
      ∏ μ ∈ (w879198.v657442 δ).erase l, ((N : ℂ) * l - N * μ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hinj : Function.Injective (fun μ : ℂ => (N : ℂ) * μ) := mul_right_injective₀ hN'
  rw [w879198.w307346, eval_multiset_prod_X_sub_C_derivative (Multiset.mem_map_of_mem _ hl),
    ← Multiset.map_erase _ hinj, Multiset.map_map, Finset.prod_eq_multiset_prod, Finset.erase_val]
  rfl

theorem w879198.w250621 {l : ℂ} (hl : l ∈ w879198.v657442 δ) : eval ((N : ℂ) * l) (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ))) = 0 := by
  rw [eval_prod]; exact Finset.prod_eq_zero hl (by simp)

theorem w879198.w823926 (hN : 0 < N) {l : ℂ} (hl : l ∈ w879198.v657442 δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ)))) ≠ 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [w879198.w157141 hN hl, Finset.prod_ne_zero_iff]
  intro μ hμ
  rw [sub_ne_zero]
  exact fun e => Finset.ne_of_mem_erase hμ (mul_left_cancel₀ hN' e).symm

theorem w879198.w910817 (hu : ∀ l ∈ w879198.v657442 δ, ‖l‖ = 1) (hN : 0 < N) {l : ℂ} (hl : l ∈ w879198.v657442 δ) :
    ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ))))‖ ≤ (2 * N : ℝ) ^ (w879198.v657442 δ).card := by
  rw [w879198.w157141 hN hl, norm_prod]
  have h1 : (1 : ℝ) ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc ∏ μ ∈ (w879198.v657442 δ).erase l, ‖(N : ℂ) * l - N * μ‖ ≤ ∏ _μ ∈ (w879198.v657442 δ).erase l, (2 * N : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun μ hμ => ?_
        calc ‖(N : ℂ) * l - N * μ‖ ≤ ‖(N : ℂ) * l‖ + ‖(N : ℂ) * μ‖ := norm_sub_le _ _
          _ = 2 * N := by
            rw [norm_mul, norm_mul, hu l hl, hu μ (Finset.mem_of_mem_erase hμ), Complex.norm_natCast]; ring
    _ = (2 * N : ℝ) ^ ((w879198.v657442 δ).erase l).card := Finset.prod_const _
    _ ≤ (2 * N : ℝ) ^ (w879198.v657442 δ).card := pow_le_pow_right₀ h1 (Finset.card_erase_le)

theorem w879198.w957985 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) {l : ℂ} (hl : l ∈ w879198.v657442 δ) :
    w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l = (eval ((N : ℂ) * l) (derivative (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ)))))⁻¹ •
      aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (w879198.v657442 δ).erase l, (X - C ((N : ℂ) * μ))) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S := (w879198.v657442 δ).erase l
  have hb : Lagrange.basis (w879198.v657442 δ) id l = C (∏ μ ∈ S, (l - μ))⁻¹ * ∏ μ ∈ S, (X - C μ) := by
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_inv_distrib]; rfl
  have hc : (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) = C ((N : ℂ) ^ S.card) * ∏ μ ∈ S, (X - C μ) := by
    rw [prod_comp]; simp only [sub_comp, X_comp, C_comp]
    rw [C_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [mul_sub, ← C_mul]
  have hd : eval ((N : ℂ) * l) (derivative (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ)))) = (N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ) := by
    rw [w879198.w157141 hN hl, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun μ _ => by ring
  have hP : ∏ μ ∈ S, (l - μ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun μ hμ => sub_ne_zero.2 (Finset.ne_of_mem_erase hμ).symm
  have hq : aeval (w879198.w685942 δ) (C (N : ℂ) * X) = A.map (Int.cast : ℤ → ℂ) := by
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, w879198.w751243 hA]
  have hbasis : Lagrange.basis (w879198.v657442 δ) id l = C ((N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ))⁻¹ *
      (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) := by
    rw [hb, hc, ← mul_assoc, ← C_mul]
    congr 2
    rw [mul_inv, mul_comm ((N : ℂ) ^ S.card)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN'), mul_one]
  rw [w879198.v424999, hbasis, map_mul, aeval_C, aeval_comp, hq, hd, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem w879198.w920102 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (i j : Fin n) :
    IsIntegral ℤ (aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (w879198.v657442 δ).erase l, (X - C ((N : ℂ) * μ))) i j) :=
  w879198.w713358 (integralClosure ℤ ℂ).toSubring _
    (fun k i j => by
      rw [show A.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix A from rfl, ← map_pow]
      exact isIntegral_algebraMap)
    _ (w879198.w358741 (r := fun μ => (N : ℂ) * μ) fun μ hμ => w879198.w720443 hA (Finset.mem_of_mem_erase hμ)) i j

end Res

section w994873
open w581521 Polynomial
variable {n : ℕ} {δ : w427199 n ℚ} {N : ℕ} {A : w427199 n ℤ}

theorem w879198.v163401 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable)
    (hn : 0 < n) (hu : ∀ l ∈ w879198.v657442 δ, ‖l‖ = 1) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ (2 * N : ℝ) ^ ((w879198.v657442 δ).card * (w879198.v657442 δ).card) ∧
      ∀ l ∈ w879198.v657442 δ, ∀ i j, IsIntegral ℤ ((r : ℂ) * w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l i j) := by
  obtain ⟨G, hG, w779249⟩ := w879198.w476834 hA hN hsep
  have w579870 : (w879198.v657442 δ).card ≠ 0 := (Finset.card_pos.2 (w879198.w646982 δ hsep hn)).ne'
  have hG' : (derivative G).natDegree ≤ (w879198.v657442 δ).card - 1 := by rw [← w779249]; exact natDegree_derivative_le G
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G) w779249.le hG' (Or.inl w579870)
  have w428092 := congrArg (Polynomial.map (Int.castRingHom ℂ)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map, hG] at w428092
  have w036682 : ∀ l ∈ w879198.v657442 δ, ((G.resultant (derivative G) (w879198.v657442 δ).card ((w879198.v657442 δ).card - 1) : ℤ) : ℂ) =
      eval ((N : ℂ) * l) (derivative (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ)))) *
        eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ)) := by
    intro l hl
    have := congrArg (eval ((N : ℂ) * l)) w428092
    rw [eval_add, eval_mul, eval_mul, w879198.w250621 hl, zero_mul, zero_add, eval_C] at this
    rw [this, eq_intCast]
  have w295639 : (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have hgd : (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ))).natDegree = (w879198.v657442 δ).card := by
    rw [natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have w728137 : ((G.resultant (derivative G) (w879198.v657442 δ).card ((w879198.v657442 δ).card - 1) : ℤ) : ℂ) =
      ∏ l ∈ w879198.v657442 δ, eval ((N : ℂ) * l) (derivative (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ)))) := by
    have e1 := resultant_map_map G (derivative G) (w879198.v657442 δ).card ((w879198.v657442 δ).card - 1) (Int.castRingHom ℂ)
    rw [← derivative_map, hG, eq_intCast] at e1
    have e2 := resultant_eq_prod_eval (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ)))
      (derivative (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ)))) ((w879198.v657442 δ).card - 1)
      (by have := natDegree_derivative_le (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ))); rwa [hgd] at this)
      (IsAlgClosed.splits _)
    rw [hgd, w295639.leadingCoeff, one_pow, one_mul] at e2
    rw [← e1, e2]
    have hroots : (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ))).roots = (w879198.v657442 δ).val.map (fun μ => (N : ℂ) * μ) := by
      rw [w879198.w307346, roots_multiset_prod_X_sub_C]
    rw [hroots, Multiset.map_map]
    exact Finset.prod_map_val _ _
  set Res := G.resultant (derivative G) (w879198.v657442 δ).card ((w879198.v657442 δ).card - 1)
  have w221876 : (Res : ℂ) ≠ 0 := by
    rw [w728137, Finset.prod_ne_zero_iff]; exact fun l hl => w879198.w823926 hN hl
  refine ⟨Res.natAbs, Int.natAbs_pos.2 (by exact_mod_cast w221876), ?_, ?_⟩
  · have e : (Res.natAbs : ℝ) = ‖(Res : ℂ)‖ := by rw [Complex.norm_intCast]; push_cast [Nat.cast_natAbs]; rfl
    rw [e, w728137, norm_prod, pow_mul]
    calc ∏ l ∈ w879198.v657442 δ, ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ w879198.v657442 δ, (X - C ((N : ℂ) * μ))))‖
        ≤ ∏ _l ∈ w879198.v657442 δ, (2 * N : ℝ) ^ (w879198.v657442 δ).card :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l hl => w879198.w910817 hu hN hl
      _ = _ := Finset.prod_const _
  · intro l hl i j
    have hQ : IsIntegral ℤ (eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ))) := by
      have h : IsIntegral ℤ ((integralClosure ℤ ℂ).val (aeval (⟨_, w879198.w720443 hA hl⟩ : integralClosure ℤ ℂ) q)) :=
        (aeval (⟨_, w879198.w720443 hA hl⟩ : integralClosure ℤ ℂ) q).2
      rw [← algebraMap_int_eq, eval_map_algebraMap]
      have e := Polynomial.aeval_algHom_apply (integralClosure ℤ ℂ).val (⟨_, w879198.w720443 hA hl⟩ : integralClosure ℤ ℂ) q
      rw [← e] at h
      exact h
    have w137697 : IsIntegral ℤ ((Res : ℂ) * w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) l i j) := by
      have key : ∀ a b c : ℂ, a ≠ 0 → a * b * (a⁻¹ * c) = b * c := fun a b c ha => by field_simp
      rw [w879198.w957985 hA hN hl, Matrix.smul_apply, smul_eq_mul, w036682 l hl, key _ _ _ (w879198.w823926 hN hl)]
      exact hQ.mul (w879198.w920102 hA i j)
    have e : ((Res.natAbs : ℕ) : ℂ) = ((|Res| : ℤ) : ℂ) := by rw [← Int.natCast_natAbs, Int.cast_natCast]
    rcases abs_choice Res with h | h
    · rw [e, h]; exact w137697
    · rw [e, h, Int.cast_neg, neg_mul]; exact w137697.neg

end w994873

section w265480
open w581521
variable {n : ℕ} {L : w148367 n} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem w879198.w439874 (R : w288919 L (K := ℂ) (w879198.T 𝔱)) {c : ℕ} {a : Fin n → ℂ} (ha : a ∈ w879198.T 𝔱) (hz : w873665 L c a)
    (i : Fin R.m) : ∃ k : ℤ, R.α i a = k := by
  by_contra h
  push_neg at h
  have w573381 : R.z i ∈ Module.End.eigenspace (ad L ℂ a).mulVecLin (R.α i a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]; exact ((R.w648953 a ha).2 i).1
  have htop : R.z i ∈ ⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k := by rw [hz]; exact Submodule.mem_top
  have hle : (⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k) ≤
      ⨆ μ, ⨆ (_ : μ ≠ R.α i a), Module.End.eigenspace (ad L ℂ a).mulVecLin μ :=
    iSup₂_le fun k _ => le_iSup₂_of_le (k : ℂ) (fun e => h k e.symm) le_rfl
  have hdis := Module.End.eigenspaces_iSupIndep (ad L ℂ a).mulVecLin (R.α i a)
  exact (R.w314679 i).1 (Submodule.disjoint_def.1 hdis _ w573381 (hle htop))

theorem w879198.w819044 (R : w288919 L (K := ℂ) (w879198.T 𝔱)) {a : Fin n → ℂ} (ha : a ∈ w879198.T 𝔱) :
    ad L ℂ a = ∑ i, R.α i a • R.π i := by
  have key : ∀ y, ad L ℂ a *ᵥ y = (∑ i, R.α i a • R.π i) *ᵥ y := by
    intro y
    obtain ⟨ht, hs⟩ := R.dec y
    have e : y = (y - ∑ i, R.π i *ᵥ y) + ∑ i, R.π i *ᵥ y := by abel
    rw [sum_mulVec]
    conv_lhs => rw [e]
    rw [mulVec_add, (R.w648953 a ha).1 _ ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hs i)
    rw [smul_mulVec, ← hb, mulVec_smul, ((R.w648953 a ha).2 i).1, smul_comm]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem w879198.w221382 (a : Fin n → ℂ) : ad L ℂ (star a) = (ad L ℂ a).map star := by
  ext i j
  simp [ad, Matrix.sum_apply]

theorem w879198.w786746 (hp : (w825663 L ℚ).det ≠ 0) : (w825663 L ℂ)⁻¹ = ((w825663 L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) := by
  apply Matrix.inv_eq_right_inv
  have hk : w825663 L ℂ = (Rat.castHom ℂ).mapMatrix (w825663 L ℚ) := by ext i j; simp [w825663]
  rw [hk, show ((w825663 L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) = (Rat.castHom ℂ).mapMatrix (w825663 L ℚ)⁻¹ from rfl, ← map_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hp), map_one]

theorem w879198.w779923 (R : w288919 L (K := ℂ) (w879198.T 𝔱)) {J : Fin n → ℝ} (hp : J ∈ w715738 L) (hinv : Function.Involutive R.w571971)
    (hst : ∀ i, (R.π i).map star = R.π (R.w571971 i)) (K : Subfield ℂ) (hK : ∀ i j k, R.π i j k ∈ K)
    (c : ℕ) (a : Fin n → ℂ) (ha : a ∈ w879198.T 𝔱) (hz : w873665 L c a) : star a = -a ∧ ∀ j, a j ∈ K := by
  choose k hk using w879198.w439874 R ha hz
  have w895723 : ∀ p r, ad L ℂ a p r ∈ K := by
    intro p r
    rw [w879198.w819044 R ha, Matrix.sum_apply]
    exact K.sum_mem fun i _ => by rw [Matrix.smul_apply, smul_eq_mul, hk]; exact K.mul_mem (intCast_mem K _) (hK i p r)
  refine ⟨?_, ?_⟩
  · apply w304938 hp
    rw [w879198.w221382, w846479, w879198.w819044 R ha]
    have e2 : ∀ i, ((k (R.w571971 i) : ℤ) : ℂ) = -(k i : ℂ) := fun i => by
      rw [← hk, ← hk, ((R.w648953 a ha).2 i).2]
    have term : ∀ i, (starRingEnd ℂ).mapMatrix (R.α i a • R.π i) = ((k i : ℤ) : ℂ) • R.π (R.w571971 i) := by
      intro i; rw [← hst i, hk i]; ext p r
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        smul_eq_mul, map_mul, map_intCast]; rfl
    have rhs : -(∑ i, R.α i a • R.π i) = ∑ i, ((k i : ℤ) : ℂ) • R.π (R.w571971 i) := by
      simp_rw [hk]
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.Involutive.coe_toPerm, e2, neg_smul, neg_neg]
    rw [rhs, show (∑ i, R.α i a • R.π i).map star = (starRingEnd ℂ).mapMatrix (∑ i, R.α i a • R.π i) from rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ => term i
  · have w557112 : (w825663 L ℚ).det ≠ 0 := w084195 hp
    have hC : (w825663 L ℂ).det ≠ 0 := w084195 hp
    have e : a = (w825663 L ℂ)⁻¹ *ᵥ (w825663 L ℂ *ᵥ a) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hC), one_mulVec]
    have w573381 : ∀ q, (w825663 L ℂ *ᵥ a) q ∈ K := by
      intro q
      have h1 : (w825663 L ℂ *ᵥ a) q = Pi.single q 1 ⬝ᵥ w825663 L ℂ *ᵥ a := by rw [single_dotProduct, one_mul]
      rw [h1, w891079, Matrix.trace]
      refine K.sum_mem fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine K.sum_mem fun k _ => K.mul_mem (w879198.w816301 K (fun m => ?_) j k) (w895723 k j)
      rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]
    intro j
    rw [e]
    refine w879198.w956544 K (fun p r => ?_) w573381 j
    rw [w879198.w786746 w557112, Matrix.map_apply]; exact SubfieldClass.ratCast_mem K _

end w265480

section w296332
open w581521 Polynomial
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem w879198.w760282 (δ : w427199 n ℚ) : (minpoly ℚ δ).rootSet ℂ = ↑(w879198.v657442 δ) := by
  ext l; rw [Finset.mem_coe, w879198.w094216, mem_rootSet]
  exact ⟨fun h => h.2, fun h => ⟨minpoly.ne_zero (w879198.int δ), h⟩⟩

theorem w879198.v654092 (hy : w879198.w947202 L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ w715738 L) : 0 < (w879198.v532899 δ).card := by
  by_contra h0
  have hm : (w879198.v532899 δ).card = 0 := by omega
  have hd := w879198.v989340 hy.hs
  have w264725 : ∀ y, y ∈ w879198.T 𝔱 := by
    intro y
    obtain ⟨c, hc⟩ := hd.w395834 y
    have : ∑ i, c i • w879198.w476996 δ (w879198.lam δ i) = 0 := by
      apply Finset.sum_eq_zero; intro i _; exact absurd i.2 (by omega)
    rwa [this, sub_zero] at hc
  have hn := hy.hs.hn
  have h1 : ad L ℂ (Pi.single ⟨0, hn⟩ 1) = 0 := by
    ext i j
    have := congrFun (w879198.w085426 hy.hs (w264725 (Pi.single ⟨0, hn⟩ 1)) (w264725 (Pi.single j 1))) i
    simpa [mulVec_single] using this
  have := congrFun (w128633 hp h1) ⟨0, hn⟩
  simp at this

theorem w879198.w408698 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : w879198.lam δ i ≠ -1 := by
  intro h
  apply w879198.w677503 hy i
  apply w879198.w039000
  rw [w879198.w050949 hy, h, star_neg, star_one]

theorem w879198.w205099 (hy : w879198.w947202 L δ 𝔱) (i : Fin (w879198.v532899 δ).card) : (w879198.lam δ i).im ≠ 0 := by
  intro h0
  have hn := hy.hu _ (w879198.w025532 i)
  have h2 := Complex.normSq_eq_norm_sq (w879198.lam δ i)
  rw [hn, Complex.normSq_apply, h0, mul_zero, add_zero, one_pow] at h2
  have : (w879198.lam δ i).re = 1 ∨ (w879198.lam δ i).re = -1 := by
    have : ((w879198.lam δ i).re - 1) * ((w879198.lam δ i).re + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · exact w879198.w942575 i (Complex.ext (by simpa using h) (by simpa using h0))
  · exact w879198.w408698 hy i (Complex.ext (by simpa using h) (by simpa using h0))

theorem w879198.v888293 (hy : w879198.w947202 L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ w715738 L) :
    Lie.w296332 (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rw [mem_rootSet] at hx
    exact ⟨minpoly ℚ δ, minpoly.monic (w879198.int δ), by rw [← aeval_def]; exact hx.2⟩
  · obtain i : Fin (w879198.v532899 δ).card := ⟨0, w879198.v654092 hy hp⟩
    exact ⟨w879198.lam δ i, w879198.w525248 _ (w879198.w025532 i), w879198.w205099 hy i⟩
  · intro σ a ha
    refine ⟨?_, ?_⟩
    · have hle : IntermediateField.map σ.toRingHom.toRatAlgHom (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) ≤
          IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) := by
        rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
        rintro _ ⟨l, hl, rfl⟩
        apply IntermediateField.subset_adjoin
        rw [w879198.w760282] at hl ⊢
        exact w879198.w873726 σ.toRingHom hl
      exact hle ((IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩)
    · let E : Subfield ℂ := (σ.toRingHom.comp (starRingEnd ℂ)).eqLocusField ((starRingEnd ℂ).comp σ.toRingHom)
      have hE : IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ E.toIntermediateField (fun q => by
          show σ (star (q : ℂ)) = star (σ (q : ℂ)); simp) := by
        rw [IntermediateField.adjoin_le_iff]
        intro l hl
        rw [w879198.w760282] at hl
        have h1 := hy.hu l hl
        have h2 := hy.hu _ (w879198.w873726 σ.toRingHom hl)
        show σ (star l) = star (σ l)
        rw [w879198.w211766 h1, map_inv₀]
        exact (w879198.w211766 h2).symm
      exact hE ha

end w296332

section Main
open w581521 Polynomial

theorem w879198.w566575 {n : ℕ} (u v : Fin n → ℝ) : v337716 (u + v) = v337716 u + v337716 v := by funext i; simp [v337716]
theorem w879198.w683127 {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : v337716 (a • v) = (a : ℂ) • v337716 v := by funext i; simp [v337716]

theorem w879198.v062926 {n : ℕ} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)} (ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a)
    {x : Fin n → ℝ} (hx : x ∈ w398963 𝔱) : w879198.w685942 δ *ᵥ v337716 x = v337716 x := by
  induction hx using Submodule.span_induction with
  | mem v w573381 =>
    obtain ⟨a, ha, rfl⟩ := w573381
    have e : v337716 (w729349 a) = w879198.v083616 a := rfl
    rw [e, w879198.w654371, (ht a).1 ha]
  | zero =>
    have e : v337716 (0 : Fin n → ℝ) = 0 := by funext i; simp [v337716]
    rw [e, mulVec_zero]
  | add u v _ _ hu w573381 => rw [w879198.w566575, mulVec_add, hu, w573381]
  | smul a v _ w573381 => rw [w879198.w683127, mulVec_smul, w573381]

theorem w455395 : w096297 := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, w362383, w853996⟩, ⟨hhom, ⟨N, w986768, w547519⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (w825663 D.L ℚ).det ≠ 0 := w084195 D.mem
  have w633647 : (w825663 D.L ℂ).det ≠ 0 := w084195 D.mem
  obtain ⟨w595136, w557112, A, -, hA, -⟩ := w547519
  have hs : w879198.v568754 D.L δ 𝔱 := ⟨hk, hhom.1, w557112, w853996, w362383, hsep, hreg, hn⟩
  have hxp : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := w879198.v062926 w853996 hadm.2.2
  have hu : ∀ l ∈ w879198.v657442 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, w961853, w573381⟩ := w879198.w603000 δ hl
    exact w879198.v892633 hs x hxp hfix w961853 w573381
  have hy : w879198.w947202 D.L δ 𝔱 := ⟨hs, w633647, hu⟩
  obtain ⟨r, hr0, w858070, w032328⟩ := w879198.v163401 hA w595136 hsep hn hu
  have w795580 : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ w879198.v657442 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => w879198.w525248 μ h
  have hst : ∀ i, (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map star =
      w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ (w879198.w571971 δ i)) := by
    intro i
    rw [show (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map star =
      (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, w879198.w005483 hs _ (w879198.w025532 i),
      w879198.w050949 hy]
    rfl
  refine ⟨w879198.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos w595136 hr0, w879198.v888293 hy D.mem⟩, fun i => ?_, ?_⟩, w795580, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((w879198.v657442 δ).card * (w879198.v657442 δ).card) := by exact_mod_cast w858070
    have hd : (w879198.v657442 δ).card ≤ D.n := by rw [w879198.w680342 δ hsep]; exact     w795580
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((w879198.v657442 δ).card * (w879198.v657442 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨w879198.w141434 _, fun p j => ?_, fun p j => w879198.w731404 _ hK (w879198.w025532 i) p j, fun j => w879198.w226548 _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have w451192 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact w451192.mul (w032328 _ (w879198.w025532 i) p j)
    · have hσ : σ (w879198.lam δ i) ∈ w879198.v532899 δ := by
        refine Finset.mem_erase.2 ⟨fun h => w879198.w942575 i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact w879198.w873726 σ.toRingHom (w879198.w025532 i)
      obtain ⟨j, hj⟩ := w879198.w701297 hσ
      refine ⟨j, ?_⟩
      show (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map σ = w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ j)
      rw [w879198.w005483 hs σ (w879198.w025532 i), ← hj]
  · intro c a ha hz
    exact w879198.w779923 (w879198.R hy) D.mem (fun i => w879198.w576983 hy i) hst _ (fun i p j => w879198.w731404 _ hK (w879198.w025532 i) p j) c a ha hz
  · intro χ hχ
    rw [w879198.w760282, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (w879198.w720443 hA hχ)

end Main

end w581521.w608183
