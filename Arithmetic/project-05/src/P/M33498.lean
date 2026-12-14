module
public import P.M48907

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w772755.w969463

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem w177913 {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) :
    v333374 u = (u 0 : K →ₗ[ℚ] K) ∘ₗ v333374 fun j => u j.succ := by
  simp only [v333374, List.ofFn_succ, List.prod_cons]
  rfl

theorem w142392 (u : Fin 0 → Derivation ℚ K K) : v333374 u = LinearMap.id := by
  simp only [v333374, List.ofFn_zero, List.prod_nil]
  rfl

theorem w268675 {m j : ℕ} (h : j < m) (a : Fin j → Fin r) : v333374 (v ∘ a) ∈ w034233 v m :=
  Submodule.subset_span ⟨j, h, a, rfl⟩

theorem w391549 {m n : ℕ} (h : m ≤ n) : w034233 v m ≤ w034233 v n :=
  Submodule.span_mono fun _ ⟨j, hj, a, ha⟩ => ⟨j, hj.trans_le h, a, ha⟩

theorem w349986 (D : Derivation ℚ K K) (k : K) (φ : K →ₗ[ℚ] K) :
    (D : K →ₗ[ℚ] K) ∘ₗ (k • φ) = D k • φ + k • ((D : K →ₗ[ℚ] K) ∘ₗ φ) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, Derivation.coeFn_coe,
    Derivation.leibniz, smul_eq_mul]
  ring

theorem w373192 (b : Fin r) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ w034233 v m) :
    (v b : K →ₗ[ℚ] K) ∘ₗ φ ∈ w034233 v (m + 1) := by
  unfold w034233 at hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, a, rfl⟩ := hx
    have h : v333374 (v ∘ (Fin.cons b a : Fin (j + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ v333374 (v ∘ a) := by
      rw [w177913]
      simp [Function.comp_def]
    rw [← h]
    exact w268675 v (Nat.succ_lt_succ hj) _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | smul k x hx ihx =>
    rw [w349986]
    exact add_mem (Submodule.smul_mem _ _ (w391549 v m.le_succ hx)) (Submodule.smul_mem _ _ ihx)

theorem v986020 {ι : Type} (s : Finset ι) (f : ι → K →ₗ[ℚ] K) (φ : K →ₗ[ℚ] K) :
    (∑ i ∈ s, f i) ∘ₗ φ = ∑ i ∈ s, f i ∘ₗ φ := by
  ext x
  simp [LinearMap.sum_apply]

theorem w847151 {ι : Type} (s : Finset ι) (φ : K →ₗ[ℚ] K) (f : ι → K →ₗ[ℚ] K) :
    φ ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, φ ∘ₗ f i := by
  ext x
  simp [LinearMap.sum_apply, map_sum]

theorem w714506 (c : Fin r → K) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ w034233 v m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ w034233 v (m + 1) := by
  rw [Derivation.coe_sum_linearMap, v986020]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp]
  exact Submodule.smul_mem _ _ (w373192 v b hφ)

def w298223 {m : ℕ} (c : Fin m → Fin r → K) : K →ₗ[ℚ] K :=
  ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (v333374 (v ∘ a) : K →ₗ[ℚ] K)

theorem w443287 {m : ℕ} (c : Fin (m + 1) → Fin r → K) :
    w298223 v c = ∑ b, ∑ a : Fin m → Fin r,
      (c 0 b * ∏ j, c j.succ (a j)) • ((v b : K →ₗ[ℚ] K) ∘ₗ v333374 (v ∘ a)) := by
  rw [w298223, ← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_succ, w177913]
  simp [Function.comp_def]

theorem w576692 {m : ℕ} (c : Fin (m + 1) → Fin r → K) (g : K) :
    ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ (g • w298223 v fun j => c j.succ) =
      (∑ b, ∑ a : Fin m → Fin r, (c 0 b * v b (g * ∏ j, c j.succ (a j))) • (v333374 (v ∘ a) : K →ₗ[ℚ] K)) +
        g • w298223 v c := by
  rw [w443287, w298223, Derivation.coe_sum_linearMap, v986020]
  simp only [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [w847151, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Derivation.coe_smul_linearMap, LinearMap.smul_comp, smul_smul, w349986]
  module

end w439130.V.w564828.w772755.w969463

namespace w439130.V.w564828.w772755.w969463

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem w848812 (m : ℕ) (c : Fin m → Fin r → K) (g : K) :
    (v333374 fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g - g • w298223 v c ∈ w034233 v m := by
  induction m with
  | zero =>
    convert (w034233 v 0).zero_mem
    ext x
    simp [w298223, w142392]
  | succ m ih =>
    have h := add_mem (w714506 v (c 0) (ih (fun j => c j.succ)))
      (Submodule.sum_mem (w034233 v (m + 1)) fun b (_ : b ∈ Finset.univ) =>
        Submodule.sum_mem _ fun (a : Fin m → Fin r) (_ : a ∈ Finset.univ) =>
        Submodule.smul_mem _ (c 0 b * v b (g * ∏ j, c j.succ (a j))) (w268675 v m.lt_succ_self a))
    beta_reduce at h
    rw [LinearMap.comp_sub, w576692] at h
    have hw : (v333374 fun j : Fin (m + 1) => ∑ a, c j a • v a) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ v333374 fun j : Fin m => ∑ a, c j.succ a • v a :=
      w177913 _
    rw [hw, LinearMap.comp_assoc]
    convert h using 1
    abel

end w439130.V.w564828.w772755.w969463

namespace w439130.V.w564828.w772755

theorem v927434 : w997846 := fun _ _ _ _ m v c g => w969463.w848812 v m c g

end w439130.V.w564828.w772755
