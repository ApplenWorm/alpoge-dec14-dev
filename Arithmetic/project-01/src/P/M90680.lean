import P.M99354
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace w675311.w776185.w413276
variable {n r : ℕ}

theorem w002699 (y : Fin r → E n) (i : Fin r) : v804236 (v569708 y) i = y i := by
  funext j; simp only [v804236, v569708, Equiv.symm_apply_apply]
theorem w725632 (y : E (r * n)) : v569708 (fun i => v804236 y i) = y := by
  funext a; simp only [v804236, v569708, Prod.mk.eta, Equiv.apply_symm_apply]
theorem w665959 (i i' : Fin r) (j : Fin n) (c : ℂ) :
    v804236 (Pi.single (finProdFinEquiv (i', j)) c : E (r * n)) i = if i = i' then Pi.single j c else 0 := by
  funext k
  by_cases h : i = i' <;> simp [v804236, Pi.single_apply, h]

def w656176 (f : Fin r → E n → E n) : E (r * n) → E (r * n) := fun z => v569708 fun i => f i (v804236 z i)

section
variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
def w066048 (i : Fin r) : E (r * n) →L[𝕜] E n := ContinuousLinearMap.pi fun j => .proj (finProdFinEquiv (i, j))
def w778375 : (Fin r → E n) →L[𝕜] E (r * n) := ContinuousLinearMap.pi fun a =>
  (ContinuousLinearMap.proj (finProdFinEquiv.symm a).2 : E n →L[𝕜] ℂ) ∘L .proj (finProdFinEquiv.symm a).1
variable {𝕜}
def w683382 (A : Fin r → E n →L[𝕜] E n) : E (r * n) →L[𝕜] E (r * n) := w778375 𝕜 ∘L ContinuousLinearMap.pi fun i => A i ∘L w066048 𝕜 i
theorem w001122 (A : Fin r → E n →L[𝕜] E n) (w : E (r * n)) : w683382 A w = v569708 fun i => A i (v804236 w i) := rfl
theorem w909266 {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, DifferentiableAt 𝕜 (f i) (v804236 z i)) :
    HasFDerivAt (w656176 f) (w683382 fun i => fderiv 𝕜 (f i) (v804236 z i)) z :=
  (w778375 𝕜).hasFDerivAt.comp z (hasFDerivAt_pi.2 fun i => HasFDerivAt.comp z (h i).hasFDerivAt (w066048 𝕜 i).hasFDerivAt)
theorem w471955 {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt 𝕜 ∞ (f i) (v804236 z i)) : ContDiffAt 𝕜 ∞ (w656176 f) z :=
  (w778375 𝕜).contDiff.contDiffAt.comp z (contDiffAt_pi.2 fun i => ContDiffAt.comp z (h i) (w066048 𝕜 i).contDiff.contDiffAt)
theorem w684289 (A B : Fin r → E n →L[𝕜] E n) : w683382 A ∘L w683382 B = w683382 fun i => A i ∘L B i := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, w001122, w002699]
end

theorem w556394 (A : Fin r → E n →L[ℝ] E n) : v034485 (w683382 A) = w683382 fun i => v034485 (A i) :=
  ContinuousLinearMap.ext fun _ => funext fun _ => rfl

def w169351 : Fin (r * n) ≃ Fin n × Fin r := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
def w236842 (g : Fin r → w427199 n) : w427199 (r * n) := (blockDiagonal g).submatrix w169351 w169351
theorem w863049 (g : Fin r → w427199 n) (i i' : Fin r) (j j' : Fin n) :
    w236842 g (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = if i = i' then g i j j' else 0 := by
  simp only [w236842, w169351, submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    blockDiagonal_apply]
theorem w998172 (A : Fin r → E n →L[ℝ] E n) : v511422 (w683382 A) = w236842 fun i => v511422 (A i) := by
  ext a b
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [w863049]
  show v804236 (w683382 A (Pi.single _ 1)) i j = _
  rw [w001122, w002699, w665959]
  by_cases h : i = i' <;> simp [h, v511422]
theorem w029749 (A : Fin r → E n →L[ℝ] E n) (g : Fin r → w427199 n) : pull (w683382 A) (w236842 g) = w236842 fun i => pull (A i) (g i) := by
  unfold pull
  rw [w998172]
  unfold w236842
  rw [transpose_submatrix, ← submatrix_map, submatrix_mul_equiv, submatrix_mul_equiv, blockDiagonal_transpose,
    blockDiagonal_map _ _ (map_zero _), ← blockDiagonal_mul, ← blockDiagonal_mul]
theorem w839663 (g : Fin r → w427199 n) (w v : E (r * n)) : w ⬝ᵥ w236842 g *ᵥ v = ∑ i, v804236 w i ⬝ᵥ g i *ᵥ v804236 v i := by
  simp only [dotProduct, mulVec]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [w863049, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl
theorem w726607 (g : Fin r → w427199 n) (w : E (r * n)) : w671236 (w236842 g) w = ∑ i, w671236 (g i) (v804236 w i) := by
  unfold w671236
  rw [w839663, Complex.re_sum]
  rfl
theorem w944955 {g : Fin r → w427199 n} (h : ∀ i, (g i).PosDef) : (w236842 g).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold w236842 IsHermitian
    rw [conjTranspose_submatrix, blockDiagonal_conjTranspose, funext fun i => (h i).1.eq]
  · rw [w839663]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    exact Finset.sum_pos' (fun l _ => (h l).posSemidef.dotProduct_mulVec_nonneg (v804236 x l))
      ⟨i, Finset.mem_univ _, (h i).dotProduct_mulVec_pos (x := v804236 x i) fun e => ha (congrFun e j)⟩

def w721260 : (Fin r → E n) ≃ₜ E (r * n) where
  toFun := v569708
  invFun y := fun i => v804236 y i
  left_inv y := funext (w002699 y)
  right_inv := w725632
  continuous_toFun := (w778375 ℂ).continuous
  continuous_invFun := continuous_pi fun i => (w066048 ℂ i).continuous

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (π : Y ≃ₜ (Fin r → X))
def w516496 (c : Fin r → w289150 n X) (c' : w289150 (r * n) Y) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = v569708 fun i => c i (π y i)
def mk (c : Fin r → w289150 n X) : w289150 (r * n) Y :=
  π.transOpenPartialHomeomorph ((OpenPartialHomeomorph.pi c).transHomeomorph w721260)
theorem w976568 (c : Fin r → w289150 n X) : w516496 π c (mk π c) :=
  ⟨Set.ext fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩, fun _ _ => rfl⟩

variable {π} {c d : Fin r → w289150 n X} {c' d' : w289150 (r * n) Y} {y : Y}
theorem w516496.v509008 (h : w516496 π c c') : y ∈ c'.source ↔ ∀ i, π y i ∈ (c i).source := by rw [h.1]; rfl
theorem w516496.at (h : w516496 π c c') (hy : y ∈ c'.source) (i : Fin r) : v804236 (c' y) i = c i (π y i) := by rw [h.2 y hy, w002699]
theorem w516496.ev (h : w516496 π c c') (hy : y ∈ c'.source) {P : Fin r → E n → Prop} (hP : ∀ i, ∀ᶠ z in 𝓝 (c i (π y i)), P i z) :
    ∀ᶠ z in 𝓝 (c' y), ∃ x ∈ c'.source, z = c' x ∧ ∀ i, P i (c i (π x i)) := by
  have e : ∀ i, ∀ᶠ z in 𝓝 (c' y), P i (v804236 z i) := fun i =>
    ((w066048 ℂ i).continuous.tendsto' _ _ (h.at hy i)).eventually (hP i)
  filter_upwards [c'.open_target.mem_nhds (c'.map_source hy), eventually_all.2 e] with z hz hz'
  refine ⟨_, c'.map_target hz, (c'.right_inv hz).symm, fun i => ?_⟩
  rw [← h.at (c'.map_target hz), c'.right_inv hz]
  exact hz' i
theorem w516496.w683317 (h : w516496 π c c') (h' : w516496 π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source) :
    d' ∘ c'.symm =ᶠ[𝓝 (c' y)] w656176 fun i => d i ∘ (c i).symm := by
  filter_upwards [h.ev hy (P := fun _ _ => True) fun _ => Eventually.of_forall fun _ => trivial,
    (c'.continuousAt_symm (c'.map_source hy)).preimage_mem_nhds (d'.open_source.mem_nhds (by rwa [c'.left_inv hy]))] with z hz hz'
  obtain ⟨x, hx, rfl, -⟩ := hz
  show d' (c'.symm (c' x)) = v569708 fun i => d i ((c i).symm (v804236 (c' x) i))
  rw [h'.2 _ hz', c'.left_inv hx]
  exact congrArg v569708 (funext fun i => by rw [h.at hx, (c i).left_inv (h.v509008.1 hx i)])
theorem w516496.v159054 (h : w516496 π c c') (h' : w516496 π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source)
    (hd : ∀ i, DifferentiableAt ℂ (d i ∘ (c i).symm) (c i (π y i))) :
    DifferentiableAt ℂ (d' ∘ c'.symm) (c' y) ∧ v159054 c' d' (c' y) = w683382 fun i => v159054 (c i) (d i) (c i (π y i)) := by
  simp only [← h.at hy] at hd ⊢
  exact ⟨((w909266 hd).congr_of_eventuallyEq (h.w683317 h' hy hy')).differentiableAt,
    ((w909266 fun i => (hd i).restrictScalars ℝ).congr_of_eventuallyEq (h.w683317 h' hy hy')).fderiv⟩

variable [ChartedSpace (E n) X] [ChartedSpace (E (r * n)) Y]
  (w528749 : ∀ y, w516496 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (h : w516496 π c c') (hc : ∀ i, w660551 (c i))
include w528749 h hc
theorem w499379 : w660551 c' := fun x₀ x hx =>
  have q := fun i => hc i (π x₀ i) (π x i) ⟨h.v509008.1 hx.1 i, (w528749 x₀).v509008.1 hx.2 i⟩
  ⟨(h.v159054 (w528749 x₀) hx.1 hx.2 fun i => (q i).1).1, ((w528749 x₀).v159054 h hx.2 hx.1 fun i => (q i).2).1⟩
theorem w742965 (hy : y ∈ c'.source) : toP c' (c' y) = w683382 (fun i => toP (c i) (c i (π y i))) ∧
    w255332 c' (c' y) = w683382 fun i => w255332 (c i) (c i (π y i)) := by
  have q := fun i => hc i (π y i) (π y i) ⟨h.v509008.1 hy i, mem_chart_source _ _⟩
  have e := fun i => (c i).left_inv (h.v509008.1 hy i)
  simp only [toP, w255332, c'.left_inv hy, e]
  exact ⟨(h.v159054 (w528749 y) hy (mem_chart_source _ _) fun i => (q i).1).2,
    ((w528749 y).v159054 h (mem_chart_source _ _) hy fun i => (q i).2).2⟩
end w675311.w776185.w413276
