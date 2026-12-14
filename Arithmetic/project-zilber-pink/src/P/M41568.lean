module
public import P.M73159

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace w883580.Field
open w357961

namespace w452763


variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

def w558945 (W : Type) [AddCommGroup W] [Module ℚ W] : Matrix D D ℚ →ₐ[ℚ] Module.End ℚ (D → W) where
  toFun t := v089970 W t
  map_one' := w115685
  map_mul' s t := w108821 s t
  map_zero' := w603256
  map_add' s t := w515163 s t
  commutes' r := by
    show v089970 W (algebraMap ℚ (Matrix D D ℚ) r) = algebraMap ℚ (Module.End ℚ (D → W)) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, w064716, w115685]
    rfl

def w480386 (_b : Module.Basis D ℚ L) (W : Type) : Type := D → W

variable (W : Type) [AddCommGroup W] [Module ℚ W]

instance : AddCommGroup (w480386 b W) := inferInstanceAs (AddCommGroup (D → W))

instance : Module ℚ (w480386 b W) := inferInstanceAs (Module ℚ (D → W))

def w192934 : L →+* Module.End ℚ (w480386 b W) :=
  ((w558945 (D := D) W).comp (Algebra.leftMulMatrix b)).toRingHom

instance : Module L (w480386 b W) := Module.compHom (w480386 b W) (w192934 b W)

variable {W}

theorem v050755 (a : L) (y : w480386 b W) :
    a • y = (v089970 W (Algebra.leftMulMatrix b a) (y : D → W) : D → W) := rfl

instance : IsScalarTower ℚ L (w480386 b W) where
  smul_assoc q a y := by
    show v089970 W (Algebra.leftMulMatrix b (q • a)) (y : D → W) = q • v089970 W (Algebra.leftMulMatrix b a) y
    rw [map_smul]
    exact w744018 (W := W) q _ (y : D → W)

variable (W) in
def v431274 (κ : Type) : (κ → w480386 b W) ≃ₗ[ℚ] (κ × D → W) where
  toFun x p := (x p.1 : D → W) p.2
  invFun y k := (fun c => y (k, c) : D → W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem w852597 {κ : Type} (x : κ → w480386 b W) (k : κ) (c : D) :
    v431274 b W κ x (k, c) = (x k : D → W) c := rfl

theorem w375009 {ι : Type} (s : Finset ι) (f : ι → w480386 b W) (c : D) :
    ((∑ i ∈ s, f i : w480386 b W) : D → W) c = ∑ i ∈ s, (f i : D → W) c :=
  Finset.sum_apply c s f

theorem w476477 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (x : κ → w480386 b W) :
    v431274 b W κ' (v089970 (w480386 b W) t x) = v089970 W (v675756 b t) (v431274 b W κ x) := by
  funext p
  obtain ⟨k, c⟩ := p
  rw [w852597, w830422, w830422, Fintype.sum_prod_type, w375009]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (∑ c', Algebra.leftMulMatrix b (t k i) c c' • (x i : D → W) c') = _
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem w299339 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (x : κ → w480386 b W) :
    v089970 (w480386 b W) (a • (1 : Matrix κ κ L)) x = a • x := by
  rw [w744018, v834731]

def w451605 {κ : Type} (S : Submodule L (κ → w480386 b W)) : Submodule ℚ (κ × D → W) :=
  (S.restrictScalars ℚ).map (v431274 b W κ : (κ → w480386 b W) →ₗ[ℚ] (κ × D → W))

theorem w219356 {κ : Type} {S : Submodule L (κ → w480386 b W)} {y : κ × D → W} :
    y ∈ w451605 b S ↔ (v431274 b W κ).symm y ∈ S := by
  rw [w451605, Submodule.mem_map_equiv, Submodule.restrictScalars_mem]

theorem w393891 {κ : Type} {S T : Submodule L (κ → w480386 b W)} :
    w451605 b S ≤ w451605 b T ↔ S ≤ T := by
  constructor
  · intro h x hx
    have hy : v431274 b W κ x ∈ w451605 b S := by
      rw [w219356, LinearEquiv.symm_apply_apply]; exact hx
    have := h hy
    rwa [w219356, LinearEquiv.symm_apply_apply] at this
  · intro h y hy
    rw [w219356] at hy ⊢
    exact h hy

theorem w359430 {κ : Type} (S T : Submodule L (κ → w480386 b W)) :
    w451605 b (S ⊓ T) = w451605 b S ⊓ w451605 b T := by
  ext y
  simp only [Submodule.mem_inf, w219356]

theorem w699898 {κ : Type} (S T : Submodule L (κ → w480386 b W)) :
    w451605 b (S ⊔ T) = w451605 b S ⊔ w451605 b T := by
  have h : (S ⊔ T).restrictScalars ℚ = S.restrictScalars ℚ ⊔ T.restrictScalars ℚ :=
    map_sup (Submodule.restrictScalarsLatticeHom ℚ L (κ → w480386 b W)) S T
  rw [w451605, w451605, w451605, h, Submodule.map_sup]

theorem w656799 {κ : Type} : w451605 b (⊥ : Submodule L (κ → w480386 b W)) = ⊥ := by
  ext y
  rw [w219356, Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

theorem w699363 {κ : Type} : w451605 b (⊤ : Submodule L (κ → w480386 b W)) = ⊤ := by
  ext y
  simp only [w219356, Submodule.mem_top]

theorem w889488 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ → w480386 b W)) :
    w451605 b (S.map (v089970 (w480386 b W) t)) = (w451605 b S).map (v089970 W (v675756 b t)) := by
  ext y
  rw [w219356, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨v431274 b W κ x, ?_, ?_⟩
    · rw [w219356, LinearEquiv.symm_apply_apply]; exact hx
    · rw [← w476477, hxy, LinearEquiv.apply_symm_apply]
  · rintro ⟨z, hz, hzy⟩
    rw [w219356] at hz
    refine ⟨(v431274 b W κ).symm z, hz, ?_⟩
    rw [← hzy, LinearEquiv.eq_symm_apply, w476477, LinearEquiv.apply_symm_apply]

theorem w645800 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ' → w480386 b W)) :
    w451605 b (S.comap (v089970 (w480386 b W) t)) = (w451605 b S).comap (v089970 W (v675756 b t)) := by
  ext y
  rw [w219356, Submodule.mem_comap, Submodule.mem_comap, w219356]
  have h : (v431274 b W κ').symm (v089970 W (v675756 b t) y) = v089970 (w480386 b W) t ((v431274 b W κ).symm y) := by
    rw [LinearEquiv.symm_apply_eq, w476477, LinearEquiv.apply_symm_apply]
  rw [h]

def w530398 {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (v089970 W (v675756 b (a • (1 : Matrix κ κ L)))) ≤ S) : Submodule L (κ → w480386 b W) where
  carrier := {x | v431274 b W κ x ∈ S}
  add_mem' := by
    intro x y hx hy
    show v431274 b W κ (x + y) ∈ S
    rw [map_add]; exact S.add_mem hx hy
  zero_mem' := by
    show v431274 b W κ 0 ∈ S
    rw [map_zero]; exact S.zero_mem
  smul_mem' := by
    intro a x hx
    show v431274 b W κ (a • x) ∈ S
    rw [← w299339, w476477]
    exact h a (Submodule.mem_map_of_mem hx)

theorem w047506 {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (v089970 W (v675756 b (a • (1 : Matrix κ κ L)))) ≤ S) : w451605 b (w530398 b S h) = S := by
  ext y
  rw [w219356]
  show v431274 b W κ ((v431274 b W κ).symm y) ∈ S ↔ y ∈ S
  rw [LinearEquiv.apply_symm_apply]

end w452763

end w883580.Field
