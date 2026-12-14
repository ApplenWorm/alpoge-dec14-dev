module
public import P.M07066
public import P.M85910
public import P.M83657

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace w883580.Field.w190027
open w357961 w357961.w080701 w903466 w883580.Field

namespace w536280

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {W : Type} [AddCommGroup W] [Module ℚ W]

theorem w736659 (b : Module.Basis D ℚ L) (a : L) (z : Unit × D → W) (p : Unit × D) :
    v089970 W (v675756 b (a • (1 : Matrix Unit Unit L))) z p = ∑ i : D, b.repr (a * b i) p.2 • z ((), i) := by
  rw [w830422, Fintype.sum_prod_type]
  simp [v675756]

theorem w639468 (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (p : Unit × D) (σ : L ≃ₐ[ℚ] L) :
    v089970 W (v384309 b) x (p, σ) = ∑ i : D, ∑ c : D, b.repr (σ (b c) * b i) p.2 • x (((), i), ((), c)) := by
  rw [w830422, Fintype.sum_prod_type]
  simp [v384309, Fintype.sum_prod_type]

theorem w004917 (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (z : L) (p : D) :
    ∑ q : D, b.repr (σ (b q)) p * b.repr z q = b.repr (σ z) p := by
  symm
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_rat_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem w358372 (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => v089970 W (v384309 b) x (r, σ)) =
      ∑ c : D, v089970 W (v675756 b (σ (b c) • (1 : Matrix Unit Unit L))) (fun i => x (i, ((), c))) := by
  funext p
  rw [w639468, Finset.sum_apply]
  simp only [w736659]
  exact Finset.sum_comm

theorem w774589 (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => v089970 W (v384309 b) x (r, σ)) =
      v089970 W ((1 : Matrix Unit Unit ℚ) ⊗ₖ w660200 b σ)
        (∑ i : D, v089970 W (v675756 b (σ.symm (b i) • (1 : Matrix Unit Unit L))) (fun k => x (((), i), k))) := by
  funext ⟨⟨⟩, p⟩
  rw [w639468, w830422, Fintype.sum_prod_type]
  simp only [Fintype.univ_punit, Finset.sum_singleton, Finset.sum_apply, w736659,
    Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, w660200, Finset.smul_sum, smul_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul, w004917, map_mul, AlgEquiv.apply_symm_apply, mul_comm]

end w536280

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

namespace w536280

theorem w807979 (S : h.W.M.Sub Unit) (a : L) : S.map (a • (1 : Matrix Unit Unit L)) ≤ S := by
  rw [v747052.Sub.v186788]
  intro v w573381
  obtain ⟨u, hu, rfl⟩ := v747052.Sub.v501117.1 w573381
  rw [w744018, v834731]
  exact S.1.smul_mem a hu

theorem w338287 (S : h.W.M.Sub Unit) (a : L) {z} (hz : z ∈ (h.e Unit S).1) :
    v089970 _ (v675756 h.b (a • (1 : Matrix Unit Unit L))) z ∈ (h.e Unit S).1 := by
  have hle : (h.e Unit S).map (v675756 h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
    rw [← h.e_map]
    exact OrderHomClass.mono (h.e Unit) (w807979 h S a)
  exact v747052.Sub.v186788.1 hle (v747052.Sub.v501117.2 ⟨z, hz, rfl⟩)

end w536280

theorem w385796 (S T : h.W.M.Sub Unit) :
    ((h.e Unit S).w668941 (h.e Unit T)).map (v384309 h.b) ≤
      v747052.Sub.v361912 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.w670872 σ Unit T) := by
  rw [v747052.Sub.v186788]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  obtain ⟨hcol, w908846⟩ := v747052.Sub.w602357.1 hx
  refine v747052.Sub.v089462.2 fun σ => ?_
  rw [map_inf, v747052.Sub.v105341, h.w136030]
  refine ⟨?_, ?_⟩
  · rw [w536280.w358372]
    exact Submodule.sum_mem _ fun c _ => w536280.w338287 h S _ (hcol ((), c))
  · rw [w536280.w774589]
    exact v747052.Sub.v501117.2
      ⟨_, Submodule.sum_mem _ fun i _ => w536280.w338287 h T _ (w908846 ((), i)), rfl⟩

end w883580.Field.w190027
