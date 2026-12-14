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

namespace w653089

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

theorem w559456 (b : Module.Basis D ℚ L) (z : L) (i : D) :
    b.repr z i = Algebra.trace ℚ L (z * w521933 b i) := by
  have h1 : (w521933 b).traceDual = b := Module.Basis.traceDual_traceDual (b := b)
  have h2 := Module.Basis.traceDual_repr_apply (b := w521933 b) z i
  rw [h1] at h2
  rw [h2, Algebra.traceForm_apply]

theorem w197898 (b : Module.Basis D ℚ L) (x y : L) (i : D) :
    ∑ p, b.repr (x * b p) i * b.repr y p = b.repr (x * y) i := by
  have e := congrArg (fun z => b.repr (x * z) i) (b.sum_repr y)
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul] at e
  rw [← e]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem v010477 (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (c q i : D) :
    b.repr (σ (w521933 b c) * σ (b q)) i = b.repr (σ.symm (w521933 b i) * b q) c := by
  rw [w559456, w559456]
  have : σ (w521933 b c) * σ (b q) * w521933 b i = σ (w521933 b c * b q * σ.symm (w521933 b i)) := by
    simp [map_mul]
  rw [this, Algebra.trace_eq_of_algEquiv]
  congr 1
  ring

end w653089

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w653089.w258434 (S : h.W.M.Sub Unit) (a : L) :
    (h.e Unit S).map (v675756 h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
  rw [← h.e_map]
  apply OrderHomClass.mono (h.e Unit)
  rw [v747052.Sub.v186788]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := v747052.Sub.v501117.1 hx
  rw [w744018, v834731]
  exact S.1.smul_mem a hy

theorem w473148 (S T : h.W.M.Sub Unit) :
    (v747052.Sub.v361912 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.w670872 σ Unit T)).map (w079352 h.b) ≤
      (h.e Unit S).w668941 (h.e Unit T) := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, h.e Unit (S ⊓ h.w670872 σ Unit T) =
      h.e Unit S ⊓ (h.e Unit T).map ((1 : Matrix Unit Unit ℚ) ⊗ₖ w660200 h.b σ) := fun σ => by
    rw [map_inf, h.w136030]
  rw [v747052.Sub.v186788]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := v747052.Sub.v501117.1 hx
  rw [v747052.Sub.v089462] at hy
  have w793224 : ∀ σ : L ≃ₐ[ℚ] L, (fun p => y (p, σ)) ∈ (h.e Unit S).1 := fun σ => by
    have := hy σ; rw [hσ, v747052.Sub.v105341] at this; exact this.1
  have w315501 : ∀ σ : L ≃ₐ[ℚ] L, ∃ w ∈ (h.e Unit T).1,
      v089970 _ ((1 : Matrix Unit Unit ℚ) ⊗ₖ w660200 h.b σ) w = fun p => y (p, σ) := fun σ => by
    have := hy σ; rw [hσ, v747052.Sub.v105341] at this; exact v747052.Sub.v501117.1 this.2
  choose w w381114 hw using w315501
  rw [v747052.Sub.w602357]
  constructor
  · intro k
    have hk : (fun i => v089970 _ (w079352 h.b) y (i, k)) =
        ∑ σ : L ≃ₐ[ℚ] L, v089970 _ (v675756 h.b (σ (w521933 h.b k.2) • (1 : Matrix Unit Unit L))) (fun p => y (p, σ)) := by
      funext i
      simp only [w830422, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨⟨⟩, i⟩ := i
      obtain ⟨⟨⟩, p⟩ := p
      simp [w079352, v675756]
    rw [hk]
    exact Submodule.sum_mem _ fun σ _ =>
      w653089.w258434 h S _ (v747052.Sub.v501117.2 ⟨_, w793224 σ, rfl⟩)
  · rintro ⟨⟨⟩, i⟩
    have hr : (fun k => v089970 _ (w079352 h.b) y (((), i), k)) =
        ∑ σ : L ≃ₐ[ℚ] L, v089970 _ (v675756 h.b (σ.symm (w521933 h.b i) • (1 : Matrix Unit Unit L))) (w σ) := by
      funext k
      obtain ⟨⟨⟩, c⟩ := k
      simp only [w830422, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hyw : ∀ p, y (p, σ) = ∑ q, ((1 : Matrix Unit Unit ℚ) ⊗ₖ w660200 h.b σ) p q • w σ q := fun p => by
        rw [← congrFun (hw σ) p, w830422]
      simp_rw [hyw, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      obtain ⟨⟨⟩, q⟩ := q
      rw [Fintype.sum_prod_type]
      simp only [Fintype.univ_unit, Finset.sum_singleton, w079352, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul, w660200, v675756, Matrix.smul_apply, smul_eq_mul, mul_one]
      rw [w653089.w197898, w653089.v010477]
    rw [hr]
    exact Submodule.sum_mem _ fun σ _ =>
      w653089.w258434 h T _ (v747052.Sub.v501117.2 ⟨_, w381114 σ, rfl⟩)

end w883580.Field.w190027
