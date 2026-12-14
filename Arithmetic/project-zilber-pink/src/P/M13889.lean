module

public import P.M68708
public import P.M24769

@[expose] public section

open Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w670103
open ProbabilityTheory MeasureTheory

section lattice
variable {L : Type*} [Lattice L] [IsModularLattice L] {U V K T : L}

theorem w241182 : (U ⊔ K ⊓ T) ⊓ T ≤ U ⊓ T ⊔ K := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
  exact sup_le (le_sup_of_le_right inf_le_left) le_sup_left

theorem w955784 (h : K ⊓ (U ⊔ V) ≤ T) : (U ⊔ K) ⊓ (V ⊓ T ⊔ K) ≤ U ⊓ T ⊔ K := by
  rw [inf_comm, sup_comm (V ⊓ T), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_sup_right (le_trans ?_ (sup_le_sup_left (inf_le_left (b := U ⊔ V)) _))
  calc V ⊓ T ⊓ (U ⊔ K) ≤ (U ⊔ K) ⊓ (U ⊔ V) ⊓ T :=
        le_inf (le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans le_sup_right)))
          (inf_le_left.trans inf_le_right)
    _ = U ⊓ T ⊔ K ⊓ (U ⊔ V) := by
        rw [sup_inf_assoc_of_le _ le_sup_left, sup_comm U]
        exact (sup_inf_assoc_of_le _ h).trans (sup_comm _ _)
end lattice

section len
variable (M : w924590.{0} ℚ) {X Y K T : M.tov747052.Sub Unit}

theorem w464834 (hK : K ≤ X) (hX : X ≤ Y) {s t : ℝ} (hY : M.rel Y K ≤ ENNReal.ofReal s)
    (ht : 0 ≤ t) (hX' : M.rel X K = ENNReal.ofReal t) :
    M.rel Y X ≤ ENNReal.ofReal (s - t) := by
  have e := M.rel_add hK hX
  rw [hX'] at e
  rw [ENNReal.ofReal_sub _ ht]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (by rwa [← e])

theorem w957490 (h : K ⊓ X ≤ T) : M.rel X K = M.rel X T + M.rel (X ⊓ T) K := by
  rw [← M.w961613 X K, M.rel_add (le_inf inf_le_left ((inf_comm X K).trans_le h)) inf_le_left,
    M.w961613, M.v518576 (by simp [inf_left_comm, inf_comm] : X ⊓ T ⊓ (X ⊓ K) = X ⊓ T ⊓ K)]
end len

theorem w720853 {C R : Type} (r : w879198 C R) (τ : Tag R) (u : Tag C) : 0 ≤ r.v122109 τ u :=
  NNReal.coe_nonneg _

theorem w511969 {C R : Type} {r : w879198 C R} (hs : r.w633124) (τ : R) (u : C) (c d : ℝ) :
    r.v122109 ⟨τ, d⟩ ⟨u, c⟩ = Real.exp (c - d) * r.v122109 ⟨τ, 0⟩ ⟨u, 0⟩ := by
  have e : ∀ {D : Type} (w : D) (x : ℝ),
      (fun _ : Unit => (⟨w, x⟩ : Tag D)) = Tag.up x ∘ fun _ => ⟨w, 0⟩ :=
    fun _ x => funext fun _ => Tag.ext rfl (zero_add x).symm
  simp only [w141786.v122109]
  rw [e u c, hs.col, e τ d, hs.row, sub_eq_add_neg, Real.exp_add]
  ring

theorem w330155 {C R : Type} {r : w879198 C R} (ρ : w256928 r) {u : ℝ → Tag C}
    {τ : ℝ → Tag R} {c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y ≥ (0 : ℝ), r.v122109 (τ y) (u y) ≤ Real.exp (c - y * δ)) :
    ρ.M.w623087 atTop (fun y => ρ.U (u y)) fun y => ρ.K (τ y) := by
  have hf : Tendsto (fun y : ℝ => c - y * δ) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left _ c
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ))
  refine w924590.w623087.w848808 (f := fun y => ENNReal.ofReal (Real.exp (c - y * δ))) ?_ ?_
  · simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hf)
  · filter_upwards [eventually_ge_atTop 0] with y hy
    exact (ρ.w955926 _ _).trans_le (ENNReal.ofReal_le_ofReal (h y hy))

theorem w779603 (σ b : ℝ) : 0 ≤ w051151 σ b :=
  measureReal_nonneg

theorem w404047 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (w051151 σ) (𝓝[>] b) (𝓝 (w051151 σ b)) := by
  have hc : w051151 σ = fun x => 1 - cdf (gaussianReal 0 1) (x / σ) := by
    ext x
    have hs : {z : ℝ | x ≤ σ * z} = (Iio (x / σ))ᶜ := by
      ext z; simp [div_le_iff₀ hσ, mul_comm]
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    rw [w051151, hs, probReal_compl_eq_one_sub measurableSet_Iio, cdf_eq_real,
      measureReal_congr Iio_ae_eq_Iic]
  have := ((cdf (gaussianReal 0 1)).right_continuous (b / σ)).comp (x := b) (s := Ioi b)
    (continuous_id.div_const σ).continuousWithinAt
    fun x (hx : b < x) => div_le_div_of_nonneg_right hx.le hσ.le
  rw [hc]
  exact tendsto_const_nhds.sub this.tendsto

end w357961.v174784.w670103
