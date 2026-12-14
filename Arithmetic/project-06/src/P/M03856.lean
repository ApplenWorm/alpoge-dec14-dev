module

public import P.M99404
import P.M01027

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

open w142066 in
theorem v635372 (F : Flat) {S C : Type} {𝒰 : Filter S} [𝒰.NeBot] {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ)) {u : C → ∀ σ, v879065 (𝒜 σ)} (hu : w023300 𝒰 u) {c₀ : C}
    (h₀ : ∀ᶠ σ in 𝒰, (u c₀ σ).w712604) {h s : ℝ} (hh : 0 < h) (hs : h < s) {w156232 w398963 : w879198 C Unit}
    (w391041 : w180259 F 𝒰 h u (fun _ σ => v879065.v425603 (𝒜 σ)) w156232) (w357067 : w180259 F 𝒰 s u (fun _ σ => v879065.v425603 (𝒜 σ)) w398963)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    (Fintype.card ρ : ℝ) ≤ w398963.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v +
      (Fintype.card ρ : ℝ) ^ (1 - h / s) *
        ((w156232.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) -
          w156232.N (fun _ : ρ => ⟨(), 0⟩) a v) ^ (h / s) := by
  classical
  have hs0 := hh.trans hs
  have hD : (0 : ℝ) ≤ w156232.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      w156232.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := w156232.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun w713276 => hi (Matrix.one_apply_ne w713276)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact add_nonneg (NNReal.coe_nonneg _) (mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hD _))
  refine v722247 (div_pos hh hs0) fun p hp => ?_
  have hp0 := hD.trans_lt hp
  have hB := w391041 (fun _ : ρ => ⟨(), 0⟩) a v
  have hY := w391041 (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)
  have hBs := w357067 (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v
  have hw : ∀ x : ℝ, s * (h / s * x) = h * x := fun x => by field_simp
  simp only [hw] at hBs
  have hR : Tendsto (fun σ => ∑ i, (u (a i).c σ).w570589) 𝒰 (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => hu (a i).c
  have hG : Tendsto (fun σ => s + Real.pi * ∑ i, (u (a i).c σ).w570589) 𝒰 (𝓝 s) := by
    simpa using (hR.const_mul Real.pi).const_add s
  refine w752632 (w146577 := w156232.N (fun _ : ρ => ⟨(), 0⟩) a v) hh hs0 (by exact_mod_cast Fintype.card_pos) hp0
    fun n => ?_
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    (tendsto_const_nhds.div hG hs0.ne').rexp) (w880375 hh hs0 _ p n hR hG hBs hB) ?_
  filter_upwards [hA, h₀, (hY.sub hB).eventually_lt_const hp] with σ hσ w618899 hlt
  refine w761198 F (fun i => (u (a i).c σ).up (h * (a i).h)) v hh hs.le
    (sum_nonneg fun i _ => v879065.w806102 _)
    (fun i => single_le_sum (f := fun i => (u (a i).c σ).w570589) (fun i _ => v879065.w806102 _) (mem_univ i)) le_rfl hp0
    (by simp) (by simp) ?_ (sub_lt_iff_lt_add'.1 hlt).le n
  rintro (i | r)
  exacts [v879065.w671985.v419109 _, w618899.2.up (mul_zero h).ge]

end w357961.v174784
