module

public import P.M91773
public import P.M19577

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem w627997 (q : R) (U : M.Sub Unit) : U.v345744 (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  rw [v345744]
  congr 1
  ext
  simp
theorem w872269 (U : M.Sub Unit) : U.v345744 (fun _ : Unit => 1) = U := by rw [w627997, one_smul, v117787]
theorem w824857 (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    v814383 v U = (U false).v345744 (fun j => v j false) ⊔ (U true).v345744 fun j => v j true := by
  simp [v814383, sup_comm]
theorem w713425 (U : M.Sub Unit) : v814383 (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [v814383] using w872269 U
theorem w031894 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    v814383 (fromCols v v') (Sum.elim U U') = v814383 v U ⊔ v814383 v' U' := by
  simp only [v814383, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem w698447 [DecidableEq ρ] (U : M.Sub Unit) : v814383 (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · exact (v146988 _ (w972527 U).ge).trans (w458927 _ U)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finset.le_sup (f := fun i => v345744 (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i) :) ?_
    refine w972515.2 ⟨x i, v998217.1 hx i, funext fun j => ?_⟩
    simp [one_apply, Pi.single_apply]
end v747052.Sub

theorem w801853.w253398 {R : Type} [CommRing R] {A B : Type} {M : v747052.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : w801853 R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : w801853 R A ι) :
    ∃ e' : w801853 R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | w530411 _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.w530411 b, by simp only [w801853.eval, ha, hb]⟩
  | map t ht _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a.map t ht, by simp only [w801853.eval, ha]⟩
  | w636857 t _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.w636857 t b, by simp only [w801853.eval, ha, hb]⟩

theorem w801853.w006737 {R : Type} [CommRing R] {A : Type} {M : v747052.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : w801853 R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨((w801853.gen a).w530411 (.gen b)).map (fromCols 1 1) ⟨fromRows 1 0, fun _ _ => ?_⟩, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp only [w801853.eval, v747052.Sub.w182493, v747052.Sub.v117787]

namespace v556251
variable {T : v556251} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem w986126 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.w668624 S _ S')

theorem w377411 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.tow738040.w907786 (S ⊔ S') - T.tow738040.w907786 S' := by
  rw [← w629995 ((T.L ι).sup_mem hS hS') hS', v498322, T.w899563, T.w644840 le_sup_right]
  simp

theorem w507113 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.tow738040.w907786 S' ≤ T.tow738040.w907786 S) : S = S' := by
  by_contra w713276
  exact (T.tow738040.w391940 ι (show (⟨S, hS⟩ : T.L ι) < ⟨S', hS'⟩ from le.lt_of_ne w713276)).not_ge h

theorem w919793 (φ : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ S ∈ T.L ι := T.w830435 φ S hS
theorem w293267 (φ : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ S ∈ T.C ι := T.w455080 ι (w919793 φ hS)
theorem w460724 (φ : ℝ) (S : T.Sub ι) : S ≤ T.w247121 φ S := le_sup_left
theorem w523943 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.w247121 φ' S ≤ T.w247121 φ S :=
  sup_le_sup_left (w884251 h w909028) S

theorem w981177 (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.tow738040.w907786 (T.w247121 φ S)) : S ∈ T.L ι := by
  rw [w440715 hS, T.w317171 _ w909028 S hS]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (T.tow738040.w907786 (T.w247121 0 S) - c)) ENNReal.ofReal_ne_top
    (iSup_le fun φ => ?_)
  have le : T.w247121 φ S ≤ T.w247121 0 S := w523943 φ.cast_nonneg S
  have e : T.o.pow ι ⊔ S ⊔ T.w857491 φ (T.o.pow ι) ≤ T.w247121 0 S :=
    sup_le (sup_le (le_sup_of_le_right (w033000 w909028).ge) le_sup_left) (le_sup_right.trans le)
  refine (T.w473026 e _).trans ?_
  have h₀ := w919793 0 hS
  have h₁ := w919793 φ hS
  refine (ENNReal.le_ofReal_iff_toReal_le (w986126 h₀ h₁) (sub_nonneg.2 (h 0))).2 ?_
  refine (w377411 h₀ h₁).trans_le ?_
  rw [sup_eq_left.2 le]
  linarith [h φ]
end v556251

end w357961
