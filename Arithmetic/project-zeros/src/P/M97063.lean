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
  show U.map _ = _
  congr 1
  ext
  simp
theorem w872269 (U : M.Sub Unit) : U.v345744 (fun _ : Unit => 1) = U := by rw [w627997, one_smul, v117787]
theorem w824857 (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    v814383 v U = (U false).v345744 (fun j => v j false) ⊔ (U true).v345744 fun j => v j true := by
  simp only [v814383, Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, sup_comm]
theorem w713425 (U : M.Sub Unit) : v814383 (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [v814383] using w872269 U
theorem w031894 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    v814383 (fromCols v v') (Sum.elim U U') = v814383 v U ⊔ v814383 v' U' := by
  rw [v814383, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem w698447 [DecidableEq ρ] (U : M.Sub Unit) : v814383 (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := w972515.1 hx
    refine v998217.2 fun j => ?_
    rcases eq_or_ne j i with rfl | h
    · simpa using hw
    · convert U.1.zero_mem using 1
      funext
      simp [h]
  · have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]
    exact e ▸ Submodule.sum_mem _ fun i _ =>
      Finset.le_sup (f := fun i => v345744 (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i)
        (w972515.2 ⟨x i, v998217.1 hx i, rfl⟩)
end v747052.Sub

theorem w801853.w253398 {R : Type} [CommRing R] {A B : Type} {M : v747052.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : w801853 R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : w801853 R A ι) :
    ∃ e' : w801853 R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | w530411 _ _ ih₁ ih₂ =>
    exact ⟨.w530411 ih₁.choose ih₂.choose, by simp only [w801853.eval, ih₁.choose_spec, ih₂.choose_spec]⟩
  | map t ht _ ih => exact ⟨.map t ht ih.choose, by simp only [w801853.eval, ih.choose_spec]⟩
  | w636857 t _ _ ih₁ ih₂ =>
    exact ⟨.w636857 t ih₁.choose ih₂.choose,
      by simp only [w801853.eval, ih₁.choose_spec, ih₂.choose_spec]⟩

theorem w801853.w006737 {R : Type} [CommRing R] {A : Type} {M : v747052.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : w801853 R A Unit, e.eval U = U a ⊔ U b := by
  have w069986 : w446596 (Matrix.fromCols (1 : Matrix Unit Unit R) (1 : Matrix Unit Unit R)) :=
    ⟨Matrix.fromRows (1 : Matrix Unit Unit R) (0 : Matrix Unit Unit R),
      fun _ _ => by simp [Matrix.fromCols_mul_fromRows]⟩
  refine ⟨.map _ w069986
     (w801853.w530411 (ι := Unit) (κ := Unit) (.gen a) (.gen b)), ?_⟩
  simp only [w801853.eval, v747052.Sub.w182493, v747052.Sub.v117787]

namespace v556251
variable {T : v556251} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem w986126 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  w738040.w306537 (N := T.tow738040) ⟨S, hS⟩ ⟨S', hS'⟩
theorem w377411 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.tow738040.w907786 (S ⊔ S') - T.tow738040.w907786 S' := by
  rw [w738040.w585891 (N := T.tow738040) ⟨S ⊔ S', (T.L ι).sup_mem hS hS'⟩ ⟨S', hS'⟩,
    T.tow924590.w899563, T.w644840 le_sup_right, ENNReal.toReal_zero, sub_zero]
theorem w507113 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.tow738040.w907786 S' ≤ T.tow738040.w907786 S) : S = S' := by
  by_contra ne
  exact not_le.2 (T.tow738040.w391940 ι (lt_of_le_of_ne (a := (⟨S, hS⟩ : T.L ι)) (b := ⟨S', hS'⟩) le
    (ne <| congrArg Subtype.val ·))) h
theorem w919793 (φ : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ S ∈ T.L ι := T.w830435 φ S hS
theorem w293267 (φ : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ S ∈ T.C ι := T.w455080 ι (w919793 φ hS)
theorem w460724 (φ : ℝ) (S : T.Sub ι) : S ≤ T.w247121 φ S := le_sup_left
theorem w523943 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.w247121 φ' S ≤ T.w247121 φ S :=
  sup_le_sup_left (w884251 h w909028) S
theorem w981177 (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.tow738040.w907786 (T.w247121 φ S)) : S ∈ T.L ι := by
  have ho : T.o.pow ι ∈ T.L ι := T.w217317 ι
  rw [w440715 hS, T.w317171 _ w909028 _ hS]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := T.tow738040.w907786 (T.o.pow ι ⊔ T.w247121 0 S) - c))
    (iSup_le fun n => ?_)
  rw [sup_assoc, T.tow924590.w899563]
  change T.rel _ (T.w247121 n S) ≤ _
  rw [← ENNReal.ofReal_toReal (w986126 ho (w919793 n hS)), w377411 ho (w919793 n hS)]
  refine ENNReal.ofReal_le_ofReal (sub_le_sub ?_ (h n))
  exact (T.tow738040.w391940 ι).monotone (a := ⟨_, (T.L ι).sup_mem ho (w919793 n hS)⟩)
    (b := ⟨_, (T.L ι).sup_mem ho (w919793 0 hS)⟩) (sup_le_sup_left (w523943 (Nat.cast_nonneg n) S) _)
end v556251

end w357961
