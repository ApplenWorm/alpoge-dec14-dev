module
public import P.M51505

@[expose] public section

namespace w439130.v262029.v131027

open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace w508804

noncomputable def w031776 (γ : SL(2, ℤ)) : (ℍ × ℂ → ℂ) →ₐ[ℂ] (ℍ × ℂ → ℂ) where
  toFun := w574761 γ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem w284662 (γ : SL(2, ℤ)) (k : ℕ) (f : ℍ → ℂ) :
    w574761 γ (w238596 k f) = w238596 k (f ∣[(k : ℤ)] γ) := by
  funext x
  have hd : denom γ x.1 ≠ 0 := denom_ne_zero _ _
  simp only [w574761, w238596, ModularForm.SL_slash_apply, _root_.zpow_neg, zpow_natCast, div_pow,
    ← ModularGroup.denom_apply]
  field_simp

theorem w424809 (k : ℕ) (f f' : ℍ → ℂ) : w238596 k (f + f') = w238596 k f + w238596 k f' := by
  funext x; simp [w238596, mul_add]

theorem w271800 (k : ℕ) (c : ℂ) (f : ℍ → ℂ) : w238596 k (c • f) = c • w238596 k f := by
  funext x; simp [w238596]; ring

theorem w088558 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (i : ι) {f : ℍ → ℂ}
    (hf : f ∈ Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) :
    w238596 (k i) f ∈ w291090 k g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := hf
    rw [← hj]
    exact Algebra.subset_adjoin ⟨Sum.inl j, rfl⟩
  | zero =>
    have h0 : w238596 (k i) 0 = 0 := by funext x; simp [w238596]
    rw [h0]; exact zero_mem _
  | add f f' _ _ hf hf' => rw [w424809]; exact add_mem hf hf'
  | smul c f _ hf => rw [w271800]; exact Subalgebra.smul_mem _ hf c

theorem w114556 (γ : SL(2, ℤ)) : (ModularForm.E₄ : ℍ → ℂ) ∣[((4 : ℕ) : ℤ)] γ = ModularForm.E₄ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ ⟨γ, rfl⟩

theorem w573141 (γ : SL(2, ℤ)) : (ModularForm.E₆ : ℍ → ℂ) ∣[((6 : ℕ) : ℤ)] γ = ModularForm.E₆ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₆ _ ⟨γ, rfl⟩

theorem w768875 {N : ℕ} {k : ℕ} (f : ModularForm (Gamma N) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    (f : ℍ → ℂ) ∣[(k : ℤ)] γ = f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)

end w508804

open w508804 in
theorem w455361 : w508804 := by
  intro N ι _ k g _ w477261 F hF γ
  set A := w291090 k (fun i => g i)
  have hgen : ∀ j, w574761 γ (w022650 k (fun i => g i) j) ∈ A ∧
      (γ ∈ Gamma N → w574761 γ (w022650 k (fun i => g i) j) = w022650 k (fun i => g i) j) := by
    rintro (i | j)
    · simp only [w022650, Sum.elim_inl, w284662]
      exact ⟨w088558 k _ i (w477261 i γ), fun hγ => by rw [w768875 _ hγ]⟩
    · fin_cases j
      · have h : w022650 k (fun i => g i) (.inr 0) = w238596 4 ModularForm.E₄ := rfl
        simp only [Fin.zero_eta, h]
        rw [w284662, w114556]
        exact ⟨Algebra.subset_adjoin ⟨.inr 0, h⟩, fun _ => rfl⟩
      · have h : w022650 k (fun i => g i) (.inr 1) = w238596 6 ModularForm.E₆ := rfl
        simp only [Fin.mk_one, h]
        rw [w284662, w573141]
        exact ⟨Algebra.subset_adjoin ⟨.inr 1, h⟩, fun _ => rfl⟩
  refine ⟨?_, fun hγ => ?_⟩
  · have hle : A ≤ A.comap (w031776 γ) := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).1)
    exact hle hF
  · have hle : A ≤ AlgHom.equalizer (w031776 γ) (AlgHom.id ℂ _) :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).2 hγ)
    exact hle hF

end w439130.v262029.v131027
