module

public import P.M87908

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w258630
open v747052 v747052.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem w698447 [DecidableEq ρ] (V : M.Sub Unit) : v814383 (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, rfl⟩ := w972515.1 hx
    exact v998217.2 fun j => V.1.smul_mem _ hw
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finset.le_sup (f := fun i => v345744 (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ i) ?_
    refine w972515.2 ⟨x i, v998217.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply, Matrix.one_apply]

theorem w455332 [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    v814383 (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = v814383 v U ⊔ V.pow ρ := by
  rw [← w698447, v814383, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem w744980 {N : v747052.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (v814383 v U) = v814383 v fun i => ψ.app Unit (U i) := by
  simp only [v814383, map_finset_sup, Function.comp_def, ψ.w294839]

variable {I : Type} {N : I → v747052.{u} R}

private theorem w757256 {A : (v361912 N).Sub ρ} {S : ∀ p, (N p).Sub ρ}
    (h : ∀ p (π : (v361912 N).Hom (N p)), (∀ ι [Fintype ι] S, π.app ι (w816899 S) = S p) → π.app ρ A = S p) :
    A = w816899 S := by
  obtain ⟨S', rfl⟩ := w789351.2 A
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨π, hπ⟩ := w067320 (N := N) p
  rw [← h p π hπ, hπ]

theorem w669603 (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    v814383 v (fun i => w816899 fun p => U p i) = w816899 fun p => v814383 v (U p) :=
  w757256 fun p π hπ => by simp only [w744980, hπ]

theorem w096687 (V : ∀ p, (N p).Sub Unit) : (w816899 V).pow ρ = w816899 fun p => (V p).pow ρ :=
  w757256 fun p π hπ => by simp only [π.w048967, hπ]
end Span

variable {T : Type} [Preorder T] (τ : w791443 T)

theorem w247468 (𝓛 : Finset T) (n : ℝ) : ∃ (M : w322504.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, w098372 𝓛 (l i)) →
      w322504.w553964 (M := M) (v814383 v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, mono, -, h⟩ := (v788940 τ 𝓛 n).w188710
  refine ⟨M, fun l => U l, mono.comp WithTop.coe_mono, fun v l w940077 hl => ?_⟩
  rw [← w004319 τ 𝓛 n w940077 hl v]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h (fun i => (l i : WithTop T)) v)
  rw [w322504.v958654, v814383, w797022, Finset.sup_univ_eq_iSup]

theorem w853375 (𝓛 : Finset T) (n : ℝ) : ∃ (M : w322504.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (v814383 v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  classical
  obtain ⟨M, U, mono, h⟩ := w247468 τ 𝓛 n
  refine ⟨M, U, mono, fun φ hφ ρ κ _ _ v l ho hl => ?_⟩
  have w599225 : ∀ {κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), (∀ i, l i ∈ 𝓛) →
      w322504.w553964 (M := M) (v814383 v (fun i => U (l i)) ⊔ (U (τ.sh (-φ) τ.o)).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := fun v l hl => by
    rw [← w455332, ← τ.w859505 φ n hφ, ← h _ _ ⟨_, ho⟩]
    · congr 2
      ext1 (i | j) <;> rfl
    · rintro (i | j)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, ho⟩, le_rfl⟩]
  have empty := w599225 (0 : Matrix ρ Empty ℤ) Empty.elim fun i => i.elim
  rw [v814383, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq, τ.w469113, zero_add] at empty
  rw [w322504.w903916, w919496.w759258, w322504.w230914, w322504.w230914, empty]
  exact congrArg _ (sub_eq_of_eq_add (w599225 v l hl))

end w357961.w258630
