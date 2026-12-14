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

private theorem w972515 {v : ρ → R} {U : M.Sub Unit} {x : ρ → M.W} :
    x ∈ (v345744 v U).1 ↔ ∃ y ∈ U.1, (fun k => v k • y ()) = x := by
  simp [v345744, Sub.map, funext_iff, w830422]

theorem w698447 [DecidableEq ρ] (V : M.Sub Unit) : v814383 (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  have w462571 : ∀ x : ρ → M.W, x ∈ (V.pow ρ).1 ↔ ∀ k, (fun _ : Unit => x k) ∈ V.1 := fun x => by
    simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
    rfl
  apply le_antisymm
  · refine Finset.sup_le fun i _ x hx => ?_
    obtain ⟨y, hy, rfl⟩ := w972515.1 hx
    exact (w462571 _).2 fun k => V.1.smul_mem ((1 : Matrix ρ ρ R) k i) hy
  · intro x hx
    rw [show x = ∑ k, fun j => (1 : Matrix ρ ρ R) j k • x k by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Finset.le_sup (f := fun i => v345744 (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ k)
      (w972515.2 ⟨_, (w462571 x).1 hx k, rfl⟩)

theorem w455332 [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    v814383 (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = v814383 v U ⊔ V.pow ρ := by
  rw [← w698447]
  simp only [v814383, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem w744980 {N : v747052.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (v814383 v U) = v814383 v fun i => ψ.app Unit (U i) := by
  simp only [v814383, Hom.w710231, Hom.w294839]

variable {I : Type} {N : I → v747052.{u} R}

theorem w669603 (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    v814383 v (fun i => w816899 fun p => U p i) = w816899 fun p => v814383 v (U p) := by
  simp only [v814383, v345744, ← w466645]
  exact (map_finset_sup (⟨⟨w816899, w543126⟩, w326077⟩ : SupBotHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg w816899 (funext fun p => Finset.sup_apply _ _ p))

theorem w096687 (V : ∀ p, (N p).Sub Unit) : (w816899 V).pow ρ = w816899 fun p => (V p).pow ρ := by
  simp only [v795506, ← w797968]
  exact (map_finset_inf (⟨⟨w816899, w591502⟩, w302303⟩ : InfTopHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg w816899 (funext fun p => Finset.inf_apply _ _ p))
end Span

variable {T : Type} [Preorder T] (τ : w791443 T)

theorem w247468 (𝓛 : Finset T) (n : ℝ) : ∃ (M : w322504.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, w098372 𝓛 (l i)) →
      w322504.w553964 (M := M) (v814383 v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, hU, -, hlg⟩ := (v788940 τ 𝓛 n).w188710
  refine ⟨M, fun l => U l, hU.comp WithTop.coe_mono, fun v l w940077 hl => ?_⟩
  have h := hlg (fun i => (l i : WithTop T)) v
  rw [← Finset.sup_univ_eq_iSup] at h
  rw [v814383, h, ← w004319 τ 𝓛 n w940077 hl v]
  rfl

theorem w853375 (𝓛 : Finset T) (n : ℝ) : ∃ (M : w322504.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (v814383 v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  obtain ⟨M, U, hU, hlg⟩ := w247468 τ 𝓛 n
  refine ⟨M, U, hU, fun φ hφ ρ κ _ _ v l hw hl => ?_⟩
  classical
  set w := τ.sh (-φ) τ.o
  have key : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → T),
      (∀ i, l i ∈ 𝓛) → w322504.w553964 (M := M) (v814383 v (fun i => U (l i)) ⊔ (U w).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := by
    intro ρ κ _ _ _ v l hl
    rw [← w455332, ← τ.w859505 φ n hφ v l, ← hlg _ _ ⟨w, hw⟩]
    · congr 2
      funext i
      cases i <;> rfl
    · rintro (i | i)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, hw⟩, le_rfl⟩]
  have hw1 : w322504.w553964 (M := M) (U w) = n - φ := by
    have h := key (ρ := Unit) (κ := Empty) (fun _ e => e.elim) (fun e => e.elim) (fun e => e.elim)
    have hr := τ.w469113 φ (fun (_ : Unit) (e : Empty) => (e.elim : ℤ)) fun e => (e.elim : T)
    simpa [v814383, hr, w322504.w814998] using h
  rw [w322504.w903916, w919496.w759258, w322504.w230914, w322504.w230914, key v l hl, w322504.w814998, hw1,
    add_sub_cancel_right]

end w357961.w258630
