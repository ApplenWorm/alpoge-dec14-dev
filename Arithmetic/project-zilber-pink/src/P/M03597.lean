module
public import P.M65123

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w883580.Field.v690086.w932345
open w357961 w357961.w080701

theorem w251780 {Γ Δ Θ ρ : Type} [Fintype Γ] [Fintype Δ] [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    {W : w131897 → Γ} {X : w131897 → Δ} {Z : w131897 → Θ} (hW : Loc W) (hX : w369767 X) (hi : Indep X W) (w512847 : w704569 Z W)
    (G : Γ → Δ → ρ) {τ : ℝ}
    (hG : ∀ (w : Γ) (S : Finset ρ), ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ ≤
      (S.card : ℝ) / Fintype.card ρ + τ) :
    ∃ E : w131897 → ρ, w369767 E ∧ Indep E Z ∧ v780494 (fun o => E o ≠ G (W o) (X o)) ≤ τ := by
  classical
  have w718250 : Loc Z := by
    obtain ⟨I, hI⟩ := hW
    exact ⟨I, fun x y h => w512847 x y (hI h)⟩
  have hV : Loc fun o => G (W o) (X o) := v724198.w863886 hW hX.1 G
  refine v724198.w642039 w718250 hV fun A => ?_
  have key : ∀ w : Γ, v780494 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) ≤
      (𝔼 c : ρ, v780494 fun o => (Z o, c) ∈ A ∧ W o = w) + τ * v780494 (fun o => W o = w) := by
    intro w
    by_cases hw : ∃ o, W o = w
    · obtain ⟨w737203, w868186⟩ := hw
      set S : Finset ρ := Finset.univ.filter fun r => (Z w737203, r) ∈ A with hS
      have hz : ∀ o, W o = w → Z o = Z w737203 := fun o ho => w512847 o w737203 (ho.trans w868186.symm)
      have h1 : v780494 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) =
          v780494 (fun o => G w (X o) ∈ S ∧ W o = w) := by
        apply v724198.w262259
        intro o
        constructor
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h', ← h']
          exact h
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at h
          rw [hz o h', h']
          exact h
      have h2 : v780494 (fun o => G w (X o) ∈ S ∧ W o = w) =
          v780494 (fun o => G w (X o) ∈ S) * v780494 (fun o => W o = w) :=
        v724198.w831634 hi (fun x => G w x ∈ S) w
      have h3 : v780494 (fun o => G w (X o) ∈ S) =
          ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ := by
        rw [v724198.w445639 hX (fun x => G w x ∈ S), Fintype.expect_eq_sum_div_card]
        congr 1
        convert Finset.sum_boole (R := ℝ) (fun i => G w i ∈ S) Finset.univ using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : G w i ∈ S <;> simp [h]
      have h4 : ∀ c : ρ, v780494 (fun o => (Z o, c) ∈ A ∧ W o = w) =
          if c ∈ S then v780494 (fun o => W o = w) else 0 := by
        intro c
        by_cases hc : c ∈ S
        · simp only [hc, ↓reduceIte]
          apply v724198.w262259
          intro o
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨by rw [hz o h]; exact hc, h⟩
        · simp only [hc, ↓reduceIte]
          apply v724198.w206529
          rintro o ⟨h, h'⟩
          apply hc
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h']
          exact h
      have h5 : (𝔼 c : ρ, v780494 fun o => (Z o, c) ∈ A ∧ W o = w) =
          (S.card : ℝ) / Fintype.card ρ * v780494 (fun o => W o = w) := by
        simp_rw [h4]
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [h1, h2, h3, h5]
      have hp := v724198.w814336 (fun o => W o = w)
      calc ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ * v780494 (fun o => W o = w)
          ≤ ((S.card : ℝ) / Fintype.card ρ + τ) * v780494 (fun o => W o = w) :=
            mul_le_mul_of_nonneg_right (hG w S) hp
        _ = (S.card : ℝ) / Fintype.card ρ * v780494 (fun o => W o = w) + τ * v780494 (fun o => W o = w) := by ring
    · push Not at hw
      have e1 : v780494 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) = 0 :=
        v724198.w206529 fun o h => hw o h.2
      have e2 : ∀ c : ρ, v780494 (fun o => (Z o, c) ∈ A ∧ W o = w) = 0 := fun c =>
        v724198.w206529 fun o h => hw o h.2
      have w694113 : v780494 (fun o => W o = w) = 0 := v724198.w206529 hw
      simp [e1, e2, w694113]
  have w463669 : Loc fun o => (Z o, G (W o) (X o)) ∈ A := v724198.w863886 w718250 hV fun a b => (a, b) ∈ A
  have w072334 : ∀ c : ρ, Loc fun o => (Z o, c) ∈ A := fun c =>
    v724198.w863886 w718250 (v724198.w307206 c) fun a b => (a, b) ∈ A
  rw [v724198.w658072 w463669 hW (s := Finset.univ) (fun _ => Finset.mem_univ _)]
  have hC : ∀ c : ρ, v780494 (fun o => (Z o, c) ∈ A) = ∑ w, v780494 (fun o => (Z o, c) ∈ A ∧ W o = w) := fun c =>
    v724198.w658072 (w072334 c) hW (fun _ => Finset.mem_univ _)
  have w313712 : ∑ w, v780494 (fun o => W o = w) = 1 := by
    have h := v724198.w658072 (A := fun _ => True) (v724198.w307206 True) hW (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [v724198.w663582] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro w _
    apply v724198.w262259
    intro o
    simp
  calc ∑ w, v780494 (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w)
      ≤ ∑ w, ((𝔼 c : ρ, v780494 fun o => (Z o, c) ∈ A ∧ W o = w) + τ * v780494 (fun o => W o = w)) :=
        Finset.sum_le_sum fun w _ => key w
    _ = (𝔼 c : ρ, v780494 fun o => (Z o, c) ∈ A) + τ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, w313712, mul_one]
        congr 1
        simp_rw [hC]
        rw [Finset.expect_sum_comm]

end w883580.Field.v690086.w932345
