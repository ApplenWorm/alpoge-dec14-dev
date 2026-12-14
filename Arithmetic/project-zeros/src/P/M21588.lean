module

public import P.M98452
public import P.M98193
public import P.M62594

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w437595
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w864521 (w : w178017 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, w849085 n (A i)) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} {Θ : Type} [Fintype Θ] [DecidableEq Θ]
    {Q : w131897 → Θ} (w089491 : w369767 (v908891 (fun o i => E i o) Q)) :
    w530770 (w851296 (w.A.res P) (v908891 (fun o i => E i o) Q)) (w.v886128.v896483 P n A E) = ∑ i, w883580.Cone.v296260 P n (A i) := by
  classical
  have w266278 : w.v886128.v896483 P n A E =
      (w.v886128.core P).v133105 (w883580.Cone.v896483 (w.v886128.sys P hP) n A fun o α => E α o) := by
    unfold w883580.w178017.v896483 w883580.Cone.v896483
    simp only [w883580.w178017.v439092, dif_pos hP]
    exact (w357961.w080701.w910652.w297091 _ _ _ _).symm
  have hF : (w.v886128.core P).v133105 (w851296 (w.v886128.core P).W' (v908891 (fun o i => E i o) Q)) =
      w851296 (w.A.res P) (v908891 (fun o i => E i o) Q) := (w.v886128.core P).w740514 w089491.1
  rw [w266278, ← hF]
  refine (((w.v886128.core P).w870966 _ _).1).trans ?_
  have w904687 : w369767 fun o i => E i o := w812984 w089491
  have w413653 : ∀ α, w369767 fun ω => E α ω := fun α => ((w834876 (E := E)).1 w904687).1 α
  have w721131 : ∀ α, w704569 (fun ω => E α ω) (v908891 (fun o i => E i o) Q) :=
    fun α ω ω' h => congrFun (w918754 _ _ ω ω' h) α
  have w749115 : ∀ α, w530770 (w851296 (w.v886128.core P).W' (v908891 (fun o i => E i o) Q))
      (w883580.w255659 (w.v886128.sys P hP) n (A α) fun ω => E α ω) = w883580.Cone.v296260 P n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := w883580.Cone.w154760 w089491 (w413653 α) (w721131 α)
    rw [w715882 h₂ h₁]
    exact w883580.Cone.w186632 (w.v886128.sys P hP) (hA α) (w413653 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, v050344 (v908891 (fun o i => E i o) Q)
      (w883580.w255659 (w.v886128.sys P hP) n (A α) fun ω => E α ω) :=
    fun α _ => ((w883580.Cone.w005909 (w.v886128.sys P hP) (hA α)).eqv.v062926 (w413653 α)).mono (w721131 α)
  have h := (w883580.Cone.w095176 w089491 (fun α => w883580.w255659 (w.v886128.sys P hP) n (A α) fun ω => E α ω) _
    hfix).2
  show w530770 _ (w381257 Finset.univ fun α => w883580.w255659 (w.v886128.sys P hP) n (A α) fun ω => E α ω) = _
  rw [w381257, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => w749115 α

end w920300.v476373.w437595
