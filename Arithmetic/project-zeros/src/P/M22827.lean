module

public import P.M09698
public import P.M83858

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w848601

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

private theorem w300968 {Γ β : Type} [Fintype Γ] {X : w131897 → Γ} (hX : w369767 X) (f : Γ → β) :
    H (fun o => f (X o)) = w357961.w932335.H f := by
  classical
  unfold w357961.w080701.H w357961.w932335.H
  have hp : ∀ c, (w357961.w080701.v780494 fun o => f (X o) = c) = w357961.w932335.v780494 fun g => f g = c :=
    fun c => w063112.w134808 hX (fun g => f g = c)
  simp_rw [hp]
  apply finsum_eq_sum_of_support_subset
  intro c hc
  rw [Function.mem_support] at hc
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra h
  apply hc
  have h0 : w357961.w932335.v780494 (fun g : Γ => f g = c) = 0 := by
    unfold w357961.w932335.v780494
    rw [Finset.filter_false_of_mem]
    · simp
    · intro g _ hg
      exact h ⟨g, Finset.mem_univ g, hg⟩
  rw [h0, Real.negMulLog_zero]

private def w528900 {κ m N : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) :
    E × (Fin κ → Fin (m + 1) → ZMod N) ≃ w799124 (w141851 E) N :=
  Equiv.prodCongr
    ((Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.subtypeEquiv (fun a => by simp [w141851]))
    (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod N)).symm

private theorem w262096 {m : ℕ} (v : Fin 3) (Z : Fin (m + 1) → ℤ) : v070966 (v253188 v) Z = v996149 v Z := by
  fin_cases v
  · rfl
  · rfl
  · funext j
    simp [v070966, v996149, w140787, v253188, Matrix.mulVec, dotProduct]

theorem w522640 {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : w131897 → w799124 (w141851 E) N) (hX : w369767 X) :
    H X = w357961.w932335.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) := by
  rw [show H X = H (fun o => id (X o)) from rfl, w300968 hX,
    ← w357961.w932335.w266719 (w528900 (N := N) E) id]
  exact w357961.w932335.w684151 (fun ω ω' => by simp)

theorem w654719 {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : w131897 → w799124 (w141851 E) N) (hX : w369767 X) (v : Fin 3) (i : Fin m) :
    H (fun o => w694338 (v253188 v) (i : ℕ) (w877402 (w141851 E) N (X o))) =
      w357961.w932335.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
        fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
          v996149 v (w934137 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) := by
  have key : ∀ (ω : E × (Fin κ → Fin (m + 1) → ZMod N)) (p : Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ (i : ℕ)}),
      w694338 (v253188 v) (i : ℕ) (w877402 (w141851 E) N (w528900 E ω)) p = v996149 v (w934137 (N := N) ω.1.1 ω.2 p.1) p.2.1 := by
    intro ω p
    simp only [w694338, ← w262096]
    rfl
  rw [w300968 hX (fun g => w694338 (v253188 v) (i : ℕ) (w877402 (w141851 E) N g)),
    ← w357961.w932335.w266719 (w528900 (N := N) E)]
  apply w357961.w932335.w684151
  intro ω ω'
  constructor
  · intro h
    funext p
    simp only [Function.comp_apply, key]
    have hp : (p.2.1 : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_le p.2.2
    have := congrFun (congrFun h p.1) ⟨p.2.1, hp⟩
    simpa using this
  · intro h
    funext k l
    have hl : ((Fin.castLE (Nat.succ_le_succ i.2.le) l : Fin (m + 1)) : ℕ) ≤ (i : ℕ) := by
      simp only [Fin.val_castLE]
      exact Nat.lt_succ_iff.mp l.2
    have := congrFun h (k, ⟨Fin.castLE (Nat.succ_le_succ i.2.le) l, hl⟩)
    simp only [Function.comp_apply, key] at this
    exact this

end w920300.Filter.w848601
