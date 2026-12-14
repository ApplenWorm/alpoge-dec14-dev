module

public import P.M01645
public import P.M39734

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace w920300.v476373.w275940
open w357961 w357961.w080701 w357961.w560388 w903466 w883580

def v761929 {κ T : Type} [DecidableEq κ] {m : ℕ} (k : κ) (X : w131897 → κ × T → ZMod m) : w131897 → κ × T → ZMod m :=
  fun ω α => if α.1 = k then X ω α else X ω α - X ω (k, α.2)

def w152713 {κ T : Type} [DecidableEq κ] [DecidableEq T] {m : ℕ} (k : κ) (s : Finset (κ × T))
    (X : w131897 → κ × T → ZMod m) : w131897 → κ × T → ZMod m :=
  fun ω α => if α ∈ s then X ω α - X ω (k, α.2) else X ω α

theorem w680425 {σ : Type} [DecidableEq σ] {m : ℕ} {α γ : σ} (h : γ ≠ α) :
    Function.Bijective fun v : σ → ZMod m => Function.update v α (v α - v γ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun v => Function.update v α (v α + v γ), fun v => ?_, fun v => ?_⟩
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

theorem w790619 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : w131897 → κ × T → ZMod (p ^ n)} (hX : w369767 X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, w849085 n (A α)) (hle : ∀ i τ m, ∀ μ ∈ v383305 p, A (i, τ) m μ ≤ A (k, τ) m μ)
    (s : Finset (κ × T)) (hs : ∀ α ∈ s, α.1 ≠ k) :
    w369767 (w152713 k s X) ∧ w883580.Cone.v896483 S n A (w152713 k s X) = w883580.Cone.v896483 S n A X := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : w152713 k (∅ : Finset (κ × T)) X = X := by
      funext ω α
      simp [w152713]
    rw [h0]
    exact ⟨hX, rfl⟩
  | insert α s w752513 ih =>
    have w031867 : α.1 ≠ k := hs α (Finset.mem_insert_self α s)
    obtain ⟨hU, hM⟩ := ih fun β hβ => hs β (Finset.mem_insert_of_mem hβ)
    have w695666 : ((k, α.2) : κ × T) ≠ α := fun h => w031867 (by rw [← h])
    have hγs : ((k, α.2) : κ × T) ∉ s := fun h => hs _ (Finset.mem_insert_of_mem h) rfl
    have w500772 : w152713 k (insert α s) X = fun ω => Function.update (w152713 k s X ω) α
        ((((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * w152713 k s X ω α +
          (p : ZMod (p ^ n)) ^ (((0 : Fin 2) : ℕ)) * (-1) * w152713 k s X ω (k, α.2)) := by
      funext ω β
      by_cases hβ : β = α
      · subst hβ
        simp [w152713, w752513, hγs, sub_eq_add_neg]
      · rw [Function.update_of_ne hβ]
        simp [w152713, Finset.mem_insert, hβ]
    have hcomp : w152713 k (insert α s) X =
        (fun v : κ × T → ZMod (p ^ n) => Function.update v α (v α - v (k, α.2))) ∘ w152713 k s X := by
      rw [w500772]
      funext ω β
      simp [sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      exact w883580.Field.w685983.w439253 hU (w680425 w695666)
    · rw [w500772, w883580.Cone.w682671 S hA w695666.symm 0 (fun m μ hμ => by simpa using hle α.1 α.2 m μ hμ) 1 (-1) hU]
      exact hM

theorem w947846 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : w131897 → κ × T → ZMod (p ^ n)} (hX : w369767 X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, w849085 n (A α)) (hle : ∀ i τ m, ∀ μ ∈ v383305 p, A (i, τ) m μ ≤ A (k, τ) m μ) :
    w369767 (v761929 k X) ∧ w883580.Cone.v896483 S n A (v761929 k X) = w883580.Cone.v896483 S n A X := by
  have h : v761929 k X = w152713 k (Finset.univ.filter fun α : κ × T => α.1 ≠ k) X := by
    funext ω α
    by_cases hα : α.1 = k <;> simp [v761929, w152713, hα]
  rw [h]
  exact w790619 S k hX hA hle _ fun α hα => (Finset.mem_filter.1 hα).2

end w920300.v476373.w275940
