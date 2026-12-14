module
public import P.M60441
public import P.M08298
public import P.M48550
import P.M70864
import P.M74183
import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w166798
open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

theorem w459653 {Γ ι : Type} (Z : w131897 → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ w816920 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ w816920 w.A Z := by
  induction l with
  | nil => exact (w471628 w.A Z).zero
  | cons i l ih => exact (w471628 w.A Z).box _ (hu i) _ ih

theorem w085702 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, w131897 → Γ k} (w512847 : w380137 Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ w816920 w.A (Z k)) :
    w381257 Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => w381257 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, w903466.w360789]
  | cons i l ih =>
    show w381257 Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      w381257 Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => w381257 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((w734171 w.A w512847 (fun k => hu k i)
      fun k => w459653 (Z k) l (u k) fun j => hu k j).2).symm

theorem w171149 {ι : Type} (l : List ι) (f : ι → w.A.M.F) (h : ∀ c ∈ l, f c = 0) :
    (l.map f).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = 0
    rw [h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd), w903466.w360789]

theorem w089971 {ι : Type} (l : List ι) (hl : l.Nodup) (f : ι → w.A.M.F) {b : ι} (hb : b ∈ l)
    (h0 : ∀ c ∈ l, c ≠ b → f c = 0) : (l.map f).foldr (· ⊞₂ ·) 0 = f b := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = f b
    obtain ⟨w005232, hl'⟩ := List.nodup_cons.1 hl
    by_cases hcb : c = b
    · subst hcb
      rw [w171149 l f fun d hd => h0 d (List.mem_cons_of_mem _ hd) fun e => w005232 (e ▸ hd), w903466.w360789]
    · have hbl : b ∈ l := by
        rcases List.mem_cons.1 hb with e | e
        · exact absurd e.symm hcb
        · exact e
      rw [h0 c List.mem_cons_self hcb, ih hl' hbl fun d hd => h0 d (List.mem_cons_of_mem _ hd), w661912,
        w903466.w360789]

theorem w172387 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (F : ∀ α : Φ × Fin (r + 1), w889322 w (ZMod (q α))) :
    w623087 (w889322.v361912 F) (v663963 (v173046.w919121 q) (v477383.w546029 (v173046.w919121 q))
      (w889322.v361912 fun φ => w889322.v361912 fun β : Unit × Fin (r + 1) => F (φ, β.2))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨w111153, hI⟩ := (w834876 (E := fun α o => X o α)).1 hX
  have hmem : ∀ α, (F α).Y (fun o => X o α) ∈ w816920 w.A (fun o => X o α) := fun α =>
    ⟨(F α).fix _ (w111153 α), (F α).mean _ (w111153 α)⟩
  have h0 : ∀ α, (0 : w.A.M.F) ∈ w816920 w.A (fun o => X o α) := fun α =>
    (w471628 w.A _).zero
  set x : ∀ α : Φ × Fin (r + 1), w.A.M.F := fun α => (F α).Y fun o => X o α with hx
  have w919490 : ∀ (P : Φ × Fin (r + 1) → Prop) [DecidablePred P] α,
      (if P α then x α else 0) ∈ w816920 w.A (fun o => X o α) := by
    intro P _ α
    split_ifs
    · exact hmem α
    · exact h0 α
  have hA : w381257 Finset.univ x = w381257 Finset.univ fun φ : Φ =>
      w381257 Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0 := by
    have e := w085702 hI (Finset.univ : Finset Φ).toList
      (fun α φ => if α.1 = φ then x α else 0) fun α φ => w919490 (fun β => β.1 = φ) α
    refine (Eq.trans ?_ e).trans rfl
    refine w660159 fun α _ => ?_
    rw [w089971 _ (Finset.nodup_toList _) _ (Finset.mem_toList.2 (Finset.mem_univ α.1))
      fun c _ hc => if_neg fun e => hc e.symm, if_pos rfl]
  have hB : ∀ φ : Φ, (w381257 Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0) =
      w381257 Finset.univ fun β : Unit × Fin (r + 1) => x (φ, β.2) := by
    intro φ
    have e := w085702 hI (Finset.univ : Finset (Unit × Fin (r + 1))).toList
      (fun α β => if α = (φ, β.2) then x α else 0) fun α β => w919490 (fun γ => γ = (φ, β.2)) α
    refine (Eq.trans ?_ e).trans ?_
    · refine w660159 fun α _ => ?_
      by_cases hα : α.1 = φ
      · rw [if_pos hα, w089971 _ (Finset.nodup_toList _) _
          (Finset.mem_toList.2 (Finset.mem_univ ((), α.2))) fun c _ hc => if_neg fun e => hc ?_]
        · split_ifs with h
          · rfl
          · exact (h (Prod.ext_iff.2 ⟨hα, rfl⟩)).elim
        · exact Prod.ext (Subsingleton.elim _ _) (by rw [e])
      · rw [if_neg hα, w171149 _ _ fun c _ => if_neg fun e => hα (by rw [e])]
    · show ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0 =
        ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0
      congr 2
      funext β
      exact (w089971 _ (Finset.nodup_toList _) (fun k => if k = (φ, β.2) then x k else 0)
        (Finset.mem_toList.2 (Finset.mem_univ (φ, β.2))) fun c _ hc => if_neg hc).trans (if_pos rfl)
  show w381257 Finset.univ x = w381257 Finset.univ fun φ : Φ => w381257 Finset.univ fun β : Unit × Fin (r + 1) =>
    (F (φ, β.2)).Y fun o => X o (φ, β.2)
  rw [hA]
  exact w660159 fun φ _ => hB φ

end w920300.v359527.w166798
