module

public import P.M35571
public import P.M04763

@[expose] public section

open Finset

namespace w357961

namespace w080086

variable {Y : Type} [Fintype Y] [DecidableEq Y]
theorem w775241 {p : w651222 → Prop} :
    (∀ l, p l) ↔ p (w983067 0) ∧ p (w983067 1) ∧ p (w983067 2) ∧ p (w983067 3) := by
  simp [Prod.forall, Fin.forall_fin_two, Bool.forall_bool, w983067] <;> tauto

private theorem w084097 {k : ℕ} (r : Fin k → Fin 4) (m : Fin 4 → ℕ)
    (hm : ∀ e, (univ.filter fun e' => r e' = e).card = m e) (e : Fin 4) :
    ∏ e' with r e' = e, Fintype.card Y ≤ Fintype.card (Fin (Fintype.card Y ^ m e)) := by
  simp [hm]

theorem w495485 :
    w962155 w575383 (w472680 (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  refine w356815.trans ?_ (w444441 (en := w575383) (A := fun _ => Y)
    (Fin.castSucc : Fin 3 → Fin 4) (w084097 _ ![1, 1, 1, 0] (by decide)))
  refine w356815.sub' (fun _ a _ => a) fun x => ?_
  unfold w472680 w372561
  congr 1
  refine propext ⟨fun h _ => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
  have hx : ∀ l, x l = x (w983067 0) :=
    w775241.2 ⟨rfl, (h 0).symm, (h 1).trans (h 2).symm, (h 2).symm⟩
  exact fun u _ v _ => (hx u).trans (hx v).symm

theorem w953701 [Nonempty Y] {T : (w651222 → Y) → ℚ} (hT : Integral T) :
    w962155 w575383 T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  refine w356815.trans (w356815.w570537 (en := fun e => w575383 (![0, 1, 2, 2] e)) (A := fun _ => Y)
    w983067 (fun f x y => ![t fun l => cond l.2 (![y 2, y 3] l.1) (![x, y 0] l.1),
      if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] f)
    (fun f x y y' h => ?_) fun x => ?_)
    (w444441 (en := w575383) (A := fun _ => Y) ![0, 1, 2, 2]
      (w084097 _ ![1, 1, 2, 0] (by decide)))
  · fin_cases f
    · simp [h 0 false rfl, h 2 false rfl, h 3 false rfl]
    · simp [h 0 true rfl]
    · simp [h 1 false rfl]
    · simp [h 1 true rfl, h 2 true rfl, h 3 true rfl]
  rw [ht, Fintype.sum_eq_single ![x (w983067 1), x (w983067 2), x (w983067 2), x (w983067 3)]]
  · simp only [Fin.prod_univ_four]
    simp
    congr 1
    funext ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl
  · intro y hy
    rw [prod_eq_zero_iff]
    by_contra! h
    have h1 := h 1 (mem_univ _)
    have h2 := h 2 (mem_univ _)
    have h3 := h 3 (mem_univ _)
    simp at h1 h2 h3
    exact hy (funext fun i => by fin_cases i <;> simp [h1, h2, h3])

end w080086

end w357961
