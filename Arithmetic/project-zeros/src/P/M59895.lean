module

public import P.M61536
public import P.M85615
import P.M14080
import P.M54403

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
open Flat (w844658)
open w647763
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem w715746 {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v}
    (h : ∀ v ∈ S, x v = x' v) : T x = T x' := by
  have key (D : Finset V) : Disjoint D S → T (D.piecewise x' x) = T x := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D _ ih =>
      rw [disjoint_insert_left, piecewise_insert]; exact fun hD => (hS a hD.1 _ _).trans (ih hD.2)
  rw [← key Sᶜ disjoint_compl_left]
  congr 1 with v; by_cases w573381 : v ∈ S <;> simp [w573381, h]

theorem w583283 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ)
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S)
    (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → v297605) (q : V) :
    F.val (w156992 T y) + ((w844658 fun v : (insert q S : Finset V) => y v) - w844658 fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (w156992 (w692556 {u} q c T) y) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, T x ≠ 0 := by by_contra! e; exact h0 (funext e)
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self q S⟩⟩
  let h : V → S := fun v => if w573381 : v ∈ S then ⟨v, w573381⟩ else ⟨u, hu⟩
  have hh : ∀ v (w573381 : v ∈ S), h v = ⟨v, w573381⟩ := fun v w573381 => by simp [h, w573381]
  have hT' : push h T ≠ 0 := fun e => hx₀ (congrFun e fun _ => x₀)
  have key := w300182 F hT' (u := ⟨u, hu⟩) (c := fun x => c u (x u))
    (fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g _, fun a => hc g (a u)⟩)
    (fun s : S => y s) (y q)
  rw [F.w147027 (y' := fun v : (insert q S : Finset V) => y v)
    (by ext; simp [Option.exists, or_and_right, exists_or]), F.w385255, F.w385255] at key
  refine (add_le_add (F.w493881 Subtype.val T (push h T) (fun _ _ => 1)
    (fun s => Function.update x₀ s) (fun z => by
      rw [prod_const_one, one_mul]; exact w715746 hS fun v w573381 => by rw [hh v w573381]; simp) y)
    le_rfl).trans (key.trans ?_)
  let k : Option S → V := fun o => o.elim q Subtype.val
  have hk : y ∘ k = w935739 (y q) fun s : S => y s := funext fun o => by cases o <;> rfl
  rw [← hk, ← F.push' k]
  refine F.mono _ _ y (v949032.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun x => ?_) ?_
  · simp only [push, w128327, w692556, mem_singleton, forall_eq, hh u hu, k, Option.elim]
    exact if_congr Iff.rfl (w715746 hS fun v w573381 => by rw [hh v w573381]) rfl
  · refine fun e => hx₀ ?_
    simpa [push, w128327, k] using congrFun e fun _ _ => (x₀, c u (x₀ u))

end w357961.v174784
