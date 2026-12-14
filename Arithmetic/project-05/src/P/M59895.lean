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
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v} (h : ∀ v ∈ S, x v = x' v) :
    T x = T x' := by
  have key : ∀ D : Finset V, Disjoint D S → T (D.piecewise x' x) = T x := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D w573381 ih =>
      intro hD
      rw [disjoint_insert_left] at hD
      rw [piecewise_insert, hS v hD.1, ih hD.2]
  rw [← key Sᶜ disjoint_compl_left]
  congr 1
  funext v
  by_cases w573381 : v ∈ S
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using w573381), h v w573381]
  · rw [piecewise_eq_of_mem _ _ _ (by simpa using w573381)]

theorem w583283 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S) (c : ∀ v, X v → I)
    (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → v297605) (q : V) :
    F.val (w156992 T y) + ((w844658 fun v : (insert q S : Finset V) => y v) - w844658 fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (w156992 (w692556 {u} q c T) y) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self ..⟩⟩
  let h : V → S := fun v => if w573381 : v ∈ S then ⟨v, w573381⟩ else ⟨u, hu⟩
  have hh : ∀ v (w573381 : v ∈ S), h v = ⟨v, w573381⟩ := fun v w573381 => dite_eq_left w573381
  let c' : (∀ v, X v) → I := fun x => c u (x u)
  have hG : w492574 G (push h T) ⟨u, hu⟩ c' :=
    fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g fun v => z (h v) v, fun x => hc g (x u)⟩
  have core := w300182 F (w081962 h0 h) hG (fun v => y v) (y q)
  have before : F.val (w156992 T y) ≤ F.val (w156992 (push h T) fun v : S => y v) := by
    refine F.w493881 (X := fun _ : S => ∀ v, X v) Subtype.val T (push h T) (fun _ _ => 1)
      (fun s a => Function.update x₀ s a) (fun z => ?_) y
    rw [prod_const_one, one_mul]
    refine w715746 hS fun v w573381 => ?_
    rw [hh v w573381]
    exact (Function.update_self ..).symm
  have after : F.val (w156992 (w128327 (push h T) ⟨u, hu⟩ c') (w935739 (y q) fun v : S => y v)) ≤
      F.val (w156992 (w692556 {u} q c T) y) := by
    have hy : (w935739 (y q) fun v : S => y v) = y ∘ fun o : Option S => o.elim q Subtype.val := by
      ext (_ | v) <;> rfl
    rw [hy, ← F.push']
    refine F.v163401 (v949032.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun z => ?_) y
    simp only [push, w128327, w692556, mem_singleton, forall_eq, Option.elim, hh u hu, c']
    exact if_congr Iff.rfl (w715746 hS fun v w573381 => by rw [hh v w573381]) rfl
  have hg : F.g (w935739 (y q) fun v : S => y v) = F.g fun v : (insert q S : Finset V) => y v :=
    F.w147027 (by ext b; simp [Option.exists])
  rw [← F.w385255, ← F.w385255, ← hg]
  linarith

end w357961.v174784
