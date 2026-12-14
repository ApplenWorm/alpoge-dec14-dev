module

public import P.M18939

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

def w334031 (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : v955943 V, w280625 w.w401430 T

namespace w334031

theorem w401430 (z : v955943 V) : w334031 z.w401430 := ⟨z, w356815.v419109 _, w356815.v419109 _⟩

theorem congr (h : w334031 S) (e : w280625 S T) : w334031 T :=
  let ⟨w, h₁, h₂⟩ := h; ⟨w, h₁.trans e.1, e.2.trans h₂⟩

theorem v915263 (h : w334031 T) : T ≠ 0 :=
  let ⟨w, h₁, _⟩ := h; h₁.v163401.v915263 w.w989443

theorem v950772 (h : w334031 T) : Integral T := let ⟨w, _, h₂⟩ := h; h₂.v950772 w.v950772

private theorem v241572 {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    w334031 (w127807 (X := fun i _ => Fin (n i + 1)) fun i => w472680 (S i)) := by
  let e := Fintype.equivFin ι
  refine ⟨⟨_, S ∘ e.symm, n ∘ e.symm⟩, w280625.v230986
    (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e.symm) fun x => ?_⟩
  exact Fintype.prod_equiv e.symm _ _ fun j => by simp

protected theorem w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, w334031 (T i)) :
    w334031 (w127807 T) := by
  choose w hw using h
  refine ((v241572 (fun p : Σ i, Fin (w i).m => (w p.1).S p.2) fun p => (w p.1).n p.2).congr
    (w280625.v230986 (fun _ => Equiv.piCurry fun i j => Fin ((w i).n j + 1)) fun _ => ?_)).congr
    ⟨w356815.w127807 fun i => (hw i).1, w356815.w127807 fun i => (hw i).2⟩
  exact Fintype.prod_sigma _

protected theorem w857491 (h : w334031 T) (n : ℕ) : w334031 (w857491 n T) :=
  w334031.w127807 fun _ => h

protected theorem w595371 (hS : w334031 S) (hT : w334031 T) : w334031 (w595371 S T) := by
  letI : ∀ b v, Fintype (cond b (X v) (Y v)) := fun b v => by
    cases b <;> dsimp only [cond] <;> infer_instance
  refine (w334031.w127807 (X := fun b v => cond b (X v) (Y v))
    (T := fun b => match b with | true => S | false => T) fun b => b.rec hT hS).congr
    ⟨w356815.sub' (fun _ z => (z true, z false)) fun _ => Fintype.prod_bool _,
      w356815.sub' (fun v p b => (Bool.rec p.2 p.1 b : cond b (X v) (Y v))) fun _ => by
        simp only [w127807, Fintype.prod_bool]; rfl⟩

protected theorem w472680 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    w334031 (w472680 (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine ((w334031.w401430 ⟨1, fun _ => S, fun _ => n⟩).congr
    (w880083 (w472680 (A := Fin (n + 1)) S))).congr
    ⟨w314150 S ?_, w314150 S ?_⟩ <;> simp [hn]

end w334031
end w357961.v174784
