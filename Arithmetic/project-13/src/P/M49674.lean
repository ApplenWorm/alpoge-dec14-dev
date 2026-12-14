module

public import P.M18939

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

private theorem w601326 (h : w280625 S T) (h' : w280625 T U) : w280625 S U := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def w334031 (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : v955943 V, w280625 w.w401430 T

namespace w334031

theorem w401430 (z : v955943 V) : w334031 z.w401430 := ⟨z, w356815.v419109 _, w356815.v419109 _⟩

theorem congr (h : w334031 S) (e : w280625 S T) : w334031 T := let ⟨w, hw⟩ := h; ⟨w, w601326 hw e⟩

theorem v915263 (h : w334031 T) : T ≠ 0 := let ⟨w, hw⟩ := h; hw.1.v163401.v915263 w.w989443

theorem v950772 (h : w334031 T) : Integral T := let ⟨w, hw⟩ := h; hw.2.v950772 w.v950772

private theorem v241572 {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    w334031 (w127807 (X := fun i _ => Fin (n i + 1)) fun i => w472680 (S i)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨_, fun k => S (e k), fun k => n (e k)⟩,
    w280625.v230986 (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e) fun x => ?_⟩
  rw [w127807, ← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rfl

protected theorem w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, w334031 (T i)) : w334031 (w127807 T) := by
  choose z hz using h
  refine w334031.congr ?_ ⟨w356815.w127807 fun i => (hz i).1, w356815.w127807 fun i => (hz i).2⟩
  refine (v241572 (fun p : Σ i, Fin (z i).m => (z p.1).S p.2) fun p => (z p.1).n p.2).congr
    (w280625.v230986 (fun _ => Equiv.piCurry fun i j => Fin ((z i).n j + 1)) fun x => ?_)
  rw [w127807, Fintype.prod_sigma]
  rfl

protected theorem w857491 (h : w334031 T) (n : ℕ) : w334031 (w857491 n T) := w334031.w127807 (X := fun _ : Fin n => Y) fun _ => h

protected theorem w595371 (hS : w334031 S) (hT : w334031 T) : w334031 (w595371 S T) := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨w, hw⟩ := hT
  refine w334031.congr ?_ ⟨hz.1.w595371 hw.1, hz.2.w595371 hw.2⟩
  exact (w334031.w127807 fun b : Bool => w401430 (cond b z w)).congr
    ⟨w356815.sub' (fun _ x => (x true, x false)) fun x => Fintype.prod_bool _,
      w356815.sub' (fun _ x b => match b with | true => x.1 | false => x.2) fun x => by
        rw [w357961.w127807, Fintype.prod_bool]
        rfl⟩

protected theorem w472680 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    w334031 (w472680 (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine w334031.congr (S := w472680 (A := Fin (n + 1)) S) ?_
    ⟨w314150 S (by simp [hn]), w314150 S (by simp [hn])⟩
  exact ⟨⟨1, fun _ => S, fun _ => n⟩, w880083 _⟩

end w334031
end w357961.v174784
