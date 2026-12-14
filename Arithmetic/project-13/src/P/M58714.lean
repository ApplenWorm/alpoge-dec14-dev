module

public import P.M48067
public import P.M97063

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace w357961

variable {N : Type} [w855532 N] [DecidableEq N] {Q : w142571 N → Prop} {J f : w473935 N} {Δ : ℕ → w473935 N}
  {hQ : w518198 Q} {h : w887255 Q J Δ} {hf : v354363 Q J f} (W : (hf.w412887 hQ h).Real)

namespace v354363
theorem w648257 (l : w757818 Q) : W.U l = W.C.w857491 (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.w565971]
  exact congrArg W.U (by simp [v354363.w412887, w757818.v156606])

theorem w385508 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → w757818 Q)
    (w573381 : (w757818.v956908 v l).v225906 Q) : v747052.Sub.v814383 v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.tow738040.w907786 (v747052.Sub.v814383 v fun i => W.U (l i)) = f (w757818.v956908 v l) := by
  have e : ∀ φ, W.C.tow738040.w907786 (W.C.w247121 φ (v747052.Sub.v814383 v fun i => W.U (l i))) = f ((w757818.v956908 v l).w247121 φ) :=
    fun φ => (W.value φ v l).trans (sub_eq_iff_eq_add.2 (w757818.v241270 φ v l))
  have hL := v556251.w981177 (v556251.w603950 v fun i => W.mem (l i))
    fun φ => (hf.w727006.w460724 hQ.zero w573381 φ).trans (e φ).ge
  exact ⟨hL, tendsto_nhds_unique ((v556251.w078413 hL).congr e) (hf.w223312 hQ h w573381)⟩

theorem w565004 (l : w757818 Q) : W.U l ∈ W.C.L Unit := by
  have := (w385508 W 1 (fun _ : Unit => l) (w911996.w120854 (fun _ => l.mem) _)).1
  rwa [v747052.Sub.w713425] at this

open Classical in
def w499107 (x : w142571 N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem w004125 {x : w142571 N} (hx : Q x) : w499107 W x = W.U ⟨x, hx, 0⟩ := dite_eq_left hx

theorem w644114 : w499107 W w142571.v665726 = W.C.o := (w004125 W hQ.zero).trans W.w231934

theorem w682672 : W.C.tow738040.v893965 fun p : {x // Q x} × ℝ => W.C.w857491 p.2 (w499107 W p.1.1) := by
  refine ⟨fun p => v556251.w366062 _ (w004125 W p.1.2 ▸ w565004 W _), fun ι _ S hS ε hε => ?_⟩
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', w681963⟩ := w801853.w253398 (V := fun p : {x // Q x} × ℝ => W.C.w857491 p.2 (w499107 W p.1.1))
    (U := fun p : w757818 Q × ℝ => W.C.w247121 p.2 (W.U p.1)) (fun p => by
      have := w801853.w006737 (fun p : {x // Q x} × ℝ => W.C.w857491 p.2 (w499107 W p.1.1)) (⟨p.1.x, p.1.mem⟩, -p.1.β)
        (⟨_, hQ.zero⟩, p.2)
      rwa [w644114, w004125 W p.1.mem, ← w648257, ← v747052.Sub.w972527 W.C.o] at this) e
  exact ⟨e', w681963 ▸ he⟩

def w280694 : w733841 Q f where
  T := W.C
  U := w499107 W
  U_zero := w644114 W
  mem _ hx := w004125 W hx ▸ W.mem _
  gen := w682672 W
  value s hs := by
    have := (w385508 W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
    simp only [w648257 W ⟨_, _, s.β _⟩, ← w004125] at this
    exact this
end v354363

end w357961
