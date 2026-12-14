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
  exact congrArg W.U (show l = w757818.v156606 l.β ⟨l.x, l.mem, 0⟩ by cases l; simp [w757818.v156606])

theorem w385508 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → w757818 Q)
    (w573381 : (w757818.v956908 v l).v225906 Q) : v747052.Sub.v814383 v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.tow738040.w907786 (v747052.Sub.v814383 v fun i => W.U (l i)) = f (w757818.v956908 v l) := by
  have hC := v556251.w603950 v fun i => W.mem (l i)
  have hvol : ∀ φ, W.C.tow738040.w907786 (W.C.w247121 φ (v747052.Sub.v814383 v fun i => W.U (l i))) =
      f ((w757818.v956908 v l).w247121 φ) := fun φ => by
    rw [W.value]
    show w757818.v301926 f φ v l - _ = _
    rw [w757818.v241270]
    ring
  have hL := v556251.w981177 hC fun φ => by rw [hvol]; exact hf.w727006.w460724 hQ.zero w573381 φ
  exact ⟨hL, tendsto_nhds_unique (v556251.w078413 hL)
    ((v354363.w223312 hQ h hf w573381).congr fun φ => (hvol φ).symm)⟩

theorem w565004 (l : w757818 Q) : W.U l ∈ W.C.L Unit := by
  have w573381 : (w757818.v956908 (1 : Matrix Unit Unit ℤ) fun _ => l).v225906 Q :=
    w911996.w120854 (fun _ => l.mem) _
  simpa only [v747052.Sub.w713425] using (w385508 W 1 (fun _ => l) w573381).1

open Classical in
def w499107 (x : w142571 N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem w004125 {x : w142571 N} (hx : Q x) : w499107 W x = W.U ⟨x, hx, 0⟩ := by simp [w499107, hx]

theorem w644114 : w499107 W w142571.v665726 = W.C.o := by rw [w004125 W hQ.zero]; exact W.w231934

theorem w682672 : W.C.tow738040.v893965 fun p : {x // Q x} × ℝ => W.C.w857491 p.2 (w499107 W p.1.1) := by
  refine ⟨fun p => ?_, fun ι _ S hS ε hε => ?_⟩
  · show W.C.w857491 p.2 (w499107 W p.1.1) ∈ W.C.L Unit
    rw [w004125 W p.1.2]; exact v556251.w366062 _ (w565004 W _)
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', w681963⟩ := w801853.w253398 (U := fun p : w757818 Q × ℝ => W.C.w247121 p.2 (W.U p.1)) (fun a => by
    obtain ⟨d, hd⟩ := w801853.w006737 (fun p : {x // Q x} × ℝ => W.C.w857491 p.2 (w499107 W p.1.1))
      (⟨a.1.x, a.1.mem⟩, -a.1.β) (⟨w142571.v665726, hQ.zero⟩, a.2)
    refine ⟨d, hd.trans ?_⟩
    dsimp only
    rw [v556251.w247121, v556251.w972527, w644114, w004125 W a.1.mem, ← w648257 W a.1]) e
  exact ⟨e', by rw [w681963]; exact he⟩

def w280694 : w733841 Q f where
  T := W.C
  U := w499107 W
  U_zero := w644114 W
  mem _ hx := by rw [w004125 W hx]; exact W.mem _
  gen := w682672 W
  value s hs := by
    have e : (fun i => W.C.w857491 (-s.β i) (w499107 W (s.x i))) = fun i => W.U ⟨s.x i, hs.1 i, s.β i⟩ :=
      funext fun i => by rw [w004125 W (hs.1 i)]; exact (w648257 W ⟨s.x i, hs.1 i, s.β i⟩).symm
    show W.C.tow738040.w907786 (v747052.Sub.v814383 s.v fun i => W.C.w857491 (-s.β i) (w499107 W (s.x i))) = f s
    rw [e]; exact (w385508 W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
end v354363

end w357961
