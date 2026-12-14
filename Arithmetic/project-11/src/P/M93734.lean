import P.M74285
import P.M31879

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466 w357961.w080701.w368836

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}

private theorem w686977 {m : ℕ} (E₁ E₂ : w131897 → ZMod m) : v642264 E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [v642264]

private theorem w348571 {m : ℕ} (E₁ E₂ : w131897 → ZMod m) : v642264 E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [v642264]

private theorem w246462 {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w369767 (w117678 p 0 ∘ L) ∧ w369767 (w467582 p j ∘ L) ∧ Indep (w117678 p 0 ∘ L) (w467582 p j ∘ L) :=
  w250976.1 (w879404 hL (w660867 j))

private theorem w716200 {c : ℝ≥0} {x : w583508 W j} (hx : w762319 x) : w762319 (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := w246462 hL
  · simp only [pre]
    rw [w497732, smul_comm, w700113 g e.1, hx.eqv g _ L₁]
    rfl
  · exact (w025576 ind ((w386961 e.1).smul c) ((w140289 _).1.smul c _ (w866599 e.1)) (hx.eqv.v062926 L₁)).2
      (hx.w252960 _ L₁)

omit [W.IsDense] in
private theorem w680354 (c : ℝ≥0) : w762319 fun E : w131897 → ZMod (p ^ j) => c • w851296 W E :=
  ⟨fun g E hE => by rw [smul_comm, w700113 g hE.1], fun _ hE => (w386961 hE.1).smul c⟩

omit [W.IsDense] in
private theorem w432465 (c : ℝ≥0) {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    pre c (fun E : w131897 → ZMod (p ^ j) => c • w851296 W E) L = c • w851296 W L := by
  have split : w851296 W L = w851296 W (w117678 p 0 ∘ L) ⊞₂ w851296 W (w467582 p j ∘ L) :=
    (w715882 (fun _ _ e => (w660867 j).1 e) (w733382 (fun y => (w117678 p 0 y, w467582 p j y)) L)).trans
      (w878789 (w246462 hL).2.2).1
  simp only [pre]
  rw [split, w658576]

private theorem w496294 (w460165 : w566130) {c : ℝ≥0} {x x' : w583508 W j} (hx : w762319 x) (hF : Le x fun E => c • w851296 W E)
    (hx' : w762319 x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := w460165 hx hF hx' L L' hL 1
  have zero := w460165 hx hF hx' L L' hL 0
  rw [w686977, w686977, h _ _ (w536229 hL (w628907 j) (w628907 j))] at one
  rw [w348571, w348571] at zero
  rw [one, zero]

theorem w369580 (w569152 : w566130) : w561869 := by
  intro p _ _ W _ j c x hx hF
  refine ⟨w716200 hx, fun L L' hL => ?_, fun x' hx' h => w496294 w569152 hx hF hx' h⟩
  have := w496294 w569152 hx hF (w680354 c) hF L L' hL
  rwa [w432465 c (w250976.1 hL).2.1] at this

end w439130.E.w999802
