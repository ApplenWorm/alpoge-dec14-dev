module

public import P.M80571
public import P.M13560
public import P.M22798
public import P.M93583
public import P.M10850
public import P.M34304

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w665938
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032 w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : w541013 L)

theorem w709554 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → w354910 L) (q : ν → ℕ)
    [∀ i, NeZero (q i)] (Y : ∀ i, w131897 → w778835 E.w.D (q i)) (hcard : (Fintype.card ν : ℝ) ≤ E.sc.T)
    (w604799 : ∀ i, E.w323743 m (a i) (q i)) (hY : ∀ i, w369767 (Y i)) :
    E.w.w937997 (w816080.depth E.sc m) (fun p => a p.1 p.2) (fun i => E.w.w623945 1 (Y i)) (E.w158919 a q Y) := by
  have hT : ∀ i, w733139 E.w E.sc E.w229224 E.B m (a i) := fun i =>
    ⟨(w604799 i).1, (w604799 i).2.1, E.g, E.w654594, E.w989337, (w604799 i).2.2.2.1⟩
  have h := E.ℛ.w973593 m a q Y (fun _ => 1) hcard hT (fun i => (w604799 i).2.2.2.2) hY (fun _ => le_rfl)
  simp only [one_smul] at h
  exact h

theorem w932732 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    {x y : ι} (hxy : x ≠ y) (a : ι → w354910 L) (w408410 : ∀ z, w354910.w662836 E.g m (a z)) {V : ι → w131897 → 𝓞 L}
    {z : E.w.W.M.F} (h : E.w.w937997 (w816080.depth E.sc m) (fun p => a p.1 p.2) V z) :
    E.w.w937997 (w816080.depth E.sc m) (fun i => a (w585325 x y hxy i.1) i.2)
      (fun β => V (w585325 x y hxy β)) z := by
  have hω : E.w.w231743 (w816080.depth E.sc m).ω := E.w654594.2.2.1.w131364
  have hs : ∀ i : ι × (L ≃ₐ[ℚ] L), w849085 (w816080.depth E.sc m).n (a i.1 i.2) := by
    intro i
    rw [w816080.w495889 hm hmn]
    exact ((w408410 i.1) i.2).1
  have h2 := w883580.Field.v690086.w178017.w937997.v182645 E.w hω (w585325 x y hxy).symm hs h
  simpa only [Equiv.symm_symm] using h2

theorem w573425 {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, w131897 → w778835 E.w.D (q z)} (hX : E.w295295 X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L) :
    ∀ z, w369767 (Function.update X x (E.w.w425505 1 (X x) fun o => u * E.w.w623945 1 (X y) o) z) := by
  obtain ⟨g, hg1, -⟩ := w022412.w336399.w738202 E.w X hX hxy u
  intro z
  by_cases hz : z = x
  · subst hz
    rw [Function.update_self, ← hg1]
    exact w369767.w205776 (w022412.w336399.w613329 E.w X hX z) g
  · rw [Function.update_of_ne hz]
    exact w022412.w336399.w613329 E.w X hX z

end w920300.w665938

end
