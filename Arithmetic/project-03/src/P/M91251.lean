module
public import P.M20973

@[expose] public section

noncomputable section
namespace w439130.w843312.w448691
open NumberField w439130.V

variable {k L F : Type} [Field k] [Field L] [Algebra k L] [Field F] [NumberField F]

open Classical in
private def v124596 (z : v294081 L F) (S Ξ : Finset L) (w : FinitePlace F) : Finset L :=
  Ξ.filter fun u => (∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1

private lemma w018159 {z : v294081 L F} {S Ξ : Finset L} {w : FinitePlace F} {u : L} :
    u ∈ v124596 z S Ξ w ↔ u ∈ Ξ ∧ ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) := by
  classical
  unfold v124596
  rw [Finset.mem_filter]

private lemma w552214 {z : v294081 L F} {S Ξ : Finset L} {w : FinitePlace F} (w943557 : Ξ.Nonempty)
    (hunit : (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ, w (z.val u) = 1) : (v124596 z S Ξ w).Nonempty := by
  by_cases hS : ∀ c ∈ S, w (z.val c) = 1
  · obtain ⟨u, hu, hw⟩ := hunit hS
    exact ⟨u, w018159.2 ⟨hu, fun _ => hw⟩⟩
  · obtain ⟨u, hu⟩ := w943557
    exact ⟨u, w018159.2 ⟨hu, fun h => absurd h hS⟩⟩

theorem w607081 : w279819 := by
  intro k L F _ _ _ _ _ M _ D z S Ξ E w943557 w579418 hunit w740289
  classical
  choose a ha using fun i (v : InfinitePlace F) =>
    Finset.exists_mem_eq_sup' (w943557 i) (fun u => v (z.val (D i u / u)))
  choose b hb using fun i (w : FinitePlace F) =>
    Finset.exists_mem_eq_sup' (w552214 (z := z) (S := S) (w := w) (w943557 i) (hunit w i))
      (fun u => w (z.val (D i u / u)))
  have w928134 : ∀ i v, a i v ∈ Ξ i := fun i v => (ha i v).1
  have w157570 : ∀ i w, b i w ∈ Ξ i := fun i w => (w018159.1 (hb i w).1).1
  refine ⟨fun i v => v (z.val (D i (a i v) / a i v)), fun i w => w (z.val (D i (b i w) / b i w)),
    fun i v => ?_, fun i w => ?_, fun i => ?_, fun i v u hu => ?_, fun i w u hu hadm => ?_,
    fun i v => ⟨a i v, w928134 i v, rfl⟩, ?_⟩
  · exact (AbsoluteValue.pos_iff _).2 (w579418 i _ (w928134 i v))
  · exact (AbsoluteValue.pos_iff _).2 (w579418 i _ (w157570 i w))
  · refine ((Ξ i).finite_toSet.biUnion fun u hu =>
      FinitePlace.hasFiniteMulSupport (w579418 i u hu)).subset fun w hw => ?_
    exact Set.mem_biUnion (w157570 i w) hw
  · exact (Finset.le_sup' (fun u => v (z.val (D i u / u))) hu).trans_eq (ha i v).2
  · exact (Finset.le_sup' (fun u => w (z.val (D i u / u))) (w018159.2 ⟨hu, hadm⟩)).trans_eq (hb i w).2
  · exact w740289 a b w928134 w157570 fun w hS i => (w018159.1 (hb i w).1).2 hS

end w439130.w843312.w448691
