module

public import P.M32817

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w921888
open w322504 v747052

variable {K : Type} [Field K] {M : w322504.{0} K} {ι : Type} (G : w420888 M ι)

theorem w666139 (s s' : Set ι) (v : M.tov747052.W) : (G.v780494 s).1 ((G.v780494 s').1 v) = (G.v780494 (s ∩ s')).1 v :=
  LinearMap.congr_fun (congrArg Subtype.val (G.w051792 s s')) v

theorem v609111 {s : Set ι} {v : M.tov747052.W} : (fun _ : Unit => v) ∈ (G.v121055 s).1 ↔ (G.v780494 s).1 v = v := by
  refine ⟨fun ⟨u, _, e⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  have e : (G.v780494 s).1 (u ()) = v := congrFun e ()
  rw [← e, w666139, Set.inter_self]

theorem w778424 (s : Set ι) (v : M.tov747052.W) : (fun _ : Unit => (G.v780494 s).1 v) ∈ (G.v121055 s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem w612514 : G.v780494 ∅ = 0 := by simp [w420888.v780494]

theorem w971984 {s : Set ι} {v : M.tov747052.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.v121055 s).1 := by
  have split : G.v780494 s + G.v780494 sᶜ = 1 := by rw [← G.w513361 disjoint_compl_right, Set.union_compl_self, G.w482045]
  have off : (G.v780494 sᶜ).1 v = 0 := by
    rw [w420888.v780494, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    exacts [h i hi, rfl]
  have sum : (G.v780494 s).1 v + (G.v780494 sᶜ).1 v = v := LinearMap.congr_fun (congrArg Subtype.val split) v
  rwa [off, add_zero, ← v609111] at sum

theorem w179639 {s s' : Set ι} {f : M.tov747052.w775052} (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0)
    {v : M.tov747052.W} (w573381 : (fun _ : Unit => v) ∈ (G.v121055 s).1) : (fun _ : Unit => f.1 v) ∈ (G.v121055 s').1 := by
  refine G.w712659 (f := f) (fun i hi => ?_) ⟨_, w573381, rfl⟩
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  refine w971984 G (v := f.1 ((G.v780494 {i}).1 (u ()))) fun i' hi' => ?_
  rw [G.w861796]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (u ())

theorem w949258 {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.v780494 {i | φ i = d} = 1 := by
  classical
  rw [← G.total]
  simp only [w420888.v780494, Finsupp.sum, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (φ i) (fun d _ hd => ite_eq_right hd.symm) fun h => absurd (hD i hi) h, ite_eq_left rfl]

theorem w996276 {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.v780494 s = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)

end w357961.w560388.w779380.w921888
