module

public import P.M32817

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w921888
open w322504 v747052

variable {K : Type} [Field K] {M : w322504.{0} K} {ι : Type} (G : w420888 M ι)

theorem w666139 (s s' : Set ι) (v : M.tov747052.W) : (G.v780494 s).1 ((G.v780494 s').1 v) = (G.v780494 (s ∩ s')).1 v := by
  rw [← G.w051792]; rfl

theorem v609111 {s : Set ι} {v : M.tov747052.W} :
    (fun _ : Unit => v) ∈ (G.v121055 s).1 ↔ (G.v780494 s).1 v = v := by
  refine ⟨fun ⟨x, _, hx⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  obtain rfl : (G.v780494 s).1 (x ()) = v := congrFun hx ()
  rw [w666139, Set.inter_self]

theorem w778424 (s : Set ι) (v : M.tov747052.W) : (fun _ : Unit => (G.v780494 s).1 v) ∈ (G.v121055 s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem w612514 : G.v780494 ∅ = 0 := by
  simp [w420888.v780494]

theorem w971984 {s : Set ι} {v : M.tov747052.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.v121055 s).1 := by
  have h0 : (G.v780494 sᶜ).1 v = 0 := by
    simp only [w420888.v780494, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by split_ifs; exacts [h i ‹_›, rfl]
  refine (v609111 G).2 ?_
  simpa [h0] using LinearMap.congr_fun (congrArg Subtype.val (by
    rw [← G.w513361 disjoint_compl_right, Set.union_compl_self, G.w482045] :
      G.v780494 s + G.v780494 sᶜ = 1)) v

theorem w179639 {s s' : Set ι} {f : M.tov747052.w775052}
    (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0) {v : M.tov747052.W}
    (w573381 : (fun _ : Unit => v) ∈ (G.v121055 s).1) : (fun _ : Unit => f.1 v) ∈ (G.v121055 s').1 := by
  refine G.w712659 (fun i hi => ?_) ⟨fun _ => v, w573381, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  have hw : (G.π i).1 (x ()) = x () := by
    rw [← G.w861796]; exact (v609111 G (v := x ())).1 hx
  refine w971984 G (v := f.1 (x ())) fun i' hi' => ?_
  rw [← hw]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (x ())

theorem w949258 {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.v780494 {i | φ i = d} = 1 := by
  rw [← G.total]
  simp only [w420888.v780494, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (φ i) (hD i hi)]
  exacts [if_pos rfl, fun b _ hb => if_neg fun h => hb (Eq.symm h)]

theorem w996276 {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.v780494 s = 0 :=
  Finset.sum_eq_zero fun i hi => if_neg (h i hi)

end w357961.w560388.w779380.w921888
