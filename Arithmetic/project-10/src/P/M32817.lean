module

public import P.M84332
import P.M87291
import P.M10939

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {K : Type} [Field K] {M : w322504.{0} K}

structure w420888 (M : w322504.{0} K) (ι : Type) where
  π : ι →₀ M.tov747052.w775052
  idem : ∀ i, π i * π i = π i
  w775305 : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace w420888
variable {ι : Type} (G : w420888 M ι)
open Classical in
def v780494 (s : Set ι) : M.tov747052.w775052 := G.π.sum fun i f => if i ∈ s then f else 0
def v121055 (s : Set ι) : M.Sub Unit := Sub.v945542 (G.v780494 s) ⊤
def v897839 (S : M.Sub Unit) : Prop := ∀ i, S.v945542 (G.π i) ≤ S

open Classical in
private theorem w005883 (s : Set ι) : G.v780494 s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem w936783 (s : Set ι) (i : ι) : G.v780494 s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [w005883, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [ite_mul, G.idem, zero_mul]
  · intro j _ hj
    rw [ite_mul, G.w775305 j i hj, zero_mul, ite_self]
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]
theorem w861796 (i : ι) : G.v780494 {i} = G.π i := by
  rw [w005883, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun hi => by simp [Finsupp.notMem_support_iff.1 hi]
theorem w051792 (s s' : Set ι) : G.v780494 s * G.v780494 s' = G.v780494 (s ∩ s') := by
  rw [G.w005883 s', w005883 G (s ∩ s'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> by_cases h' : i ∈ s' <;> simp [h, h', w936783]
theorem w482045 : G.v780494 Set.univ = 1 := by
  simpa [v780494] using G.total
theorem w513361 {s s' : Set ι} (h : Disjoint s s') : G.v780494 (s ∪ s') = G.v780494 s + G.v780494 s' := by
  rw [w005883, w005883, w005883, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi, Set.disjoint_left.1 h hi]
  · by_cases hi' : i ∈ s' <;> simp [hi, hi']
private theorem w413679 (s s' : Set ι) (w : M.tov747052.W) : (G.v780494 s).1 ((G.v780494 s').1 w) = (G.v780494 (s ∩ s')).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (G.w051792 s s')) w
private theorem v609111 {s : Set ι} {x : Unit → M.tov747052.W} : x ∈ (G.v121055 s).1 ↔ (G.v780494 s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.w413679 s s _).trans (by rw [Set.inter_self]; rfl)
private theorem w958106 {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.v945542 (G.π i) ≤ S) :
    A.v945542 (G.v780494 s) ≤ S := by
  classical
  rw [w005883]
  refine Finset.sum_induction _ (fun f => A.v945542 f ≤ S)
    (fun f g hf hg => (Sub.w588601 f g A).trans (sup_le hf hg)) ((Sub.w661116 A).trans_le bot_le)
    fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · exact (Sub.w661116 A).trans_le bot_le
private theorem v448120 (i : ι) : G.v121055 {i} = Sub.v945542 (G.π i) ⊤ := by rw [v121055, w861796]
private theorem w992666 (s : Set ι) (f : M.tov747052.w775052) (A : M.Sub Unit) :
    A.v945542 (G.v780494 s * f) ≤ G.v121055 s := (Sub.w135733 _ _ A).trans_le ((Sub.w702029 _).monotone_l le_top)
theorem w020777 {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.v121055 s ≤ G.v121055 s' := by
  refine G.w958106 fun i hi => ?_
  by_cases h₀ : G.π i = 0
  · rw [h₀, Sub.w661116]
    exact bot_le
  · have := G.w992666 s' (G.π i) ⊤
    rwa [w936783, ite_eq_left (h i hi h₀)] at this
theorem w566913 : G.v121055 Set.univ = ⊤ := by rw [v121055, w482045, Sub.w830938]
theorem v538152 : G.v121055 ∅ = ⊥ := bot_unique (G.w958106 fun _ hi => hi.elim)
theorem v838377 (s s' : Set ι) : G.v121055 (s ∩ s') = G.v121055 s ⊓ G.v121055 s' := by
  refine le_antisymm (le_inf (G.w020777 fun _ hi _ => hi.1) (G.w020777 fun _ hi _ => hi.2)) fun x hx => ?_
  rw [v609111, ← w413679, G.v609111.1 hx.2, G.v609111.1 hx.1]
theorem v796781 {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.v121055 {i} ≤ S) : G.v121055 s ≤ S :=
  G.w958106 fun i hi => G.v448120 i ▸ h i hi
theorem w712659 {s : Set ι} {S : M.Sub Unit} {f : M.tov747052.w775052} (h : ∀ i ∈ s, (G.v121055 {i}).v945542 f ≤ S) :
    (G.v121055 s).v945542 f ≤ S :=
  (Sub.w702029 f _ _).2 (G.v796781 fun i hi => (Sub.w702029 f _ _).1 (h i hi))
theorem w651474 {f : M.tov747052.w775052} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.v121055 s).v945542 f ≤ G.v121055 (φ '' s) := by
  refine G.w712659 fun i hi => ?_
  rw [v448120, ← Sub.w135733, h i, mul_assoc, ← G.w861796 (φ i)]
  exact (G.w992666 _ _ ⊤).trans (G.w020777 fun _ e _ => ⟨i, hi, e.symm⟩)
theorem w605820 {f : M.tov747052.w775052} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.v897839 (Sub.w884235 f ⊥) := fun i => by
  rw [← Sub.w702029 f, ← Sub.w135733, h i, Sub.w135733]
  exact ((Sub.w702029 _).monotone_l ((Sub.w702029 f).l_u_le ⊥)).trans (Sub.w702029 _).l_bot.le
private theorem v897839.w449729 {G : w420888 M ι} {S : M.Sub Unit} (h : G.v897839 S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.v121055 (s ∪ s') = S ⊓ G.v121055 s ⊔ S ⊓ G.v121055 s' := by
  refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_left _ (G.w020777 fun _ hi _ => .inl hi))
    (inf_le_inf_left _ (G.w020777 fun _ hi _ => .inr hi)))
  have part : ∀ u, (fun k => (G.v780494 u).1 (x k)) ∈ (S ⊓ G.v121055 u).1 := fun u =>
    ⟨G.w958106 (fun i _ => h i) ⟨x, hx.1, rfl⟩, x, trivial, rfl⟩
  have e := G.v609111.1 hx.2
  rw [G.w513361 hs] at e
  exact Submodule.mem_sup.2 ⟨_, part s, _, part s', funext fun _ => e⟩
private theorem v897839.w724123 {G : w420888 M ι} {S : M.Sub Unit} (h : G.v897839 S) {s s' : Set ι}
    (hs : Disjoint s s') : w553964 (S ⊓ G.v121055 (s ∪ s')) = w553964 (S ⊓ G.v121055 s) + w553964 (S ⊓ G.v121055 s') := by
  rw [← w863387, ← h.w449729 hs, ← inf_inf_distrib_left, ← v838377, hs.inter_eq, v538152, inf_bot_eq,
    w629957, add_zero]
theorem v897839.w475361 {G : w420888 M ι} {S : M.Sub Unit} (h : G.v897839 S) {κ : Type} (t : Finset κ) (s : κ → Set ι)
    (hs : (t : Set κ).PairwiseDisjoint s) : w553964 (S ⊓ G.v121055 (⋃ k ∈ t, s k)) = ∑ k ∈ t, w553964 (S ⊓ G.v121055 (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [v538152, w629957]
  | insert k t hk ih =>
    have w821279 : Disjoint (s k) (⋃ j ∈ t, s j) := Set.disjoint_iUnion₂_right.2 fun j hj =>
      hs (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj hk).symm
    rw [Finset.set_biUnion_insert, h.w724123 w821279, Finset.sum_insert hk, ih (hs.subset (by simp))]
end w420888

section w141846
variable {ι : Type} [Fintype ι]
theorem w398461 (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.tov747052.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} :=
  let ⟨_, _, h⟩ := w935690.w631965 b
  ⟨_, h.w284250 U⟩
def w668941 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (w398461 b U).choose
private theorem w330258 (b : Submodule K (ι → K)) (U : M.Sub Unit) : (w668941 b U).1 = w935690.w081771 b U :=
  (w398461 b U).choose_spec
theorem w599750 {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    w668941 b U ≤ S ↔ ∀ v ∈ b, U.v345744 v ≤ S := by
  rw [Sub.v186788, w330258, Submodule.span_le]
  exact ⟨fun h v w573381 x hx => h ⟨v, w573381, Sub.w972515.1 hx⟩, fun h x ⟨v, w573381, hx⟩ => h v w573381 (Sub.w972515.2 hx)⟩
theorem w338369 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : w668941 (b ⊔ b') U = w668941 b U ⊔ w668941 b' U := by
  refine le_antisymm (w599750.2 fun v w573381 x hx => ?_) (sup_le
    (w599750.2 fun v w573381 => w599750.1 le_rfl v (Submodule.mem_sup_left w573381))
    (w599750.2 fun v w573381 => w599750.1 le_rfl v (Submodule.mem_sup_right w573381)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 w573381
  obtain ⟨w, hw, rfl⟩ := Sub.w972515.1 hx
  exact Submodule.mem_sup.2 ⟨_, w599750.1 le_rfl c hc (Sub.w972515.2 ⟨w, hw, rfl⟩),
    _, w599750.1 le_rfl c' hc' (Sub.w972515.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
theorem w033400 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : w668941 (b ⊓ b') U = w668941 b U ⊓ w668941 b' U :=
  Sub.ext fun x => by
    simp only [Sub.v105341, Submodule.mem_inf, w330258, w935690.w835585, forall_and]
    exact and_and_left
theorem w425310 (b : Submodule K (ι → K)) (U : M.Sub Unit) : w553964 (w668941 b U) = Module.finrank K b * w553964 U := by
  obtain ⟨t, s, h⟩ := w935690.w631965 b
  rw [← h.w417945 U]
  exact congrArg w553964 (Subtype.ext ((w330258 b U).trans (h.w284250 U).symm))
end w141846

section w599178
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem w187899 (hBA : B ≤ A) (t : Matrix κ κ M.tov747052.w775052) (hA : A.w499642 t ≤ A) (hB : B.w499642 t ≤ B) :
    ∃ g : (M.tow961244.v728589 A B hBA (w306537 _ _)).tov747052.w775052, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨w965147 t x.1, hA ⟨x.1, x.2, rfl⟩⟩ :=
  w935690.w187899 hBA t hA hB
def w743428 (b a : M.Sub Unit) : Subalgebra K M.tov747052.w775052 where
  carrier := {f | a.v945542 f ≤ a ∧ b.v945542 f ≤ b}
  mul_mem' {f g} hf hg := ⟨(Sub.w135733 f g a).trans_le (((Sub.w702029 f).monotone_l hg.1).trans hf.1),
    (Sub.w135733 f g b).trans_le (((Sub.w702029 f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.w588601 f g a).trans (sup_le hf.1 hg.1),
    (Sub.w588601 f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem w462466 {b a : M.Sub Unit} (h : b ≤ a) : ∃ ψ : w743428 b a →ₐ[K] (M.w023390 b a h).tov747052.w775052,
    (∀ f (S : M.Sub Unit), S ≤ a → (w991543 h Unit S).v945542 (ψ f) = w991543 h Unit (S.v945542 f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.v945542 f.1 ≤ b := by
  choose g hg using fun f : w743428 b a => w935690.w639715 h f.1 f.2.1 f.2.2
  have scalar : ∀ r, g (algebraMap K _ r) = algebraMap K _ r := fun r =>
    (hg _).v633342 (w935690.w359534 h r) (algebraMap K (w743428 b a) r).2.1
  exact ⟨{ toFun := g
           map_one' := by simpa using scalar 1
           map_zero' := by simpa using scalar 0
           map_mul' f f' := (hg _).v633342 ((hg f).mul (hg f') f'.2.1) (f * f').2.1
           map_add' f f' := (hg _).v633342 ((hg f).add (hg f') f.2.1 f'.2.1) (f + f').2.1
           commutes' := scalar },
    fun f _ hS => (hg f).w700764 f.2.1 hS, fun f => (hg f).v217028 f.2.1⟩
end w599178

end w357961.w560388.w779380
