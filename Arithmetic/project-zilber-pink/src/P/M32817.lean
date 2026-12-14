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
  rw [w005883, Finset.sum_mul]
  by_cases hi : i ∈ G.π.support
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [G.w775305 j i hj]) (absurd hi)]
    simp [G.idem]
  · simp [Finsupp.notMem_support_iff.1 hi]
theorem w861796 (i : ι) : G.v780494 {i} = G.π i := by
  classical
  simp [w420888.v780494, Finsupp.sum, eq_comm]
theorem w051792 (s s' : Set ι) : G.v780494 s * G.v780494 s' = G.v780494 (s ∩ s') := by
  classical
  rw [w005883 G s', Finset.mul_sum, w005883 G (s ∩ s')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_ite, mul_zero, w936783]
  split_ifs <;> simp_all
theorem w482045 : G.v780494 Set.univ = 1 := by
  simpa [v780494] using G.total
theorem w513361 {s s' : Set ι} (h : Disjoint s s') : G.v780494 (s ∪ s') = G.v780494 s + G.v780494 s' := by
  classical
  simp only [w005883, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : i ∈ s <;> simp [hs, Set.disjoint_left.1 h]
private theorem w413679 (s s' : Set ι) (w : M.tov747052.W) :
    (G.v780494 s).1 ((G.v780494 s').1 w) = (G.v780494 (s ∩ s')).1 w := by
  rw [← G.w051792]; rfl
private theorem v609111 {s : Set ι} {x : Unit → M.tov747052.W} :
    x ∈ (G.v121055 s).1 ↔ (G.v780494 s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.w413679 s s _).trans (by rw [Set.inter_self]; rfl)
private theorem w958106 {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.v945542 (G.π i) ≤ S) :
    A.v945542 (G.v780494 s) ≤ S := by
  classical
  rw [w005883]
  refine Finset.sum_induction _ (fun f => A.v945542 f ≤ S)
    (fun f g hf hg => (Sub.w588601 f g A).trans (sup_le hf hg))
    (by simp [Sub.w661116]) fun i _ => ?_
  split_ifs <;> simp_all [Sub.w661116]
private theorem v448120 (i : ι) : G.v121055 {i} = Sub.v945542 (G.π i) ⊤ := by
  rw [v121055, G.w861796]
private theorem w992666 (s : Set ι) (f : M.tov747052.w775052) (A : M.Sub Unit) :
    A.v945542 (G.v780494 s * f) ≤ G.v121055 s := by
  exact (Sub.w135733 _ _ _).trans_le ((Sub.w702029 _).monotone_l le_top)
theorem w020777 {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.v121055 s ≤ G.v121055 s' := by
  refine G.w958106 fun i hi => ?_
  by_cases h0 : G.π i = 0
  · simp [h0, Sub.w661116]
  · simpa [G.w936783, h i hi h0] using G.w992666 s' (G.π i) ⊤
theorem w566913 : G.v121055 Set.univ = ⊤ := by
  rw [v121055, w482045, Sub.w830938]
theorem v538152 : G.v121055 ∅ = ⊥ := by
  simp [v121055, v780494, Finsupp.sum, Sub.w661116]
theorem v838377 (s s' : Set ι) : G.v121055 (s ∩ s') = G.v121055 s ⊓ G.v121055 s' := by
  refine le_antisymm (le_inf (G.w020777 fun i hi _ => hi.1) (G.w020777 fun i hi _ => hi.2))
    fun x ⟨h₁, h₂⟩ => G.v609111.2 ?_
  rw [← G.w413679, G.v609111.1 h₂, G.v609111.1 h₁]
theorem v796781 {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.v121055 {i} ≤ S) : G.v121055 s ≤ S := by
  exact G.w958106 fun i hi => (G.v448120 i).symm.trans_le (h i hi)
theorem w712659 {s : Set ι} {S : M.Sub Unit} {f : M.tov747052.w775052}
    (h : ∀ i ∈ s, (G.v121055 {i}).v945542 f ≤ S) :
    (G.v121055 s).v945542 f ≤ S := by
  exact (Sub.w702029 f).l_le (G.v796781 fun i hi => (Sub.w702029 f).le_u (h i hi))
theorem w651474 {f : M.tov747052.w775052} {φ : ι → ι}
    (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.v121055 s).v945542 f ≤ G.v121055 (φ '' s) := by
  refine G.w712659 fun i hi => ?_
  rw [G.v448120, ← Sub.w135733, h, ← G.w861796 (φ i), mul_assoc]
  exact (G.w992666 _ _ _).trans (G.w020777 fun j hj _ => ⟨i, hi, hj.symm⟩)
theorem w605820 {f : M.tov747052.w775052} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.v897839 (Sub.w884235 f ⊥) := by
  refine fun i => (Sub.w702029 f).le_u ?_
  rw [← Sub.w135733, h, Sub.w135733, le_bot_iff.1 ((Sub.w702029 f).l_u_le ⊥)]
  exact (Sub.w702029 _).l_bot.le
private theorem v897839.w449729 {G : w420888 M ι} {S : M.Sub Unit} (h : G.v897839 S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.v121055 (s ∪ s') = S ⊓ G.v121055 s ⊔ S ⊓ G.v121055 s' := by
  refine le_antisymm (fun x ⟨hS, hu⟩ => ?_)
    (sup_le (inf_le_inf_left _ (G.w020777 fun i hi _ => .inl hi))
    (inf_le_inf_left _ (G.w020777 fun i hi _ => .inr hi)))
  have part t : (fun _ => (G.v780494 t).1 (x ())) ∈ (S ⊓ G.v121055 t).1 :=
    ⟨G.w958106 (fun i _ => h i) ⟨x, hS, rfl⟩, (Sub.w702029 _).monotone_l le_top ⟨x, hS, rfl⟩⟩
  convert Submodule.add_mem_sup (part s) (part s') using 1
  exact funext fun _ => (G.v609111.1 hu).symm.trans (congrArg (fun f => f.1 (x ())) (G.w513361 hs))
private theorem v897839.w724123 {G : w420888 M ι} {S : M.Sub Unit} (h : G.v897839 S) {s s' : Set ι}
    (hs : Disjoint s s') : w553964 (S ⊓ G.v121055 (s ∪ s')) = w553964 (S ⊓ G.v121055 s) + w553964 (S ⊓ G.v121055 s') := by
  have e : G.v121055 s ⊓ G.v121055 s' = ⊥ := by rw [← G.v838377, hs.inter_eq, G.v538152]
  rw [h.w449729 hs, ← w863387,
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans e.le), w629957, add_zero]
theorem v897839.w475361 {G : w420888 M ι} {S : M.Sub Unit} (h : G.v897839 S) {κ : Type} (t : Finset κ)
    (s : κ → Set ι) (hs : (t : Set κ).PairwiseDisjoint s) :
    w553964 (S ⊓ G.v121055 (⋃ k ∈ t, s k)) = ∑ k ∈ t, w553964 (S ⊓ G.v121055 (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [G.v538152, w629957]
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.set_biUnion_insert, h.w724123, ih (hs.subset (by simp))]
    exact Set.disjoint_iUnion₂_right.2 fun j hj => hs (by simp) (by simp [hj])
      fun e => hk (e ▸ hj)
end w420888

section w141846
variable {ι : Type} [Fintype ι]
theorem w398461 (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K
      {x | ∃ v ∈ b, ∃ w : M.tov747052.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} := by
  obtain ⟨t, s, h⟩ := w935690.w631965 b
  exact ⟨_, h.w284250 U⟩
def w668941 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (w398461 b U).choose
private theorem w330258 (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    (w668941 b U).1 = w935690.w081771 b U := by
  exact (w398461 b U).choose_spec
theorem w599750 {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    w668941 b U ≤ S ↔ ∀ v ∈ b, U.v345744 v ≤ S := by
  show (w668941 b U).1 ≤ S.1 ↔ _
  rw [w330258, Submodule.span_le]
  constructor
  · intro hS v w573381 x hx
    obtain ⟨w, hw, rfl⟩ := Sub.w972515.1 hx
    exact hS ⟨v, w573381, w, hw, rfl⟩
  · rintro hS _ ⟨v, w573381, w, hw, rfl⟩
    exact hS v w573381 (Sub.w972515.2 ⟨w, hw, rfl⟩)
theorem w338369 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    w668941 (b ⊔ b') U = w668941 b U ⊔ w668941 b' U := by
  refine le_antisymm (w599750.2 fun v w573381 x hx => ?_)
    (sup_le (w599750.2 fun v w573381 => w599750.1 le_rfl v (Submodule.mem_sup_left w573381))
      (w599750.2 fun v w573381 => w599750.1 le_rfl v (Submodule.mem_sup_right w573381)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 w573381
  obtain ⟨w, hw, rfl⟩ := Sub.w972515.1 hx
  simp only [Pi.add_apply, add_smul]
  exact Submodule.add_mem_sup (w599750.1 le_rfl c hc (Sub.w972515.2 ⟨w, hw, rfl⟩))
    (w599750.1 le_rfl c' hc' (Sub.w972515.2 ⟨w, hw, rfl⟩))
theorem w033400 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    w668941 (b ⊓ b') U = w668941 b U ⊓ w668941 b' U := by
  ext x
  simp [w330258, w935690.w835585, forall_and] <;> tauto
theorem w425310 (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    w553964 (w668941 b U) = Module.finrank K b * w553964 U := by
  obtain ⟨t, s, h⟩ := w935690.w631965 b
  exact (congrArg w553964 (Subtype.ext ((w330258 b U).trans (h.w284250 U).symm))).trans
    (h.w417945 U)
end w141846

section w599178
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem w187899 (hBA : B ≤ A) (t : Matrix κ κ M.tov747052.w775052) (hA : A.w499642 t ≤ A)
    (hB : B.w499642 t ≤ B) :
    ∃ g : (M.tow961244.v728589 A B hBA (w306537 _ _)).tov747052.w775052, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨w965147 t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  exact w935690.w187899 hBA t hA hB
def w743428 (b a : M.Sub Unit) : Subalgebra K M.tov747052.w775052 where
  carrier := {f | a.v945542 f ≤ a ∧ b.v945542 f ≤ b}
  mul_mem' {f g} hf hg :=
    ⟨(Sub.w135733 f g a).trans_le (((Sub.w702029 f).monotone_l hg.1).trans hf.1),
    (Sub.w135733 f g b).trans_le (((Sub.w702029 f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.w588601 f g a).trans (sup_le hf.1 hg.1),
    (Sub.w588601 f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem w462466 {b a : M.Sub Unit} (h : b ≤ a) :
    ∃ ψ : w743428 b a →ₐ[K] (M.w023390 b a h).tov747052.w775052,
      (∀ f (S : M.Sub Unit), S ≤ a →
        (w991543 h Unit S).v945542 (ψ f) = w991543 h Unit (S.v945542 f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.v945542 f.1 ≤ b := by
  have ha (f : w743428 b a) : a.v945542 f.1 ≤ a := f.2.1
  choose g hg using fun f : w743428 b a => w935690.w639715 h f.1 f.2.1 f.2.2
  have e := w935690.w359534 h (R := K)
  refine ⟨{
      toFun := g
      map_one' := (hg 1).v633342 (by simpa using e 1) (ha 1)
      map_mul' := fun f f' => (hg _).v633342 ((hg f).mul (hg f') f'.2.1) (ha _)
      map_zero' := (hg 0).v633342 (by simpa using e 0) (ha 0)
      map_add' := fun f f' => (hg _).v633342 ((hg f).add (hg f') f.2.1 f'.2.1) (ha _)
      commutes' := fun r => (hg _).v633342 (e r) (ha _) },
    fun f S hS => (hg f).w700764 f.2.1 hS, fun f => (hg f).v217028 f.2.1⟩
end w599178

end w357961.w560388.w779380
