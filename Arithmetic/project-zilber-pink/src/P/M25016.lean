module

public import P.M51269

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (Is w252960 w208856 top v385934)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.w036615.Is
export _root_.w357961.w080701.w036615.Is (v807956 top)
end w357961.w534253.w357961.w080701.w036615.Is
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w406324 w264918 v777704 w583069 w244004 w606606)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w703576
export _root_.w357961.w080701.w703576 (w227749 w868448 w008213 w343035 w782485)
end w357961.w534253.w357961.w080701.w703576
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

namespace w703576
open _root_.w357961.w080701.w703576

abbrev w773382 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset v642603 := s.image fun l => v558972 q (ι l)

theorem w229241 (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => v558972 q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)

theorem w258113 {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) :
    Disjoint (w773382 q ι s) (w773382 q ι t) :=
  (Finset.disjoint_image (w229241 q ι)).2 h

theorem w896041 {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ}
    (h : a.support ⊆ s) : DependsOn (v489398 q ι a) (w773382 q ι s : Set v642603) := fun _ _ e =>
  Finsupp.sum_congr fun l hl => by
    simp only [v724479]; rw [e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]

theorem w945478 {Γ : Type} {Z : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603)) :
    w704569 Z (w886509 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) :=
  fun _ _ e => funext fun n => e n n.2

theorem w983851 (I : Finset v642603) : (w036615.v114596 I).top W = w851296 W (w886509 I) := rfl

theorem w803737 (I : Finset v642603) : (w036615.v114596 I).v480196 W = w457746 W I :=
  one_smul _ _

theorem w924746 {I : Finset v642603} {y : W.M.F} : (w036615.v114596 I).w662836 y ↔ w964890 I y := by
  show w964890 I ((1 : w328301)⁻¹ • y) ↔ _
  rw [inv_one, one_smul]

theorem w297138 {γ : w328301} {I : Finset v642603} (h : Renaming γ.1 I) :
    γ • w851296 W (w886509 I) = w851296 W (w886509 I) ∧ γ • w457746 W I = w457746 W I :=
  ⟨(w036615.v385934 ⟨γ, I⟩).symm.trans (congrArg (fun Y => W.F (w142571.F Y)) h.w901088.1),
    (w036615.w787614 (B := ⟨γ, I⟩) (B' := w036615.v114596 I) h.w901088.2).trans (one_smul _ _)⟩

theorem w390961 {x : w583508 W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : w234091 p j) {a : w617383 p j}
    (ha : w369767 (v489398 _ ι a)) : w687699 _ ι g • x (v489398 _ ι a) = x (v489398 _ ι (g.1 a)) := by
  rw [hx _ _ ha, w257700 ι (v847862 p j)]

theorem w266779 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) : w369767 (v489398 _ ι (v099498 g l)) :=
  (w834876.1 (w606606 ι (fun _ : Unit => v099498 g l)
    (linearIndependent_unique_iff.2 (w479567 g l)))).1 ()

theorem w289687 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) :
    (w636091 ι g l).top W = w851296 W (v489398 _ ι (v099498 g l)) := by
  have hc := w583069 (v847862 p j) (ι l)
  rw [w036615.v385934]; show w687699 _ ι g • w851296 W (w886509 {v558972 (p ^ (j + 1)) (ι l)}) = _
  rw [(w983851 (W := W) _).symm.trans (w036615.Is.top hc), w700113 _ (w036615.Is.v807956 hc),
    ← w037283, w257700 ι (v847862 p j)]

private theorem w594365 {K : Type} [Field K] {W : w058570 K} (q : ℕ) (ι : ℕ ↪ ℕ) :
    ∀ L : List ℕ, L.Nodup → w851296 W (w886509 (L.toFinset.image fun l => v558972 q (ι l))) =
      (L.map fun l => w851296 W (w886509 {v558972 q (ι l)})).foldr (fun a b => box a b) 0
  | [], _ => by
    rw [List.toFinset_nil, Finset.image_empty, ← w246748 (W := W) ()]
    exact w715882 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
  | a :: L, hn => by
    have hd : Disjoint ({v558972 q (ι a)} : Finset v642603) (L.toFinset.image fun l => v558972 q (ι l)) :=
      Finset.disjoint_singleton_left.2 fun hm => by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
        exact (List.nodup_cons.1 hn).1 (w229241 q ι e ▸ List.mem_toFinset.1 hx)
    rw [List.toFinset_cons, Finset.image_insert, Finset.insert_eq, w244004 hd,
      w594365 q ι L (List.nodup_cons.1 hn).2]
    rfl

theorem w120432 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    w851296 W (w886509 (w773382 q ι s)) = w381257 s fun l => w851296 W (w886509 {v558972 q (ι l)}) := by
  have := w594365 (W := W) q ι s.toList s.nodup_toList
  rwa [Finset.toList_toFinset] at this

theorem w223557 (ι : ℕ ↪ ℕ) (g : w234091 p j) (s : Finset ℕ) :
    w687699 _ ι g • w851296 W (w886509 (w773382 (p ^ (j + 1)) ι s)) = w381257 s fun l => w851296 W (v489398 _ ι (v099498 g l)) := by
  rw [w120432, w093033]
  exact w660159 fun l _ => by rw [← w289687, w036615.v385934]; rfl

theorem w581549 (ι : ℕ ↪ ℕ) {g : w234091 p j} {d : ℕ} (hg : w666990.w231743 g d) :
    w851296 W (w886509 (w490805 (p ^ (j + 1)) ι d)) =
      w381257 (Finset.range d) fun l => w851296 W (v489398 _ ι (v099498 g l)) := by
  rw [← (w297138 (W := W) (w480470 ι (v847862 p j) hg)).1]
  exact w223557 ι g (Finset.range d)

theorem w289509 (ι : ℕ ↪ ℕ) (g : w234091 p j) {s : Finset ℕ} {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    v821188 W ι g β = w381257 s fun l => w851296 W (v489398 _ ι (v099498 g l)) := by
  have e : β.support = s := by ext i; simp [Finsupp.mem_support_iff, hβ]
  rw [v821188, e]
  refine w660159 fun l hl => ?_
  rw [hβ, ite_eq_left hl, w289687]
  simp [w499190]
  rw [Real.toNNReal_of_nonpos (by norm_num), w903466.v720974, w360789]

variable [W.IsDense]

theorem w335514 {Γ : Type} [Fintype Γ] {E : w131897 → Γ} (hE : w369767 E) {x : W.M.F}
    (hx : w521195 x ∧ v050344 E x) : w227749 E x (w851296 W E) := by
  obtain ⟨_, -, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  have htop : w036615.top W B = w851296 W E := w036615.Is.top hB
  rw [← htop]
  refine ⟨hx.1, (w036615.w252960 B).1, ?_, hx.2, htop ▸ w866599 (w036615.Is.v807956 hB)⟩
  simpa using (w524001 (w036615.w224517 B) ⟨(w036615.w252960 B).1, (w036615.w208856 B).1.w590214⟩
    ⟨(w036615.w252960 B).2, (w036615.w208856 B).2.w590214⟩ hx.1 (w036615.w626181 (hx.2.on (le_of_eq hB.symm))) 1).1

variable {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : w131897 → ZMod (p ^ (j + 1))}

include h hG

omit h hG in
private theorem w185481 (hL : w369767 L) : w369767 (v040221 p j ∘ L) := by
  convert hL.comp (w904530 (ZMod.castHom (pow_dvd_pow p j.le_succ)
    (ZMod (p ^ j))).toAddMonoidHom (ZMod.ringHom_surjective _)) using 1
  funext ω
  exact (ZMod.cast_eq_val (L ω)).symm

theorem w072898 (hL : w369767 L) : w227749 L (v749107 G c L) (v749107 G c' L) := by
  have hf := w296547 h hG (c := True) hL
  have hg := w296547 h hG (c := False) hL
  have hb := (hG.w351929 h hL).2.2 1 1
  rw [one_smul, one_smul] at hb
  have hd : w227749 L (w419586 G L) (G.up (j + 1) L) := ⟨hf.1, hg.1, hb, hf.2, hg.2⟩
  unfold v749107; split_ifs
  exacts [w868448 hf.1 hf.2, hd, hd.symm, w868448 hg.1 hg.2]

theorem w497642 (hL : w369767 L) :
    w530770 (v749107 G c L) (v749107 G c' L) = j * v489123 η + if c ∧ c' then Real.log p else 0 := by
  have := (hG.w351929 h hL).1
  unfold v749107; split_ifs <;> simp_all [w206583, w044525 (G.up _ _), (hG.w990956 h hL).2,
    hG.w803044 h (w185481 hL)] <;> ring

theorem w583059 (hL : w369767 L) :
    w530770 (v749107 G c L) (w851296 W L) = j * v489123 η + if c then Real.log p else 0 := by
  unfold v749107; split_ifs
  · rw [w044525, (hG.w990956 h hL).1, add_comm]
  · rw [w044525, (hG.w649889 h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem w970776 {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hs, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem w146366 (g : w234091 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c]
    {t : Finset ℕ} (ht : ∀ i ∈ s, (v099498 g i).support ⊆ t) :
    w521195 (w381257 s fun i => v749107 G (c i) (w864189 (v099498 g i))) ∧
      v050344 (w886509 (w773382 (p ^ (j + 1)) w509575 t)) (w381257 s fun i => v749107 G (c i) (w864189 (v099498 g i))) := by
  have hm := fun i => w296547 h hG (c := c i) (w142250 g i)
  refine ⟨(w343035 (w618105 g s)
    fun i _ => w868448 (hm i).1 (hm i).2).1, ?_⟩
  exact (w822078 _).1.w381257 fun i hi =>
    (hm i).2.mono (w945478 (w896041 w509575 (ht i hi)))

end w703576

open w703576

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {w053045 w815867 : Submodule (ZMod p) (v954643 p)} {d : ℕ}

include h hG

omit h hG [W.IsDense] in
private theorem w850239 (G : w583508 W j) (d : ℕ) : w071100 G d = w251783 G 1 ∅ d :=
  w660159 fun l _ => by simp

private theorem w350375 (g : w234091 p j) {s s' : Finset ℕ} (hs : s ⊆ Finset.range d) :
    w530770 (w251783 G g s d) (w251783 G g s' d) = d * (j * v489123 η) + (s ∩ s').card * Real.log p := by
  rw [w090382, w090382, (w343035 (w618105 g _)
      fun i _ => w072898 h hG (c := i ∈ s) (c' := i ∈ s') (w142250 g i)).2.1,
    ← w970776 (Finset.inter_subset_left.trans hs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w497642 h hG (w142250 g i)]
  simp [Finset.mem_inter]

theorem w703576.w043445 {g : w234091 p j} (hg : w666990.w231743 g d) : w071100 G d = w251783 G g ∅ d := by
  rw [w850239, ← w573309 h hG (w621527 (w008213 d)), w573309 h hG (w621527 hg)]

theorem w710765 : w332852 G ⊥ d = w071100 G d :=
  (w573309 h hG (w621527 (w008213 d))).trans (w850239 G d).symm

theorem w394180 (hB : w053045 ≤ w691908 p d) :
    w332852 G w053045 (d + 1) = w332852 G w053045 d ⊞₂ G.up (j + 1) (w864189 (v663444 d)) := by
  obtain ⟨g, s, hA⟩ := w116988 hB
  rw [w573309 h hG (hA.mono (Nat.le_succ d)), w573309 h hG hA, w090382, w090382, Finset.range_add_one,
    (w992815 h hG g (insert d (Finset.range d)) (· ∈ s)).v354434 (by simp), w661912]
  have hd : d ∉ s := fun hs => by simpa using hA.2.1 hs
  rw [w000785 G hd, show v099498 g d = v663444 d from hA.1.1 d le_rfl]

theorem w386418 (hB : w053045 ≤ w691908 p d) :
    w521195 (w332852 G w053045 d) ∧ v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 d)) (w332852 G w053045 d) ∧
      ∀ u, w406324 u → 0 ≤ w530770 (w332852 G w053045 d) u := by
  obtain ⟨g, s, hA⟩ := w116988 hB
  rw [w573309 h hG hA, w090382]
  obtain ⟨hN, w683842⟩ := w146366 h hG g (Finset.range d) (· ∈ s)
    fun i hi => hA.1.2 i (Finset.mem_range.1 hi)
  refine ⟨hN, w683842, fun u hu => ?_⟩
  rw [w044525]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (w667358 u _ _)
  rw [w044525]
  exact w398690 (w428192 h hG) (w246620 h hG id) (w142250 g i) hu

theorem w054338 (hB : w053045 ≤ w691908 p d) {g : w234091 p j} (hg : w666990.w231743 g d)
    (hB' : ∀ a, w135277 a ∈ w053045 ↔ w135277 (g.1 a) ∈ w815867) : w687699 _ w509575 g • w332852 G w053045 d = w332852 G w815867 d := by
  obtain ⟨g₀, s, hA⟩ := w116988 hB
  rw [w573309 h hG hA, w573309 h hG (hA.move hg hB'), w090382, w090382, w093033]
  exact w660159 fun i _ => w390961 (w428192 h hG).eqv w509575 g (w142250 g₀ i)

theorem w945061 (hB : w053045 ≤ w691908 p d) (hB' : w815867 ≤ w691908 p d) : w530770 (w332852 G w053045 d) (w332852 G w815867 d) =
    d * (j * v489123 η) + Module.finrank (ZMod p) (w053045 ⊓ w815867 : Submodule (ZMod p) (v954643 p)) * Real.log p ∧
    w332852 G w053045 d ⊞₂ w332852 G w815867 d = w332852 G (w053045 ⊔ w815867) d ⊞₂ w332852 G (w053045 ⊓ w815867) d := by
  obtain ⟨g, s, s', h1, h2, h3, h4⟩ := w875637 hB hB'
  rw [w573309 h hG h1, w573309 h hG h2, w573309 h hG h3, w573309 h hG h4, h4.v838618]
  refine ⟨w350375 h hG g h1.2.1, ?_⟩
  have P := fun (s s' : Finset ℕ) => (w343035 (w618105 g (.range d))
    fun i _ => w072898 h hG (c := i ∈ s) (c' := i ∈ s') (w142250 g i)).2.2
  simp only [w090382]
  rw [P, P]
  refine w660159 fun i _ => ?_
  unfold v749107
  by_cases ha : i ∈ s <;> by_cases hb : i ∈ s' <;> simp [ha, hb, w661912]

theorem w703576.w604892 (hB : w053045 ≤ w691908 p d) :
    w530770 (w332852 G w053045 d) (w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d))) = w530770 (w332852 G w053045 d) (w385731 G d) := by
  obtain ⟨g, s, hA⟩ := w116988 hB
  rw [show w385731 G d = w332852 G (w691908 p d) d from rfl, w573309 h hG hA, w573309 h hG (w790139 hA.1),
    w350375 h hG g hA.2.1, w581549 w509575 hA.1, w090382,
    (w343035 (w618105 g _) fun i _ =>
      w335514 (w142250 g i) (w296547 h hG (w142250 g i))).2.1,
    Finset.inter_eq_left.2 hA.2.1, ← w970776 hA.2.1]
  exact Finset.sum_congr rfl fun i _ => w583059 h hG (w142250 g i)

theorem w145789 (hB : w053045 ≤ w691908 p d) {a : w617383 p j} (ha : w135277 a ≠ 0)
    (w437290 : a.support ⊆ Finset.range d) : w530770 (w332852 G w053045 d) (G.up (j + 1) (w864189 a)) = j * v489123 η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := w954484 hB ha w437290
  rw [w573309 h hG hA, w090382, ← hga, ← w000785 G (Finset.notMem_empty i),
    (w782485 (w618105 g _)
      (fun k _ => w296547 h hG (w142250 g k)) (Finset.mem_range.2 hi)
      (w072898 h hG (w142250 g i))).1,
    w497642 h hG (w142250 g i)]
  simp

theorem w703576.w699554 {a : w617383 p j} (ha : w135277 a ≠ 0) (w437290 : a.support ⊆ Finset.range d) :
    w530770 (w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d))) (G.up (j + 1) (w864189 a)) = j * v489123 η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := w954484 (w053045 := ⊥) bot_le ha w437290
  have hD := fun k => w335514 (w142250 g k) (w296547 h hG (c := False) (w142250 g k))
  have hU := hG.w649889 h j.le_succ
  rw [w581549 w509575 hA.1, ← hga,
    (w782485 (w618105 g _)
      (fun k _ => ⟨(hD k).w350471, (hD k).fix'⟩) (Finset.mem_range.2 hi)
      (w335514 (w142250 g i) ⟨hU.1.w252960 _ (w142250 g i), hU.1.eqv.v062926 (w142250 g i)⟩).symm).1]
  exact hU.2.2.2.2.1 _ (w142250 g i)

theorem w743419 {a : w617383 p j} (ha : w135277 a ≠ 0) (w437290 : a.support ⊆ Finset.range d) :
    w419586 G (w864189 a) ⊞₂ w071100 G d = w332852 G (Submodule.span (ZMod p) {w135277 a}) d ⊞₂ G.up (j + 1) (w864189 a) := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := w954484 (w053045 := ⊥) bot_le ha w437290
  have hA1 := w835021 hA.1 hi
  rw [hga] at hA1
  have P := fun (s : Finset ℕ) (c : Prop) [Decidable c] => (w782485
    (x := fun k => v749107 G (k ∈ s) (w864189 (v099498 g k))) (w618105 g _)
    (fun k _ => w296547 h hG (w142250 g k)) (Finset.mem_range.2 hi)
    (w072898 h hG (c := i ∈ s) (c' := c) (w142250 g i))).2
  rw [w573309 h hG hA1, w043445 h hG hA.1, w090382, w090382, w661912 (w419586 G _), ← hga,
    ← w795465 G (Finset.mem_singleton_self i), ← w000785 G (Finset.notMem_empty i), P, P]
  refine w660159 fun k _ => ?_
  unfold v749107
  by_cases hk : k = i
  · subst hk; simp [w661912]
  · simp [hk]

end w357961.w534253.w357961.w080701
