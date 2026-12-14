module

public import P.M50433

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

namespace w703576
abbrev w773382 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset v642603 := s.image fun l => v558972 q (ι l)
theorem w229241 (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => v558972 q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)
theorem w258113 {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (w773382 q ι s) (w773382 q ι t) :=
  (Finset.disjoint_image (w229241 q ι)).2 h
theorem w896041 {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ} (h : a.support ⊆ s) :
    DependsOn (v489398 q ι a) (w773382 q ι s : Set v642603) := fun ω ω' e =>
  Finsupp.sum_congr fun l hl => by
    rw [v724479, v724479, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]
theorem w945478 {Γ : Type} {Z : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603)) : w704569 Z (w886509 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩
theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) := fun _ _ e => funext fun n => e n n.2
theorem w983851 (I : Finset v642603) : (w036615.v114596 I).top W = w851296 W (w886509 I) := rfl
theorem w803737 (I : Finset v642603) : (w036615.v114596 I).v480196 W = w457746 W I := one_smul _ _
theorem w924746 {I : Finset v642603} {y : W.M.F} : (w036615.v114596 I).w662836 y ↔ w964890 I y := by
  rw [w036615.w662836, w036615.v114596, inv_one, one_smul]
theorem w297138 {γ : w328301} {I : Finset v642603} (h : Renaming γ.1 I) :
    γ • w851296 W (w886509 I) = w851296 W (w886509 I) ∧ γ • w457746 W I = w457746 W I := by
  refine ⟨?_, (w036615.w787614 (B := ⟨γ, I⟩) (B' := .v114596 I) h.w901088.2).trans (w803737 I)⟩
  rw [← w036615.v385934 ⟨γ, I⟩, w036615.top, w036615.v910903, h.w901088.1]
  rfl

theorem w390961 {x : w583508 W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : w234091 p j) {a : w617383 p j} (ha : w369767 (v489398 _ ι a)) :
    w687699 _ ι g • x (v489398 _ ι a) = x (v489398 _ ι (g.1 a)) := by rw [hx _ _ ha, w257700 ι (v847862 p j)]
theorem w266779 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) : w369767 (v489398 _ ι (v099498 g l)) := by
  rw [← w257700 ι (v847862 p j), w037283]
  exact ((w834876.1 (w750216 (v847862 p j) ⟨fun _ : Unit => ι l, fun _ _ _ => rfl⟩)).1 ()).w205776 _
theorem w289687 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) : (w636091 ι g l).top W = w851296 W (v489398 _ ι (v099498 g l)) := by
  rw [← w390961 w401404 ι g (a := v663444 l) (w266779 ι 1 l), w037283, ← (w583069 (v847862 p j) (ι l)).top,
    ← (w036615.w623670 _ _).1, w036615.move, w036615.v114596, mul_one, w636091]
theorem w120432 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    w851296 W (w886509 (w773382 q ι s)) = w381257 s fun l => w851296 W (w886509 {v558972 q (ι l)}) := by
  have list : ∀ t : List ℕ, t.Nodup →
      w851296 W (w886509 (w773382 q ι t.toFinset)) = (t.map fun l => w851296 W (w886509 {v558972 q (ι l)})).foldr (· ⊞₂ ·) 0 := fun t ht => by
    induction t with
    | nil => exact (w715882 (fun _ _ _ => funext fun n => absurd n.2 (by simp)) fun _ _ _ => rfl).trans (w246748 ())
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 ht
      rw [List.toFinset_cons, Finset.insert_eq, w773382, Finset.image_union, w244004 (w258113 (by simpa using ha)),
        ih ht, w773382, Finset.image_singleton]
      rfl
  have := list _ s.nodup_toList
  rwa [Finset.toList_toFinset] at this
theorem w223557 (ι : ℕ ↪ ℕ) (g : w234091 p j) (s : Finset ℕ) :
    w687699 _ ι g • w851296 W (w886509 (w773382 (p ^ (j + 1)) ι s)) = w381257 s fun l => w851296 W (v489398 _ ι (v099498 g l)) := by
  rw [w120432, w093033]
  exact w660159 fun l _ => ((w636091 ι g l).v385934.symm).trans (w289687 ι g l)
theorem w581549 (ι : ℕ ↪ ℕ) {g : w234091 p j} {d : ℕ} (hg : w666990.w231743 g d) :
    w851296 W (w886509 (w490805 (p ^ (j + 1)) ι d)) = w381257 (Finset.range d) fun l => w851296 W (v489398 _ ι (v099498 g l)) := by
  rw [← w223557, ← (w297138 (w480470 ι (v847862 p j) hg)).1]
  rfl
theorem w289509 (ι : ℕ ↪ ℕ) (g : w234091 p j) {s : Finset ℕ} {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    v821188 W ι g β = w381257 s fun l => w851296 W (v489398 _ ι (v099498 g l)) := by
  have supp : β.support = s := by
    ext i
    simp [hβ]
  rw [v821188, supp]
  exact w660159 fun l hl => by simp [w499190, hβ, hl, w289687, Real.toNNReal_of_nonpos]

variable [W.IsDense]
theorem w335514 {Γ : Type} [Fintype Γ] {E : w131897 → Γ} (hE : w369767 E) {x : W.M.F} (hx : w521195 x ∧ v050344 E x) :
    w227749 E x (w851296 W E) := by
  obtain ⟨E', -, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  refine ⟨hx.1, w386961 hE.1, ?_, hx.2, w866599 hE.1⟩
  simpa [hB.top] using (w524001 B.w224517 ⟨B.w252960.1, B.w208856.1.w590214⟩ ⟨B.w252960.2, B.w208856.2.w590214⟩ hx.1
    (w036615.w626181 (hx.2.on hB.ge)) 1).1

variable {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : w131897 → ZMod (p ^ (j + 1))}
include h hG
theorem w072898 (hL : w369767 L) : w227749 L (v749107 G c L) (v749107 G c' L) := by
  have w982834 : w521195 (w419586 G L ⊞₂ G.up (j + 1) L) := by simpa using (hG.w351929 h hL).2.2 1 1
  refine ⟨(w296547 h hG hL).1, (w296547 h hG hL).1, ?_, (w296547 h hG hL).2, (w296547 h hG hL).2⟩
  by_cases e : c ↔ c'
  · rw [show v749107 G c' L = v749107 G c L from if_congr e.symm rfl rfl]
    exact (w868448 (w296547 h hG hL).1 (w296547 h hG hL).2).box
  · by_cases hc : c
    · rwa [w795465 G hc, w000785 G (by tauto)]
    · rwa [w000785 G hc, w795465 G (by tauto), w661912]
theorem w497642 (hL : w369767 L) : w530770 (v749107 G c L) (v749107 G c' L) = j * v489123 η + if c ∧ c' then Real.log p else 0 := by
  have w982834 := (hG.w351929 h hL).1
  by_cases hc : c <;> by_cases hc' : c' <;> simp only [v749107, hc, hc', ite_true, ite_false, and_true, and_false]
  · rw [w206583, (hG.w990956 h hL).2, add_comm]
  · rw [w982834, add_zero]
  · rw [w044525, w982834, add_zero]
  · rw [w206583, hG.w803044 h (hL.comp (w884073 j.le_succ)), add_zero]
theorem w583059 (hL : w369767 L) : w530770 (v749107 G c L) (w851296 W L) = j * v489123 η + if c then Real.log p else 0 := by
  by_cases hc : c <;> simp only [v749107, hc, ite_true, ite_false]
  · rw [w044525, (hG.w990956 h hL).1, add_comm]
  · rw [w044525, (hG.w649889 h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem w970776 {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  simp [Finset.sum_add_distrib, Finset.inter_eq_right.2 hs]

theorem w146366 (g : w234091 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] {t : Finset ℕ}
    (ht : ∀ i ∈ s, (v099498 g i).support ⊆ t) : w521195 (w381257 s fun i => v749107 G (c i) (w864189 (v099498 g i))) ∧
      v050344 (w886509 (w773382 (p ^ (j + 1)) w509575 t)) (w381257 s fun i => v749107 G (c i) (w864189 (v099498 g i))) :=
  ⟨(w343035 (Z := fun i => w864189 (v099498 g i)) (w618105 g s) fun i _ => w072898 (c' := True) h hG (w142250 g i)).1,
    (w140289 _).1.w381257 fun i hi =>
      (w296547 h hG (w142250 g i)).2.mono (w945478 (w896041 w509575 (ht i hi)))⟩
end w703576
open w703576

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {w053045 w815867 : Submodule (ZMod p) (v954643 p)} {d : ℕ}
include h hG
theorem w703576.w043445 {g : w234091 p j} (hg : w666990.w231743 g d) : w071100 G d = w251783 G g ∅ d :=
  w121544 h hG (w621527 hg) (w621527 (w008213 d))
theorem w710765 : w332852 G ⊥ d = w071100 G d := (w573309 h hG (w621527 (w008213 d))).trans rfl
theorem w394180 (hB : w053045 ≤ w691908 p d) : w332852 G w053045 (d + 1) = w332852 G w053045 d ⊞₂ G.up (j + 1) (w864189 (v663444 d)) := by
  obtain ⟨g, s, ha⟩ := w116988 (j := j) hB
  rw [w573309 h hG ha, w573309 h hG (ha.mono d.le_succ), w090382, Finset.range_add_one,
    (w992815 h hG g _ _).v354434 Finset.notMem_range_self, w661912,
    w000785 G fun hd => Finset.notMem_range_self (ha.2.1 hd), v099498, ha.1.1 d le_rfl, w090382]
theorem w386418 (hB : w053045 ≤ w691908 p d) :
    w521195 (w332852 G w053045 d) ∧ v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 d)) (w332852 G w053045 d) ∧ ∀ u, w406324 u → 0 ≤ w530770 (w332852 G w053045 d) u := by
  obtain ⟨g, s, ha⟩ := w116988 (j := j) hB
  have basic := w146366 h hG g (Finset.range d) (· ∈ s) fun i hi => ha.1.2 i (Finset.mem_range.1 hi)
  rw [w573309 h hG ha]
  refine ⟨basic.1, basic.2, fun u hu => ?_⟩
  rw [w044525]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (w667358 u _ _)
  rw [w044525]
  exact w398690 (w428192 (c := i ∈ s) h hG) (w246620 h hG id) (w142250 g i) hu
theorem w054338 (hB : w053045 ≤ w691908 p d) {g : w234091 p j} (hg : w666990.w231743 g d) (hB' : ∀ a, w135277 a ∈ w053045 ↔ w135277 (g.1 a) ∈ w815867) :
    w687699 _ w509575 g • w332852 G w053045 d = w332852 G w815867 d := by
  obtain ⟨k, s, ha⟩ := w116988 (j := j) hB
  rw [w573309 h hG ha, w573309 h hG (ha.move hg hB'), w090382, w093033]
  exact w660159 fun i _ => w390961 (w428192 h hG).eqv w509575 g (w142250 k i)
theorem w945061 (hB : w053045 ≤ w691908 p d) (hB' : w815867 ≤ w691908 p d) : w530770 (w332852 G w053045 d) (w332852 G w815867 d) =
    d * (j * v489123 η) + Module.finrank (ZMod p) (w053045 ⊓ w815867 : Submodule (ZMod p) (v954643 p)) * Real.log p ∧
    w332852 G w053045 d ⊞₂ w332852 G w815867 d = w332852 G (w053045 ⊔ w815867) d ⊞₂ w332852 G (w053045 ⊓ w815867) d := by
  obtain ⟨g, s, s', a, a', sup, inf⟩ := w875637 (j := j) hB hB'
  have prod := fun t t' : Finset ℕ => w343035 (Z := fun i => w864189 (v099498 g i)) (w618105 g (Finset.range d))
    fun i _ => w072898 (c := i ∈ t) (c' := i ∈ t') h hG (w142250 g i)
  rw [w573309 h hG a, w573309 h hG a', w573309 h hG sup, w573309 h hG inf, w090382, w090382, w090382, w090382, (prod s s').2.1,
    (prod s s').2.2, (prod _ _).2.2, inf.v838618, ← w970776 inf.2.1]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, w660159 fun i _ => ?_⟩
  · simp only [w497642 h hG (w142250 g i), Finset.mem_inter]
  · by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s' <;> simp [v749107, hi, hi', w661912]
theorem w703576.w604892 (hB : w053045 ≤ w691908 p d) : w530770 (w332852 G w053045 d) (w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d))) =
    w530770 (w332852 G w053045 d) (w385731 G d) := by
  rw [w385731, (w945061 h hG hB le_rfl).1, inf_eq_left.2 hB]
  obtain ⟨g, s, a⟩ := w116988 (j := j) hB
  rw [w573309 h hG a, w581549 w509575 a.1, w090382, a.v838618, ← w970776 a.2.1,
    (w343035 (Z := fun i => w864189 (v099498 g i)) (w618105 g (Finset.range d))
      fun i _ => w335514 (w142250 g i) (w296547 h hG (w142250 g i))).2.1]
  exact Finset.sum_congr rfl fun i _ => w583059 h hG (w142250 g i)
theorem w145789 (hB : w053045 ≤ w691908 p d) {a : w617383 p j} (ha : w135277 a ≠ 0) (w437290 : a.support ⊆ Finset.range d) :
    w530770 (w332852 G w053045 d) (G.up (j + 1) (w864189 a)) = j * v489123 η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := w954484 hB ha w437290
  rw [w573309 h hG ad, w090382, ← w000785 G not_false, (w782485 (Z := fun i => w864189 (v099498 g i)) (w618105 g _)
    (fun i _ => w296547 h hG (w142250 g i)) (Finset.mem_range.2 hi) (w072898 h hG (w142250 g i))).1,
    w497642 h hG (w142250 g i)]
  simp
theorem w703576.w699554 {a : w617383 p j} (ha : w135277 a ≠ 0) (w437290 : a.support ⊆ Finset.range d) :
    w530770 (w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d))) (G.up (j + 1) (w864189 a)) = j * v489123 η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := w954484 (w053045 := ⊥) bot_le ha w437290
  have u := w142250 g
  rw [w581549 w509575 ad.1, ← w000785 G not_false, (w782485 (Z := fun i => w864189 (v099498 g i)) (w618105 g _)
    (fun i _ => ⟨w386961 (u i).1, w866599 (u i).1⟩) (Finset.mem_range.2 hi) (w335514 (u i) (w296547 h hG (u i))).symm).1,
    w044525, w583059 h hG (u i)]
  simp
theorem w743419 {a : w617383 p j} (ha : w135277 a ≠ 0) (w437290 : a.support ⊆ Finset.range d) :
    w419586 G (w864189 a) ⊞₂ w071100 G d = w332852 G (Submodule.span (ZMod p) {w135277 a}) d ⊞₂ G.up (j + 1) (w864189 a) := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := w954484 (w053045 := ⊥) bot_le ha w437290
  have prod := fun (t : Finset ℕ) (c : Prop) [Decidable c] => (w782485 (Z := fun i => w864189 (v099498 g i)) (w618105 g _)
    (fun i _ => w296547 (c := i ∈ t) h hG (w142250 g i)) (Finset.mem_range.2 hi)
    (w072898 (c' := c) h hG (w142250 g i))).2
  rw [w573309 h hG (w835021 ad.1 hi), w043445 h hG ad.1, w661912, ← w795465 G trivial, ← w000785 G not_false,
    w090382, w090382, prod, prod]
  refine w660159 fun i' _ => ?_
  by_cases e : i' = i <;> simp [v749107, e, w661912]

end w357961.w080701
