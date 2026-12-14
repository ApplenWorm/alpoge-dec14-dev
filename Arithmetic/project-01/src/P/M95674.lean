module

public import P.M26109

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j d : ℕ}

namespace w703576
theorem w730631 [W.IsDense] {I : Finset v642603} {y : W.M.F} (hy : w964890 I y) :
    w903466.w478944 (w457746 W I) (w851296 W (w886509 I)) y := w903466.w478944.symm (((w616543 I).w584887 y).1 hy.w990904)
theorem w355368 (I : Finset v642603) : w457746 W I ⊞₂ w851296 W (w886509 I) = 0 := (w661912 _ _).trans (w616543 I)
theorem w249741 [W.IsDense] {I : Finset v642603} {x y : W.M.F} (hx : w964890 I x) (hy : w964890 I y) :
    x ⊞₂ (y ⊞₂ w457746 W I) = x ⊞₂ y ⊞₂ w457746 W I := (w903466.w478944.v084743 (w355368 I) (w730631 hx) (w730631 hy)).symm
theorem w904688 {g : w234091 p j} (hg : w666990.w231743 g d) {i : ℕ} (hi : i < d) : (w636091 w509575 g i).v480196 W =
    w381257 ((Finset.range d).erase i) (fun i' => w851296 W (w864189 (v099498 g i'))) ⊞₂ w457746 W (w490805 (p ^ (j + 1)) w509575 d) := by
  have names : w773382 (p ^ (j + 1)) w509575 {i} ∪ w773382 (p ^ (j + 1)) w509575 ((Finset.range d).erase i) =
      w490805 (p ^ (j + 1)) w509575 d := by
    rw [← Finset.image_union, ← Finset.insert_eq, Finset.insert_erase (Finset.mem_range.2 hi), w490805]
  rw [← w223557, ← (w297138 (w480470 w509575 (v847862 p j) hg)).2, ← w497732, ← names,
    ← w841144 (w258113 (by simp)), w773382, Finset.image_singleton, w036615.v480196, w636091]

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G) {g : w234091 p j}
include h hG
theorem w789232 {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) : w521195 (w686899 D η l j L) ∧ v050344 L (w686899 D η l j L) :=
  ⟨(hG.w955512 h).w252960 L hL, (hG.w955512 h).eqv.v062926 hL⟩
theorem w884610 {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) : w227749 L (w419586 G L) (w686899 D η l j L) :=
  ⟨(hG.w628497 h).w252960 L hL, (w789232 h hG hL).1, hG.w427619 h hL ▸ w386961 hL.1, (hG.w628497 h).eqv.v062926 hL,
    (w789232 h hG hL).2⟩
theorem w363585 (g : w234091 p j) (s : Finset ℕ) {t : Finset ℕ} (ht : ∀ i ∈ s, (v099498 g i).support ⊆ t) :
    w521195 (w381257 s fun i => w686899 D η l j (w864189 (v099498 g i))) ∧
      v050344 (w886509 (w773382 (p ^ (j + 1)) w509575 t)) (w381257 s fun i => w686899 D η l j (w864189 (v099498 g i))) :=
  ⟨(w343035 (Z := fun i => w864189 (v099498 g i)) (w618105 g s) fun i _ => (w884610 h hG (w142250 g i)).symm).1,
    (w140289 _).1.w381257 fun i hi =>
      (w789232 h hG (w142250 g i)).2.mono (w945478 (w896041 w509575 (ht i hi)))⟩
theorem w632073 (hg : w666990.w231743 g d) : w385731 G d = w381257 (Finset.range d) fun i => w419586 G (w864189 (v099498 g i)) :=
  (w573309 h hG (w790139 hg)).trans (w660159 fun _ hi => ite_eq_left hi)
theorem w829350 (hg : w666990.w231743 g d) : w385731 G d ⊞₂ w381257 (Finset.range d) (fun i => w686899 D η l j (w864189 (v099498 g i))) =
    w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d)) := by
  rw [w632073 h hG hg, w581549 w509575 hg, (w343035 (Z := fun i => w864189 (v099498 g i)) (w618105 g _)
    fun i _ => w884610 h hG (w142250 g i)).2.2]
  exact w660159 fun i _ => hG.w427619 h (w142250 g i)
theorem w703288 {w053045 : Submodule (ZMod p) (v954643 p)} (hB : w053045 ≤ w691908 p d) :
    w964890 (w490805 (p ^ (j + 1)) w509575 d) (w332852 G w053045 d) := (w386418 h hG hB).2.1.w658189 (w866709 _)
end w703576
open w703576

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
include h hG
theorem w521168 {g : w234091 p j} (hg : w666990.w231743 g d) : w560912.w880964 (w385731 G d) (w100423 D η l g d) ∧ w521195 (w100423 D η l g d) ∧
    w964890 (w490805 (p ^ (j + 1)) w509575 d) (w100423 D η l g d) ∧
    (∀ w053045 d', w053045 ≤ w691908 p d → d ≤ d' → w560912.w746031 (w385731 G d) (w100423 D η l g d) (w332852 G w053045 d')) ∧
    ∀ a : w617383 p j, w135277 a ≠ 0 → a.support ⊆ Finset.range d →
      w560912.w746031 (w385731 G d) (w100423 D η l g d) (G.up (j + 1) (w864189 a)) := by
  obtain ⟨cN, cF⟩ := w363585 h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hV : w521195 (w385731 G d) ∧ (w036615.v114596 (w490805 (p ^ (j + 1)) w509575 d)).w662836 (w385731 G d) :=
    ⟨(w386418 h hG le_rfl).1, w924746.2 (w703288 h hG le_rfl)⟩
  obtain ⟨w224517, w252960, on, w990904⟩ := v387518 hV ⟨cN, w924746.2 (cF.w658189 (w866709 _))⟩ (w829350 h hG hg)
  rw [w803737] at w224517 w252960 on w990904
  have read := hG.w649889 h j.le_succ
  refine ⟨w224517, w252960, w924746.1 on, fun w053045 d' hB hd => ?_, fun a ha w437290 => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base =>
      refine (w990904 _ (w924746.2 (w703288 h hG hB))).2 ?_
      rw [w983851, w604892 h hG hB]
      exact le_add_of_nonneg_right ((w386418 h hG hB).2.2 _ ⟨_, cF⟩)
    | succ d' hd ih =>
      have w278090 : w964890 (w773382 (p ^ (j + 1)) w509575 {d'}) (G.up (j + 1) (w864189 (v663444 d'))) :=
        (read.1.eqv.v062926 (w142250 1 d')).w658189 (w896041 w509575 Finsupp.support_single_subset)
      have off : (w036615.v114596 (w490805 (p ^ (j + 1)) w509575 d)).w932892 W (G.up (j + 1) (w864189 (v663444 d'))) := by
        rw [w036615.w932892, w036615.v114596, inv_one, one_smul]
        exact w278090.v187697 (w258113 (by simpa using hd))
      rw [w394180 h hG (hB.trans (w237055 hd))]
      exact (w224517.w584887 _).2 (w903466.w478944.box w224517 ((w224517.w584887 _).1 ih)
        ((w224517.w584887 _).1 (w838467 w224517 hV ⟨w252960, on⟩ off).1))
  · refine (w990904 _ (w924746.2 ((read.1.eqv.v062926 (w501424 ha)).w658189 (w968086 w509575 w437290)))).2 ?_
    rw [w983851, w044525, w699554 h hG ha w437290, w044525, w385731, w145789 h hG le_rfl ha w437290]
    exact le_add_of_nonneg_right (w398690 read.1 read.2.1 (w501424 ha) ⟨_, cF⟩)

theorem w703576.w007774 {g : w234091 p j} (hg : w666990.w231743 g d) {i : ℕ} (hi : i < d) : ∃ c : W.M.F,
    v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 d)) c ∧
      w419586 G (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W = (w385731 G d ⊞₂ c) ⊞₂ w457746 W (w490805 (p ^ (j + 1)) w509575 d) := by
  have u := w142250 g
  have mem := Finset.mem_range.2 hi
  have fixed : ∀ i' ∈ Finset.range d, ∀ y : W.M.F, v050344 (w864189 (v099498 g i')) y → v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 d)) y :=
    fun i' hi' y hy => hy.mono (w945478 (w968086 w509575 (hg.2 i' (Finset.mem_range.1 hi'))))
  have w677027 : ∀ i', w227749 (w864189 (v099498 g i')) (w419586 G (w864189 (v099498 g i'))) (if i' = i then 0 else w686899 D η l j (w864189 (v099498 g i'))) := by
    intro i'
    split_ifs
    exacts [w977376 (w884610 h hG (u i')).w252960 (w884610 h hG (u i')).fix, w884610 h hG (u i')]
  have prod := (w343035 (Z := fun i => w864189 (v099498 g i)) (w618105 g (Finset.range d)) fun i' _ => w677027 i').2.2
  have flat := w526740 (Z := fun i => w864189 (v099498 g i)) (w618105 g (Finset.range d)) fun i' _ =>
    ⟨(w677027 i').box, (w140289 _).1.box _ (w677027 i').fix _ (w677027 i').fix'⟩
  have w433116 : v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 d)) (w381257 ((Finset.range d).erase i) fun i' => w851296 W (w864189 (v099498 g i'))) :=
    (w140289 _).1.w381257 fun i' hi' => fixed i' (Finset.mem_of_mem_erase hi') _ (w866599 (u i').1)
  refine ⟨w381257 (Finset.range d) fun i' => if i' = i then 0 else w686899 D η l j (w864189 (v099498 g i')),
    (w140289 _).1.w381257 fun i' hi' => fixed i' hi' _ (w677027 i').fix', ?_⟩
  rw [w904688 hg hi, w249741 ((fixed i mem _ (w677027 i).fix).w658189 (w866709 _))
    (w433116.w658189 (w866709 _)), w632073 h hG hg, prod, flat.erase mem, ite_eq_left rfl, w360789]
  refine congrArg (fun y => w419586 G (w864189 (v099498 g i)) ⊞₂ y ⊞₂ w457746 W (w490805 (p ^ (j + 1)) w509575 d)) (w660159 fun i' hi' => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi'), hG.w427619 h (u i')]

theorem w418739 (g : w234091 p j) (i : ℕ) :
    w560912.w880964 (w686899 D η l j (w864189 (v099498 g i))) (w419586 G (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W) ∧
    ∀ᶠ d in atTop, ∀ w053045 ≤ w691908 p d, w530770 (w332852 G w053045 d) (w686899 D η l j (w864189 (v099498 g i))) = 0 ∧
      w530770 (w332852 G w053045 d) (w419586 G (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W) = 0 := by
  have u := w142250 g i
  have w677027 := w884610 h hG u
  have is := w022300 g i
  have w224517 := (v387518 ⟨w677027.w350471, w677027.fix'.on is.ge⟩ ⟨w677027.w252960, w677027.fix.on is.ge⟩
    (by rw [w661912, hG.w427619 h u, is.top])).1
  refine ⟨w224517, ?_⟩
  filter_upwards [w666990.w902114 g, eventually_gt_atTop i] with d hg hi w053045 hB
  obtain ⟨c, hc, e⟩ := w007774 h hG hg hi
  have pos := (w386418 h hG hB).2.2
  have par := w730631 (w703288 h hG hB)
  have h₁ := pos _ (w677027.fix'.w982659 u.1)
  have h₂ := w224517.w572674 (w332852 G w053045 d)
  have h₃ := w828581 (w332852 G w053045 d) (w385731 G d) c
  have h₄ := pos c ⟨_, hc⟩
  have h₅ := w903466.w478944.w828581 (w355368 _) (w730631 ((w070183 _).1.box _ (w703288 h hG le_rfl) _
    (hc.w658189 (w866709 _)))) par
  rw [w903466.w478944, w604892 h hG hB] at par
  rw [← w385731, ← e] at h₅
  constructor <;> linarith

end w357961.w080701
