module

public import P.M03764

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (w932892)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w316895)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.v050344
export _root_.w357961.w080701.v050344 (v187697)
end w357961.w534253.w357961.w080701.v050344
namespace w357961.w534253.w357961.w080701.w848504
export _root_.w357961.w080701.w848504 (w381257)
end w357961.w534253.w357961.w080701.w848504
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w525773 w665105)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w703576.w227749
export _root_.w357961.w080701.w703576.w227749 (symm)
end w357961.w534253.w357961.w080701.w703576.w227749
namespace w357961.w534253.w357961.w080701.w703576
export _root_.w357961.w080701.w703576 (w977376)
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

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j d : ℕ}

namespace w703576
open _root_.w357961.w080701.w703576

theorem w730631 [W.IsDense] {I : Finset v642603} {y : W.M.F} (hy : w964890 I y) :
    w903466.w478944 (w457746 W I) (w851296 W (w886509 I)) y := by
  have hk := w036615.w626181 (W := W) (w924746.2 hy)
  rw [w983851, w803737] at hk
  exact ((w616543 I).w083920.1 hk).symm

theorem w355368 (I : Finset v642603) : w457746 W I ⊞₂ w851296 W (w886509 I) = 0 :=
  (w616543 I).symm

theorem w249741 [W.IsDense] {I : Finset v642603} {x y : W.M.F} (hx : w964890 I x)
    (hy : w964890 I y) : x ⊞₂ (y ⊞₂ w457746 W I) = x ⊞₂ y ⊞₂ w457746 W I :=
  (w903466.w478944.v084743 (w355368 I) (w730631 hx) (w730631 hy)).symm

theorem w904688 {g : w234091 p j} (hg : w666990.w231743 g d) {i : ℕ} (hi : i < d) : (w636091 w509575 g i).v480196 W =
    w381257 ((Finset.range d).erase i) (fun i' => w851296 W (w864189 (v099498 g i'))) ⊞₂
      w457746 W (w490805 (p ^ (j + 1)) w509575 d) := by
  have hq := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
  have hdis : Disjoint ({v558972 (p ^ (j + 1)) (w509575 i)} : Finset v642603)
      (w773382 (p ^ (j + 1)) w509575 ((Finset.range d).erase i)) := by
    rw [Finset.disjoint_singleton_left, w773382, Finset.mem_image]
    rintro ⟨a, ha, e⟩
    exact (Finset.mem_erase.1 ha).1 (w509575.injective (by simpa [v558972] using congrArg Prod.snd e))
  have w916552 : ({v558972 (p ^ (j + 1)) (w509575 i)} : Finset v642603) ∪
      w773382 (p ^ (j + 1)) w509575 ((Finset.range d).erase i) = w490805 (p ^ (j + 1)) w509575 d := by
    rw [← Finset.insert_eq, w490805]
    conv_rhs => rw [← Finset.insert_erase (Finset.mem_range.2 hi)]
    rw [Finset.image_insert]
  show (w687699 _ w509575 g) • w457746 W {v558972 (p ^ (j + 1)) (w509575 i)} = _
  rw [w841144 hdis, w916552, w497732, w223557]
  exact congrArg _ (w191077.w280359 (w480470 w509575 hq hg))

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j}
  (hG : w767388 D η l j G) {g : w234091 p j}

include h hG

theorem w789232 {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w521195 (w686899 D η l j L) ∧ v050344 L (w686899 D η l j L) :=
  ⟨(w767388.w955512 h hG).w252960 L hL, Eqv.v062926 (w767388.w955512 h hG).eqv hL⟩

theorem w884610 {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) : w227749 L (w419586 G L) (w686899 D η l j L) :=
  ⟨(w767388.w628497 h hG).w252960 L hL, (w789232 h hG hL).1,
    by rw [w767388.w427619 h hG hL]; exact w236607.w252960 L hL, Eqv.v062926 (w767388.w628497 h hG).eqv hL,
    (w789232 h hG hL).2⟩

theorem w363585 (g : w234091 p j) (s : Finset ℕ) {t : Finset ℕ}
    (ht : ∀ i ∈ s, (v099498 g i).support ⊆ t) :
    w521195 (w381257 s fun i => w686899 D η l j (w864189 (v099498 g i))) ∧
      v050344 (w886509 (w773382 (p ^ (j + 1)) w509575 t)) (w381257 s fun i => w686899 D η l j (w864189 (v099498 g i))) :=
  ⟨(w343035 (w618105 g s) fun i _ => w227749.symm (w884610 h hG (w142250 g i))).1,
    w848504.w381257 (w140289 _).1 fun i hi =>
      v050344.mono (w789232 h hG (w142250 g i)).2 (w945478 (w896041 w509575 (ht i hi)))⟩

theorem w632073 (hg : w666990.w231743 g d) :
    w385731 G d = w381257 (Finset.range d) fun i => w419586 G (w864189 (v099498 g i)) := by
  show w332852 G (w691908 p d) d = _
  rw [w573309 h hG (w790139 hg), w090382]
  exact w660159 fun i hi => congrFun (w795465 G hi) _

theorem w829350 (hg : w666990.w231743 g d) :
    w385731 G d ⊞₂ w381257 (Finset.range d) (fun i => w686899 D η l j (w864189 (v099498 g i))) =
      w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d)) := by
  rw [w632073 h hG hg, w581549 w509575 hg,
    (w343035 (w618105 g _) fun i _ => w884610 h hG (w142250 g i)).2.2]
  exact w660159 fun i _ => w767388.w427619 h hG (w142250 g i)

theorem w703288 {w053045 : Submodule (ZMod p) (v954643 p)} (hB : w053045 ≤ w691908 p d) :
    w964890 (w490805 (p ^ (j + 1)) w509575 d) (w332852 G w053045 d) :=
  v050344.w658189 (w386418 h hG hB).2.1 (w866709 _)

end w703576

open w703576

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j}
  (hG : w767388 D η l j G)

include h hG

private theorem w607147 {n : ℕ} (hn : d ≤ n) :
    w036615.w932892 W (w036615.v114596 (w490805 (p ^ (j + 1)) w509575 d)) (G.up (j + 1) (w864189 (v663444 n))) := by
  have hU : w369767 (w864189 (v663444 (p := p) (j := j) n)) :=
    w501424 (by rw [w688438]; exact Finsupp.single_ne_zero.2 one_ne_zero)
  refine v050344.v187697 (Eqv.v062926 (w767388.w649889 h hG j.le_succ).1.eqv hU)
    (w063112.w316895 ?_ (w896041 w509575 (s := {n}) ?_))
  · simp only [w490805, w773382, Finset.disjoint_left, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, rfl, e⟩
    have := w509575.injective (by simpa [v558972] using congrArg Prod.snd e)
    omega
  · rw [v663444]; exact Finsupp.support_single_subset

theorem w521168 {g : w234091 p j} (hg : w666990.w231743 g d) :
    w560912.w880964 (w385731 G d) (w100423 D η l g d) ∧ w521195 (w100423 D η l g d) ∧
    w964890 (w490805 (p ^ (j + 1)) w509575 d) (w100423 D η l g d) ∧
    (∀ w053045 d', w053045 ≤ w691908 p d → d ≤ d' → w560912.w746031 (w385731 G d) (w100423 D η l g d) (w332852 G w053045 d')) ∧
    ∀ a : w617383 p j, w135277 a ≠ 0 → a.support ⊆ Finset.range d →
      w560912.w746031 (w385731 G d) (w100423 D η l g d) (G.up (j + 1) (w864189 a)) := by
  obtain ⟨w226095, w205870⟩ :=
    w363585 h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have w072954 : w521195 (w385731 G d) ∧ (w036615.v114596 (w490805 (p ^ (j + 1)) w509575 d)).w662836 (w385731 G d) :=
    ⟨(w386418 h hG le_rfl).1, w924746.2 (w703288 h hG le_rfl)⟩
  have hc := v387518 w072954 ⟨w226095, w924746.2 (v050344.w658189 w205870 (w866709 _))⟩
    (by rw [w983851]; exact w829350 h hG hg)
  rw [w803737, w983851] at hc; obtain ⟨w339905, hN, hon, w028350⟩ := hc
  refine ⟨w339905, hN, w924746.1 hon, fun w053045 d' hB hd => ?_, fun a ha hs => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base => exact (w028350 _ (w924746.2 (w703288 h hG hB))).2 (by
        rw [w604892 h hG hB]; linarith [(w386418 h hG hB).2.2 _ ⟨_, w205870⟩])
    | succ n hn ih =>
      rw [w394180 h hG (hB.trans (w237055 hn))]
      exact w339905.w867545 ih (w838467 w339905 w072954 ⟨hN, hon⟩ (w607147 h hG hn)).1
  obtain ⟨g', s', i, w437290, hi, rfl⟩ :=
    w954484 (bot_le : (⊥ : Submodule (ZMod p) (v954643 p)) ≤ w691908 p d) ha hs
  have w974735 := w767388.w649889 h hG j.le_succ
  have w639430 := w142250 g' i
  have hfix : v050344 (w864189 (v099498 g' i)) (w583508.up (j + 1) G (w864189 (v099498 g' i))) := Eqv.v062926 w974735.1.eqv w639430
  refine (w028350 _ (w924746.2 (v050344.w658189 hfix (w896041 w509575 hs)))).2 ?_
  have htop : w903466.w530770 (w583508.up (j + 1) G (w864189 (v099498 g' i))) (w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d))) =
      j * v489123 η := by
    rw [w581549 w509575 w437290.1, w044525,
      (w782485 (w618105 g' (Finset.range d))
        (fun i' _ => ⟨w236607.w252960 _ (w142250 g' i'), Eqv.v062926 w236607.eqv (w142250 g' i')⟩)
        (Finset.mem_range.2 hi) (w227749.symm (w335514 w639430 ⟨w974735.1.w252960 _ w639430, hfix⟩))).1]
    exact w974735.2.2.2.2.1 _ w639430
  have w573381 : w903466.w530770 (w385731 G d) (w583508.up (j + 1) G (w864189 (v099498 g' i))) = j * v489123 η :=
    w145789 h hG le_rfl ha hs
  rw [htop, w044525 _ (w385731 G d), w573381]
  linarith [w398690 w974735.1 w974735.2.1 w639430 (⟨_, w205870⟩ : w406324 _)]

theorem w703576.w007774 {g : w234091 p j} (hg : w666990.w231743 g d) {i : ℕ} (hi : i < d) :
    ∃ c : W.M.F, v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 d)) c ∧
      w419586 G (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W =
        (w385731 G d ⊞₂ c) ⊞₂ w457746 W (w490805 (p ^ (j + 1)) w509575 d) := by
  have hfi := fun i' => w884610 h hG (w142250 g i')
  have w806241 : ∀ i' ∈ Finset.range d, ∀ x : W.M.F, v050344 (w864189 (v099498 g i')) x →
      v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 d)) x := fun i' hi' x hx =>
    v050344.mono hx (w945478 (w896041 w509575 (hg.2 i' (Finset.mem_range.1 hi'))))
  let u := fun i' => if i' = i then w419586 G (w864189 (v099498 g i')) else w851296 W (w864189 (v099498 g i'))
  let c' := fun i' => if i' = i then 0 else w686899 D η l j (w864189 (v099498 g i'))
  refine ⟨w381257 (Finset.range d) c', w848504.w381257 (w140289 _).1 fun i' hi' => ?_, ?_⟩
  · dsimp only [c']; split_ifs
    exacts [(w140289 _).1.zero, w806241 i' hi' _ (w789232 h hG (w142250 g i')).2]
  obtain ⟨K, hK, w691230, -⟩ := w525773 (w618105 g (Finset.range d)) (x := fun a => u a) fun a => by
    dsimp only [u]; split_ifs
    exacts [⟨(hfi a).w252960, (hfi a).fix⟩,
      ⟨w236607.w252960 _ (w142250 g a), Eqv.v062926 w236607.eqv (w142250 g a)⟩]
  have w627888 := w665105 hK (Finset.notMem_erase i (Finset.range d)) (u := u) fun i' hi' =>
    w691230 ⟨i', Finset.insert_erase (Finset.mem_range.2 hi) ▸ hi'⟩
  rw [Finset.insert_erase (Finset.mem_range.2 hi)] at w627888
  have hL : w964890 (w490805 (p ^ (j + 1)) w509575 d)
      (w381257 ((Finset.range d).erase i) fun i' => w851296 W (w864189 (v099498 g i'))) :=
    v050344.w658189 (w848504.w381257 (w140289 _).1 fun i' hi' => w806241 i' (Finset.mem_of_mem_erase hi') _
      (Eqv.v062926 w236607.eqv (w142250 g i'))) (w866709 _)
  rw [w904688 hg hi,
    w249741 (v050344.w658189 (w806241 i (Finset.mem_range.2 hi) _ (hfi i).fix) (w866709 _)) hL,
    w632073 h hG hg,
    (w343035 (Z := fun i' => w864189 (v099498 g i')) (w618105 g (Finset.range d)) fun i' _ => ?_).2.2]
  · congr 1
    rw [show (w381257 ((Finset.range d).erase i) fun i' => w851296 W (w864189 (v099498 g i'))) =
        w381257 ((Finset.range d).erase i) u from
      w660159 fun i' hi' => by simp [u, Finset.ne_of_mem_erase hi'],
      ← show u i = w419586 G (w864189 (v099498 g i)) by simp [u], ← w627888]
    exact w660159 fun i' _ => by by_cases e : i' = i <;>
      simp [u, c', e, w903466.w661912 _ (0 : W.M.F), w903466.w305512,
        w767388.w427619 h hG (w142250 g i')]
  · dsimp only [c']; split_ifs
    exacts [w977376 (hfi i').w252960 (hfi i').fix, w884610 h hG (w142250 g i')]

theorem w418739 (g : w234091 p j) (i : ℕ) :
    w560912.w880964 (w686899 D η l j (w864189 (v099498 g i))) (w419586 G (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W) ∧
    ∀ᶠ d in atTop, ∀ w053045 ≤ w691908 p d, w530770 (w332852 G w053045 d) (w686899 D η l j (w864189 (v099498 g i))) = 0 ∧
      w530770 (w332852 G w053045 d) (w419586 G (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W) = 0 := by
  have w044520 := w884610 h hG (w142250 g i)
  have w825371 := (v387518 ⟨w044520.w350471, w044520.fix'.on (w022300 g i).ge⟩ ⟨w044520.w252960, w044520.fix.on (w022300 g i).ge⟩
      (by rw [w903466.w661912, w767388.w427619 h hG (w142250 g i), (w022300 g i).top])).1
  refine ⟨w825371, ?_⟩
  filter_upwards [w666990.w902114 g, eventually_gt_atTop i] with d hg hi w053045 hB
  have hz := w386418 h hG hB
  have hnn : ∀ i' ∈ Finset.range d, 0 ≤ w530770 (w332852 G w053045 d) (w686899 D η l j (w864189 (v099498 g i'))) :=
    fun i' _ => hz.2.2 _ ((w789232 h hG (w142250 g i')).2.w982659 (w022300 g i').v807956)
  have hsum := w667358 (w332852 G w053045 d) (Finset.range d) fun i' => w686899 D η l j (w864189 (v099498 g i'))
  have h2 := w903466.w828581 (w332852 G w053045 d) (w385731 G d)
    (w381257 (Finset.range d) fun i' => w686899 D η l j (w864189 (v099498 g i')))
  rw [w829350 h hG hg, w604892 h hG hB] at h2
  have ha := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith [Finset.sum_nonneg hnn]) i
    (Finset.mem_range.2 hi)
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · have h3 := w903466.w828581 (w332852 G w053045 d) (w686899 D η l j (w864189 (v099498 g i)))
      (w419586 G (w864189 (v099498 g i)) ⊞₂ (w636091 w509575 g i).v480196 W)
    rw [show _ ⊞₂ _ = (0 : W.M.F) from w825371, w903466.w087532] at h3; linarith
  · obtain ⟨c, hc, e⟩ := w007774 h hG hg hi
    have hVc : v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 d)) (w385731 G d ⊞₂ c) :=
      (w140289 _).1.box _ (w386418 h hG le_rfl).2.1 _ hc
    have hp := w730631 (W := W) (w703288 h hG hB); unfold w903466.w478944 at hp
    rw [e, w903466.w478944.w828581 (w355368 _) (w730631 (v050344.w658189 hVc (w866709 _)))
      (w730631 (w703288 h hG hB))]
    linarith [w903466.w828581 (w332852 G w053045 d) (w385731 G d) c, hz.2.2 c ⟨_, hc⟩, w604892 h hG hB]

end w357961.w534253.w357961.w080701
