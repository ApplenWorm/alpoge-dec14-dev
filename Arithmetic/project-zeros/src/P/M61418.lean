module

public import P.M80661

import P.M94947

@[expose] public section

open scoped NNReal

noncomputable section

namespace w357961.w080701.w114564

open w903466 v767560

section Cone

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {n n' m m' u x y : X}

theorem w257209 (h : n ⊞₂ n' = 0) (hu : w478944 n n' u) (hx : w478944 n n' x) (θ : ℝ≥0) :
    w530770 (u ⊞₂ θ • n') x = w530770 u x - θ * w530770 n x := by
  have hx' : w530770 x n + w530770 x n' = 0 := hx
  have h2 : box (θ • n') (θ • n) = 0 := by rw [w661912]; exact w586972 h θ
  rw [w044525, w478944.w828581 h2 (hu.symm.v391426 θ) (hx.symm.v391426 θ), w659468,
    w044525 x u, w044525 n x]
  linear_combination (θ : ℝ) * hx'

theorem w556013 (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y)
    (hx' : w478944 m m' x) (hy' : w478944 m m' y) (hn : w478944 m m' n) :
    (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  have e : box (box x y) n = box (box x n) y := by rw [w661912 x y, w478944.v084743 h hy hx, w661912]
  rw [← w478944.v084743 h' (w478944.box h' hx' hy') hn, e, w478944.v084743 h' (w478944.box h' hx' hn) hy']

end Cone

variable {I J : Finset v642603}

theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) :=
  w063112.w866709 I

theorem w945478 (h : I ⊆ J) : w704569 (w886509 I) (w886509 J) :=
  fun _ _ e => funext fun n => congrFun e ⟨n.1, h n.2⟩

theorem w407658 (I J : Finset v642603) : w704569 (w886509 (I ∪ J)) (v908891 (w886509 I) (w886509 J)) :=
  fun _ _ h => funext fun n => (Finset.mem_union.mp n.2).elim
    (fun hn => congrFun (congrArg Prod.fst h) ⟨n, hn⟩)
    fun hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩

theorem w810160 (I J : Finset v642603) : w704569 (v908891 (w886509 I) (w886509 J)) (w886509 (I ∪ J)) :=
  fun _ _ h => Prod.ext (funext fun n => congrFun h ⟨n, Finset.mem_union_left J n.2⟩)
    (funext fun n => congrFun h ⟨n, Finset.mem_union_right I n.2⟩)

theorem w106474 {Γ : Type} {Z : w131897 → Γ} (h : DependsOn Z (I : Set v642603)) :
    w704569 Z (w886509 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

variable {K : Type} [Field K] {W : w058570 K}

private theorem w777337 (I : Finset v642603) : (w142571.w747705 (⊤ : v973332 v642603) I).w892331 I := by
  classical exact w142571.w566887 le_top

theorem w732726 (I : Finset v642603) : w964890 I (w457746 W I) := w622954 (w777337 I)

theorem w555029 (I : Finset v642603) : w521195 (w457746 W I) := w090610 ⟨I, w777337 I⟩

theorem w337849 {g : w328301} (hg : Renaming g.1 I) : g • w457746 W I = w457746 W I := by
  classical
  rw [w457746, w515599 g ⟨I, w777337 I⟩]
  congr 1; funext t; simp only [w142571.move, w142571.w747705]; split_ifs
  exacts [by ext a b; unfold v973332.move; simp, by rw [top_inf_eq]; exact hg.w901088.2,
    by ext; simp only [Setoid.top_def]; trivial]

variable [W.IsDense] {u x : W.M.F}

theorem w290553 (h : w964890 I x) : w478944 (w851296 W (w886509 I)) (w457746 W I) x :=
  (w560912.w880964.w083920 (w616543 I)).mp (w964890.w990904 h)

theorem w715750 (h : w964890 J x) (hd : Disjoint I J) : w478944 (w851296 W (w886509 I)) (w457746 W I) x :=
  (w560912.w880964.w083920 (w616543 I)).mp fun a => w560012 (w964890.v187697 h hd a)

omit [W.IsDense] in
private theorem w167523 {x : W.M.F} (hx : v050344 (w886509 I) x) : w964890 I x :=
  fun g _ hg hd' => hx g (Renaming.w238273 hg hd'.symm (w866709 _))

private theorem w836110 (hd : Disjoint I J) {u x : W.M.F} (hu : w964890 I u)
    (hx : w964890 I x) (θ : ℝ≥0) :
    w530770 (box u (θ • w457746 W I)) x ≤ w530770 (box u (θ • w457746 W (I ∪ J))) x := by
  have e := w257209 (w616543 I) (w290553 hu) (w290553 hx) θ
  have w513829 : w530770 x (w457746 W J) = 0 := by
    rw [w044525]; exact w450247 hd.symm (w555029 J) (w732726 J) hx
  have w484628 : w530770 x (w851296 W (w886509 I)) + w530770 x (w457746 W I) = 0 := w290553 hx
  have w747348 := w828581 x u (θ • w457746 W (I ∪ J))
  have w583709 := mul_le_mul_of_nonneg_left (w828581 x (w457746 W I) (w457746 W J)) θ.coe_nonneg
  rw [w839758 hd, w659468] at w747348
  rw [w839758 hd, e, w044525 (box _ _), w044525 u, w044525 (w851296 W (w886509 I))]
  nlinarith

private theorem w666192 (hd : Disjoint I J) {u x : W.M.F} (hu : w964890 I u)
    (hx : v050344 (w886509 (I ∪ J)) x) (θ : ℝ≥0) :
    w530770 (box u (θ • w457746 W (I ∪ J))) x ≤ w530770 (box u (θ • w457746 W I)) x := by
  have hxo : w964890 (I ∪ J) x := w167523 hx
  have e := w257209 (w616543 (I ∪ J))
    (w290553 fun g I' hg hd' => hu g I' hg (hd'.mono_left Finset.subset_union_left)) (w290553 hxo) θ
  have w484628 : w530770 x (w851296 W (w886509 (I ∪ J))) + w530770 x (w457746 W (I ∪ J)) = 0 := w290553 hxo
  have hpos : 0 ≤ w530770 (w851296 W (w886509 J)) x :=
    w398690 w236607 w291415 (w824000 J) (v050344.w982659 hx (w063112.w977788 _))
  have w747348 := w828581 x u (θ • w457746 W I)
  have w583709 := w828581 x (w851296 W (w886509 J)) (w457746 W (I ∪ J))
  rw [← w841144 hd] at w583709
  rw [w659468] at w747348
  have w462446 := mul_le_mul_of_nonneg_left w583709 θ.coe_nonneg
  have w810668 : 0 ≤ (θ : ℝ) * w530770 x (w851296 W (w886509 J)) := mul_nonneg θ.coe_nonneg (by rwa [w044525])
  rw [e, w044525 (box _ _), w044525 u, w044525 (w851296 W (w886509 (I ∪ J)))]
  nlinarith

theorem w735080 (hd : Disjoint I J) (hu : w964890 I u) (θ : ℝ≥0) :
    w831599 (w886509 (I ∪ J)) (u ⊞₂ θ • w457746 W (I ∪ J)) = w831599 (w886509 I) (u ⊞₂ θ • w457746 W I) := by
  obtain ⟨c₁, k₁⟩ : w848504 {y : W.M.F | v050344 (w886509 I) y} ∧ IsClosed _ := w822078 _
  obtain ⟨c₂, k₂⟩ : w848504 {y : W.M.F | v050344 (w886509 (I ∪ J)) y} ∧ IsClosed _ := w822078 _
  obtain ⟨w809109, w429742⟩ := w070183 (X := W.M.F) I
  set w730209 := box u (θ • w457746 W I)
  have pc := w304560 c₂ k₂ (box u (θ • w457746 W (I ∪ J)))
  have pc₁ := w304560 c₁ k₁ w730209
  change proj {y : W.M.F | v050344 (w886509 (I ∪ J)) y} _ = proj {y | v050344 (w886509 I) y} w730209
  set p := proj {y : W.M.F | v050344 (w886509 (I ∪ J)) y} _
  set p₁ := proj {y | v050344 (w886509 I) y} w730209
  have hp₁ : v050344 (w886509 (I ∪ J)) p₁ := v050344.mono pc₁.1 (w945478 Finset.subset_union_left)
  have hq : proj {y | w964890 I y} p = proj {y | v050344 (w886509 I) y} p :=
    w149863 hd (w866709 I) (w866709 J) (v050344.mono pc.1 (w407658 I J))
  have w066048 := w304560 w809109 w429742 p
  have hsq := w894829.w172433 w809109 w429742 p
  rw [hq] at w066048 hsq
  set q := proj {y | v050344 (w886509 I) y} p
  have s1 := w666192 hd hu pc.1 θ
  rw [pc.2.1] at s1
  have s2 := w066048.2.2.1 w730209 (w809109.box _ hu _ (w809109.smul θ _ (w732726 I)))
  have w624511 := pc₁.2.2.1 q (w304560 c₁ k₁ p).1
  have w886459 := w097848 p₁ 0 q 0
  simp only [w468558, w087532, sub_zero, add_zero] at w886459
  change w530770 p₁ q ≤ w225675 p₁ * w225675 q at w886459
  have w104691 : w964890 I p₁ := w390182 (w866709 I) w730209
  have t1 := w836110 hd hu w104691 θ
  rw [pc₁.2.1] at t1
  have t2 := pc.2.2.1 p₁ hp₁
  rw [w044525 p w730209, w044525 q w730209] at s2
  have hqp : w225675 q ≤ w225675 p := by nlinarith [sq_nonneg (dist p q), w603083 q, w603083 p]
  have hpp : w225675 p ≤ w225675 p₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hqp (w603083 p₁), w603083 p, w603083 p₁]
  have w469865 : dist p p₁ ^ 2 ≤ 0 := by
    nlinarith [v758105 p p₁, mul_le_mul hpp hpp (w603083 p) (w603083 p₁)]
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm w469865 (sq_nonneg _)))

theorem w335897 (h : I ⊆ J) (hu : w964890 I u) (θ : ℝ≥0) :
    w831599 (w886509 J) (u ⊞₂ θ • w457746 W J) = w831599 (w886509 I) (u ⊞₂ θ • w457746 W I) := by
  have e := w735080 (W := W) (J := J \ I) Finset.disjoint_sdiff hu θ
  rwa [Finset.union_sdiff_of_subset h] at e

theorem w463410 (hI : w964890 I u) (w513829 : w964890 J u) (θ : ℝ≥0) :
    w831599 (w886509 I) (u ⊞₂ θ • w457746 W I) = w831599 (w886509 J) (u ⊞₂ θ • w457746 W J) :=
  (w335897 Finset.subset_union_left hI θ).symm.trans (w335897 Finset.subset_union_right w513829 θ)

theorem w623700 (hd : Disjoint I J) {u₁ w188269 : W.M.F} (h₁ : w964890 I u₁) (h₂ : w964890 J w188269)
    (θ : ℝ≥0) :
    (u₁ ⊞₂ w188269) ⊞₂ θ • w457746 W (I ∪ J) = (u₁ ⊞₂ θ • w457746 W I) ⊞₂ (w188269 ⊞₂ θ • w457746 W J) := by
  have o (I : Finset v642603) : box (θ • w457746 W I) (θ • w851296 W (w886509 I)) = 0 := by
    rw [w661912]; exact w586972 (w616543 I) θ
  have hn := (w715750 (w732726 (W := W) I) hd.symm).smul θ
  rw [w839758 hd, w658576]
  exact w556013 (o I) (o J) ((w290553 h₁).symm.v391426 θ) ((w715750 h₂ hd).symm.v391426 θ)
    ((w715750 h₁ hd.symm).symm.v391426 θ) ((w290553 h₂).symm.v391426 θ) (hn.symm.v391426 θ)

theorem w421930 (hd : Disjoint I J) {u₁ w188269 : W.M.F} (h₁ : w964890 I u₁) (h₂ : w964890 J w188269)
    (θ : ℝ≥0) (n₁ : w521195 u₁) (n₁' : w521195 (w831599 (w886509 I) (u₁ ⊞₂ θ • w457746 W I))) :
    dist (w831599 (w886509 (I ∪ J)) ((u₁ ⊞₂ w188269) ⊞₂ θ • w457746 W (I ∪ J)))
        (w831599 (w886509 I) (u₁ ⊞₂ θ • w457746 W I) ⊞₂ w831599 (w886509 J) (w188269 ⊞₂ θ • w457746 W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • w457746 W I) (w831599 (w886509 I) (u₁ ⊞₂ θ • w457746 W I)) *
        w225675 (w962033 (w831599 (w886509 J) (w188269 ⊞₂ θ • w457746 W J))) := by
  have hloc := w063112.w977788 I
  rw [w623700 hd h₁ h₂ θ, w542026 (w407658 I J) (w810160 I J)]
  exact w718129 hd (w866709 I) (w866709 J)
    ((w070183 I).1.box _ h₁ _ ((w070183 I).1.smul θ _ (w732726 I)))
    ((w070183 J).1.box _ h₂ _ ((w070183 J).1.smul θ _ (w732726 J)))
    (w524001 (w616543 I) ⟨w386961 hloc, I, w167523 (w866599 hloc)⟩
      ⟨w555029 I, I, w732726 I⟩ n₁ (w964890.w990904 h₁) θ).2 n₁'

end w357961.w080701.w114564
