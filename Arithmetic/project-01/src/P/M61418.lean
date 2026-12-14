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
  have e : w530770 x n + w530770 x n' = 0 := hx
  rw [w044525, w478944.w828581 (w586972 ((w661912 n' n).trans h) θ) (hu.symm.v391426 θ) (hx.symm.v391426 θ),
    w659468, w044525 u, w044525 n, eq_neg_of_add_eq_zero_right e]
  ring

theorem w556013 (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y) (hx' : w478944 m m' x)
    (hy' : w478944 m m' y) (hn : w478944 m m' n) : (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  rw [← w478944.v084743 h' (hx'.box h' hy') hn, ← w478944.v084743 h' (hx'.box h' hn) hy', w661912 x y, w478944.v084743 h hy hx,
    w661912 y]
end Cone

variable {I J : Finset v642603}

theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) := w736670.2 le_rfl
theorem w945478 (h : I ⊆ J) : w704569 (w886509 I) (w886509 J) := fun _ _ e =>
  funext fun n => congrFun e ⟨n, h n.2⟩
theorem w407658 (I J : Finset v642603) : w704569 (w886509 (I ∪ J)) (v908891 (w886509 I) (w886509 J)) := fun _ _ e =>
  (w318515 I J).ge (show (w253013 I ⊓ w253013 J) _ _ from Prod.ext_iff.1 e)
theorem w810160 (I J : Finset v642603) : w704569 (v908891 (w886509 I) (w886509 J)) (w886509 (I ∪ J)) := fun _ _ e =>
  Prod.ext (w945478 Finset.subset_union_left _ _ e) (w945478 Finset.subset_union_right _ _ e)
theorem w106474 {Γ : Type} {Z : w131897 → Γ} (h : DependsOn Z (I : Set v642603)) : w704569 Z (w886509 I) :=
  fun _ _ e => w736670.1 h e

variable {K : Type} [Field K] {W : w058570 K}

theorem w732726 (I : Finset v642603) : w964890 I (w457746 W I) := w622954 (w142571.w566887 le_top)
theorem w555029 (I : Finset v642603) : w521195 (w457746 W I) := w090610 ⟨I, w142571.w566887 le_top⟩
theorem w337849 {g : w328301} (hg : Renaming g.1 I) : g • w457746 W I = w457746 W I :=
  (w036615.w787614 (B := ⟨g, I⟩) (B' := w036615.v114596 I) hg.w901088.2).trans (one_smul _ _)

variable [W.IsDense] {u x : W.M.F}

theorem w290553 (h : w964890 I x) : w478944 (w851296 W (w886509 I)) (w457746 W I) x := (w616543 I).w083920.1 h.w990904
theorem w715750 (h : w964890 J x) (hd : Disjoint I J) : w478944 (w851296 W (w886509 I)) (w457746 W I) x :=
  (w616543 I).w083920.1 fun t => w560012 (h.v187697 hd t)

private theorem w766969 (hd : Disjoint I J) (hu : w964890 I u) (hx : v050344 (w886509 (I ∪ J)) x) (θ : ℝ≥0) :
    w530770 (u ⊞₂ θ • w457746 W (I ∪ J)) x ≤ w530770 (u ⊞₂ θ • w457746 W I) x := by
  have w322294 := w290553 (hx.w658189 (w866709 _))
  have level : w530770 x (w851296 W (w886509 (I ∪ J))) + w530770 x (w457746 W (I ∪ J)) = 0 := w322294
  have split := w828581 x (w851296 W (w886509 J)) (w457746 W (I ∪ J))
  have pos := w398690 w236607 w291415 (w824000 J) (show w406324 x from ⟨_, hx⟩)
  have low := w828581 x u (θ • w457746 W I)
  rw [← w841144 hd, w044525 x (w851296 W (w886509 J))] at split
  rw [w659468, w044525 x (_ ⊞₂ _), w044525 x u] at low
  rw [w257209 (w616543 _) (w290553 (hu.mono Finset.subset_union_left)) w322294, w044525 (w851296 W _) x]
  nlinarith [θ.coe_nonneg]

private theorem w247186 (hd : Disjoint I J) (hu : w964890 I u) (hx : w964890 I x) (θ : ℝ≥0) :
    w530770 (u ⊞₂ θ • w457746 W I) x ≤ w530770 (u ⊞₂ θ • w457746 W (I ∪ J)) x := by
  have w322294 := w290553 hx
  have level : w530770 x (w851296 W (w886509 I)) + w530770 x (w457746 W I) = 0 := w322294
  have split := w828581 x (w457746 W I) (w457746 W J)
  have low := w828581 x u (θ • w457746 W (I ∪ J))
  rw [← w839758 hd, w044525 x (w457746 W J), w450247 hd.symm (w555029 J) (w732726 J) hx] at split
  rw [w659468, w044525 x (_ ⊞₂ _), w044525 x u] at low
  rw [w257209 (w616543 _) (w290553 hu) w322294, w044525 (w851296 W _) x]
  nlinarith [θ.coe_nonneg]

theorem w735080 (hd : Disjoint I J) (hu : w964890 I u) (θ : ℝ≥0) :
    w831599 (w886509 (I ∪ J)) (u ⊞₂ θ • w457746 W (I ∪ J)) = w831599 (w886509 I) (u ⊞₂ θ • w457746 W I) := by
  obtain ⟨cone, closed⟩ := w140289 (X := W.M.F) (w886509 (I ∪ J))
  obtain ⟨w342586, w768063⟩ := w140289 (X := W.M.F) (w886509 I)
  obtain ⟨mem, sq, -, -, w305471⟩ := w304560 cone closed (u ⊞₂ θ • w457746 W (I ∪ J))
  obtain ⟨mem₁, sq₁, le₁, -⟩ := w304560 w342586 w768063 (u ⊞₂ θ • w457746 W I)
  rw [w831599, w831599]
  set p := proj {y : W.M.F | v050344 (w886509 (I ∪ J)) y} (u ⊞₂ θ • w457746 W (I ∪ J))
  set p₁ := proj {y : W.M.F | v050344 (w886509 I) y} (u ⊞₂ θ • w457746 W I)
  have w683382 : w497544 I p = w831599 (w886509 I) p :=
    w149863 hd (w866709 I) (w866709 J) (v050344.mono mem (w407658 I J))
  have avg : w530770 p (u ⊞₂ θ • w457746 W I) ≤ w530770 (w497544 I p) (u ⊞₂ θ • w457746 W I) :=
    (w304560 (w070183 I).1 (w070183 I).2 p).2.2.1 _
      ((w070183 I).1.box _ hu _ ((w070183 I).1.smul θ _ (w732726 I)))
  have down := w766969 hd hu mem θ
  have top := le₁ _ (w304560 w342586 w768063 p).1
  have cs := (le_abs_self _).trans (w248048 p₁ (w831599 (w886509 I) p))
  have short : w225675 (w831599 (w886509 I) p) ≤ w225675 p := by
    have := w894829.w172433 w342586 w768063 p
    exact le_of_sq_le_sq (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) (w603083 _)
  rw [w683382, w044525 p, w044525 (w831599 _ _)] at avg
  have norm : w225675 p ^ 2 ≤ w225675 p₁ * w225675 p :=
    sq.symm.trans_le (down.trans (avg.trans (top.trans
      (cs.trans (mul_le_mul_of_nonneg_left short (w603083 _))))))
  have up := w247186 hd hu (v050344.w658189 mem₁ (w866709 I)) θ
  have close := w305471 p₁ (v050344.mono mem₁ (w945478 Finset.subset_union_left))
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (w225675 p - w225675 p₁)]

theorem w335897 (h : I ⊆ J) (hu : w964890 I u) (θ : ℝ≥0) :
    w831599 (w886509 J) (u ⊞₂ θ • w457746 W J) = w831599 (w886509 I) (u ⊞₂ θ • w457746 W I) := by
  rw [← w735080 (J := J \ I) Finset.disjoint_sdiff hu θ, Finset.union_sdiff_of_subset h]

theorem w463410 (hI : w964890 I u) (w513829 : w964890 J u) (θ : ℝ≥0) :
    w831599 (w886509 I) (u ⊞₂ θ • w457746 W I) = w831599 (w886509 J) (u ⊞₂ θ • w457746 W J) :=
  (w335897 Finset.subset_union_left hI θ).symm.trans (w335897 Finset.subset_union_right w513829 θ)

theorem w623700 (hd : Disjoint I J) {u₁ w188269 : W.M.F} (h₁ : w964890 I u₁) (h₂ : w964890 J w188269) (θ : ℝ≥0) :
    (u₁ ⊞₂ w188269) ⊞₂ θ • w457746 W (I ∪ J) = (u₁ ⊞₂ θ • w457746 W I) ⊞₂ (w188269 ⊞₂ θ • w457746 W J) := by
  rw [w839758 hd, w658576]
  exact w556013 (w586972 (w616543 I).symm θ) (w586972 (w616543 J).symm θ)
    ((w290553 h₁).symm.v391426 θ) ((w715750 h₂ hd).symm.v391426 θ) ((w715750 h₁ hd.symm).symm.v391426 θ)
    ((w290553 h₂).symm.v391426 θ) (((w715750 (w732726 I) hd.symm).symm.smul θ).v391426 θ)

theorem w421930 (hd : Disjoint I J) {u₁ w188269 : W.M.F} (h₁ : w964890 I u₁) (h₂ : w964890 J w188269) (θ : ℝ≥0)
    (n₁ : w521195 u₁) (n₁' : w521195 (w831599 (w886509 I) (u₁ ⊞₂ θ • w457746 W I))) :
    dist (w831599 (w886509 (I ∪ J)) ((u₁ ⊞₂ w188269) ⊞₂ θ • w457746 W (I ∪ J)))
        (w831599 (w886509 I) (u₁ ⊞₂ θ • w457746 W I) ⊞₂ w831599 (w886509 J) (w188269 ⊞₂ θ • w457746 W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • w457746 W I) (w831599 (w886509 I) (u₁ ⊞₂ θ • w457746 W I)) *
        w225675 (w962033 (w831599 (w886509 J) (w188269 ⊞₂ θ • w457746 W J))) := by
  have on : ∀ {I : Finset v642603} {u : W.M.F}, w964890 I u → w964890 I (u ⊞₂ θ • w457746 W I) := fun {I _} hu =>
    (w070183 I).1.box _ hu _ ((w070183 I).1.smul θ _ (w732726 I))
  have loc := (w824000 I).1
  rw [w623700 hd h₁ h₂, w542026 (w407658 I J) (w810160 I J)]
  exact w718129 hd (w866709 I) (w866709 J) (on h₁) (on h₂)
    (w524001 (w616543 I) ⟨w386961 loc, (w866599 loc).w590214 loc⟩ ⟨w555029 I, I, w732726 I⟩ n₁ h₁.w990904 θ).2 n₁'

end w357961.w080701.w114564
