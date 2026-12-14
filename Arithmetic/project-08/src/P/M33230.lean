module

public import P.M25589
public import P.M80932

@[expose] public section

open Set
noncomputable section
namespace w357961.w889567
open w142571
set_option linter.unusedSectionVars false
variable {N : Type} [w855532 N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : w142571 N} {Y Y' : v973332 N}

def w740982 (I : Finset N) (x : w142571 N) (t : ℝ) : ℝ := w536605 I (x.v377247 I t)

theorem w638248 (x : w142571 N) (I : Finset N) : x.v538031 I = w994507 (w740982 I x) := rfl

theorem w507505 (h : x.w892331 I) : v515806 (w536605 I (w253013 I)) (w740982 I x) where
  anti _ _ st := w757052 I (w196757 h st)
  left t := (h.left t).imp fun _ w305471 => ⟨w305471.1, fun s hs => by rw [w740982, w740982, w142571.v377247, w305471.2 s hs, w142571.v377247]⟩
  low := h.low.imp fun a ha t ht => by
    rw [w740982, w142571.v377247, le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    rw [w740982, w142571.v377247, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, w844830]

theorem v221101 {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (w536605 I (w253013 I)), u r = v r) :
    ∫ r in (0 : ℝ)..w536605 I (w253013 I), u r = ∫ r in (0 : ℝ)..w536605 I (w253013 I), v r :=
  intervalIntegral.integral_congr_ae (.of_forall fun r hr => h r (by rwa [uIoc_of_le (w482438 _ _)] at hr))

section w057328
variable {r : ℝ}

theorem w261709 (x : w142571 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.v563462 ξ).v538031 I r = ξ * x.v538031 I r := by
  rw [w142571.v538031, w142571.v538031, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem w957157 (h : x.w892331 I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (w536605 I (w253013 I))) :
    (x.lift ϱ I).v538031 I r = ϱ + x.v538031 I r :=
  w078757 (e := w740982 I (x.lift ϱ I)) fun t => by
    rw [w740982, w570245, ← sub_le_iff_le_add', w638248, (w507505 h).w999018 hr, w740982]

theorem w863097 {a : ℝ} (h : ∀ t, x.v377247 I t = if t ≤ a then w253013 I else ⊤)
    (hr : r ∈ Ioc 0 (w536605 I (w253013 I))) : x.v538031 I r = a :=
  w078757 (e := w740982 I x) fun t => by
    rw [w740982, h]
    split_ifs with ht
    · exact iff_of_true hr.2 ht
    · exact iff_of_false (by rw [w844830]; exact hr.1.not_ge) ht

theorem w960763 (h : Y.w662836 I) (hr : r ∈ Ioc 0 (w536605 I (w253013 I))) :
    (F Y).v538031 I r = if r ≤ w536605 I Y then 1 else 0 :=
  w078757 (e := w740982 I (F Y)) fun t => by
    rw [w740982, w402580 h]
    split_ifs with h₀ hY h₁ hY h₁
    · exact iff_of_true hr.2 (h₀.trans zero_le_one)
    · exact iff_of_true hr.2 h₀
    · exact iff_of_true ‹_› ‹_›
    · exact iff_of_false ‹_› ‹_›
    · exact iff_of_false (by rw [w844830]; exact hr.1.not_ge) ‹_›
    · exact iff_of_false (by rw [w844830]; exact hr.1.not_ge) ‹_›

theorem w385019 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) : (x.move g).v538031 I = x.v538031 I := by
  funext r
  simp only [w142571.v538031, w651878 hg, (hg.w351074 (w245513 x I _)).2]

end w057328

theorem w836055 (x : w142571 N) : w401833 I x v665726 = 0 := by
  rw [w401833, v221101 (v := fun _ => 0) fun r hr => by rw [w863097 w168728 hr, mul_zero],
    intervalIntegral.integral_zero]

theorem w761863 (h : Y.w662836 I) (le : Y ≤ Y') : w401833 I (F Y) (F Y') = w536605 I Y' := by
  have h' : Y'.w662836 I := h.trans le
  have val : ∀ r ∈ Ioc 0 (w536605 I (w253013 I)), (F Y).v538031 I r * (F Y').v538031 I r =
      indicator {r | r ≤ w536605 I Y'} (fun _ => (1 : ℝ)) r := fun r hr => by
    rw [w960763 h hr, w960763 h' hr, indicator_apply]
    by_cases hr' : r ≤ w536605 I Y'
    · simp [hr', hr'.trans (w757052 I le)]
    · simp [hr']
  rw [w401833, v221101 val, intervalIntegral.integral_indicator ⟨w482438 _ _, w757052 I h'⟩]
  simp

theorem w309315 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') (t : ℝ) :
    w740982 (I ∪ I') (x.add x') t = w740982 I x t + w740982 I' x' t := by
  rw [w740982, w187147 h h' hd, w054016 hd (w245513 _ _ _) (w245513 _ _ _), w740982, w740982]

theorem w784743 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') :
    w401833 (I ∪ I') (x.add x') (x.add x') = w401833 I x x + w401833 I' x' x' :=
  (w507505 h).w355136 (w507505 h') (w507505 (h.add h' hd)) (w309315 h h' hd)

theorem w140099 (h : x.w892331 I) (h' : x'.w892331 I) (hd : Disjoint I D) (hc : w882850 (I ∪ D) x x')
    (hD : w536605 D (w253013 D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.v377247 I s ≤ x'.v377247 I t := by
  have comp := hc.2.2 s t
  rw [w989899 h hd, w989899 h' hd, w168728, w168728, ite_eq_left hs, ite_eq_right ht, inf_top_eq] at comp
  rcases comp with le | le
  · exact w781621 (w245513 _ _ _) (w245513 _ _ _) hd le
  · have top : ⊤ ≤ w253013 D := w781621 le_top le_rfl hd.symm
      (inf_le_right.trans ((w245513 x' I t).trans (le.trans inf_le_right)))
    exact absurd (by rw [top_le_iff.1 top, w844830]) hD

theorem w348679 (h : w882850 I x x') : w882850 I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem w437843 (h : x.w892331 I) (h' : x'.w892331 I) (hd : Disjoint I D) (hc : w882850 (I ∪ D) x x') :
    w401833 (I ∪ D) x x' = w401833 I x x' := by
  have w995746 : (v665726 : w142571 N).w892331 D := w413883
  have more : ∀ {y : w142571 N}, y.w892331 I → ∀ t, w740982 (I ∪ D) y t = w740982 I y t + w740982 D v665726 t := fun hy t => by
    rw [← w309315 hy w995746 hd, w020905]
  have drop : ∀ t, w740982 D (v665726 : w142571 N) t = if t ≤ 0 then w536605 D (w253013 D) else 0 := fun t => by
    rw [w740982, w168728, apply_ite (w536605 D), w844830]
  rw [← add_zero (w401833 I x x'), ← w836055 (I := D) v665726]
  refine (v515806.v524633 (w507505 h) (w507505 h') (w507505 w995746) (w507505 w995746) (w507505 hc.1)
    (w507505 hc.2.1) fun s t => ?_ :)
  have pos := w482438 D (w253013 D)
  rw [more h, more h', drop, drop]
  by_cases hD : w536605 D (w253013 D) = 0
  · simp [hD]
  split_ifs with hs ht ht
  · rw [min_self, min_add_add_right]
  · have le : w740982 I x' t ≤ w740982 I x s := w757052 I (w140099 h h' hd hc hD hs ht)
    rw [min_eq_right le, min_eq_right pos, min_eq_right (add_le_add le pos)]
  · have le : w740982 I x s ≤ w740982 I x' t := w757052 I (w140099 h' h hd (w348679 hc) hD ht hs)
    rw [min_eq_left le, min_eq_left pos, min_eq_left (add_le_add le pos)]
  · rw [min_self, min_add_add_right]

theorem w139030 (h : x.w892331 I) (h' : x'.w892331 I) (le : I ⊆ I') (hc : w882850 I' x x') :
    w401833 I' x x' = w401833 I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact w437843 h h' Finset.disjoint_sdiff hc

theorem w443841 (h : x.w892331 I) : w882850 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => w196757 h st) fun w684822 => w196757 h w684822⟩

theorem w866072 (h : x.w892331 I) (h₀ : w401833 I x x = 0) : x = v665726 := by
  obtain ⟨above, below⟩ := (w507505 h).w155085 h₀
  funext t
  rw [w359708.v036177]
  split_ifs with ht
  · rw [h.neg t ht, ← w201594 (Y := w253013 I) le_rfl (w245513 x I t) (below t ht).ge, w918819]
  · rw [← w845438 h (not_le.1 ht)]
    exact w201594 (w245513 x I t) le_top ((above t (not_le.1 ht)).trans (w844830 I).symm).le

end w357961.w889567
