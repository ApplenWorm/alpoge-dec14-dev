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
  anti _ _ hst := w757052 I (w196757 h hst)
  left t := by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact ⟨ε, hε, fun s hs' => by simp only [w740982, w142571.v377247, hs s hs']⟩
  low :=
    let ⟨a, ha⟩ := h.low
    ⟨a, fun t ht => by simp [w740982, w142571.v377247, le_bot_iff.1 ((h.mono ht).trans ha.le)]⟩
  high :=
    let ⟨b, hb⟩ := h.high
    ⟨b, fun t ht => by simp [w740982, w142571.v377247, top_le_iff.1 (hb.ge.trans (h.mono ht)), w844830]⟩

theorem v221101 {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (w536605 I (w253013 I)), u r = v r) :
    ∫ r in (0 : ℝ)..w536605 I (w253013 I), u r = ∫ r in (0 : ℝ)..w536605 I (w253013 I), v r := by
  simp only [intervalIntegral.integral_of_le (w482438 I (w253013 I))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => h r hr

section w057328
variable {r : ℝ}

theorem w261709 (x : w142571 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.v563462 ξ).v538031 I r = ξ * x.v538031 I r :=
  by
  open Pointwise in
  have e : {t | r ≤ w536605 I ((x.v563462 ξ).v377247 I t)} = ξ • {t | r ≤ w536605 I (x.v377247 I t)} := by
    ext t
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', w142571.v377247, w142571.v563462, div_eq_inv_mul]
  show sSup {t | r ≤ w536605 I ((x.v563462 ξ).v377247 I t)} = ξ * sSup {t | r ≤ w536605 I (x.v377247 I t)}
  open Pointwise in rw [e, Real.sSup_smul_of_nonneg hξ.le, smul_eq_mul]

theorem w957157 (h : x.w892331 I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (w536605 I (w253013 I))) :
    (x.lift ϱ I).v538031 I r = ϱ + x.v538031 I r := by
  rw [w638248, w638248]
  refine w078757 fun t => ?_
  show r ≤ w536605 I ((x.lift ϱ I).v377247 I t) ↔ _
  rw [w570245]
  exact ((w507505 h).w999018 hr (t - ϱ)).symm.trans sub_le_iff_le_add'

theorem w863097 {a : ℝ} (h : ∀ t, x.v377247 I t = if t ≤ a then w253013 I else ⊤)
    (hr : r ∈ Ioc 0 (w536605 I (w253013 I))) : x.v538031 I r = a := by
  rw [w638248]
  refine w078757 fun t => ?_
  simp only [w740982, h]
  split_ifs with ht <;> simp [ht, w844830, hr.1, hr.2]

theorem w960763 (h : Y.w662836 I) (hr : r ∈ Ioc 0 (w536605 I (w253013 I))) :
    (F Y).v538031 I r = if r ≤ w536605 I Y then 1 else 0 := by
  rw [w638248]
  refine w078757 fun t => ?_
  simp only [w740982, w402580 h]
  split_ifs <;> (try rw [w844830]) <;> constructor <;> intro <;> linarith [hr.1, hr.2]

theorem w385019 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) : (x.move g).v538031 I = x.v538031 I := by
  funext r
  simp only [w142571.v538031, w651878 hg, (hg.w351074 (w245513 x I _)).2]

end w057328

theorem w836055 (x : w142571 N) : w401833 I x v665726 = 0 := by
  have hz : ∀ r ∈ Ioc 0 (w536605 I (w253013 I)), x.v538031 I r * (v665726 : w142571 N).v538031 I r = 0 :=
    fun r hr => by rw [w863097 (a := 0) w168728 hr, mul_zero]
  show ∫ r in (0 : ℝ)..w536605 I (w253013 I), x.v538031 I r * (v665726 : w142571 N).v538031 I r = 0
  rw [v221101 hz]
  simp

theorem w761863 (h : Y.w662836 I) (le : Y ≤ Y') : w401833 I (F Y) (F Y') = w536605 I Y' := by
  have h' : Y'.w662836 I := le_trans h le
  have hc : w536605 I Y' ≤ w536605 I Y := w757052 I le
  have key : ∀ r ∈ Ioc 0 (w536605 I (w253013 I)),
      (F Y).v538031 I r * (F Y').v538031 I r = (Iic (w536605 I Y')).indicator 1 r := fun r hr => by
    rw [w960763 h hr, w960763 h' hr, indicator_apply]
    split_ifs <;> simp_all <;> linarith
  show ∫ r in (0 : ℝ)..w536605 I (w253013 I), (F Y).v538031 I r * (F Y').v538031 I r = _
  rw [v221101 key, intervalIntegral.integral_of_le (w482438 _ _),
    MeasureTheory.integral_indicator_one measurableSet_Iic,
    MeasureTheory.measureReal_restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (hc.trans (w757052 I h)),
    Real.volume_real_Ioc_of_le (w482438 _ _), sub_zero]

theorem w309315 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') (t : ℝ) :
    w740982 (I ∪ I') (x.add x') t = w740982 I x t + w740982 I' x' t := by
  simp only [w740982, w187147 h h' hd, w054016 hd (w245513 _ _ _) (w245513 _ _ _)]

theorem w784743 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') :
    w401833 (I ∪ I') (x.add x') (x.add x') = w401833 I x x + w401833 I' x' x' :=
  (w507505 h).w355136 (w507505 h') (w507505 (h.add h' hd)) (w309315 h h' hd)

theorem w140099 (h : x.w892331 I) (h' : x'.w892331 I) (hd : Disjoint I D) (hc : w882850 (I ∪ D) x x')
    (hD : w536605 D (w253013 D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.v377247 I s ≤ x'.v377247 I t := by
  have hxs : x.v377247 (I ∪ D) s = x.v377247 I s ⊓ w253013 D := by simp [w989899 h hd, w168728, hs]
  have hxt : x'.v377247 (I ∪ D) t = x'.v377247 I t := by simp [w989899 h' hd, w168728, ht]
  rcases hc.2.2 s t with hle | hle <;> rw [hxs, hxt] at hle
  · exact w781621 (w245513 _ _ _) (w245513 _ _ _) hd hle
  ·
    have hIE : w253013 I ≤ w253013 D := le_trans (le_trans (w245513 x' I t) hle) inf_le_right
    have e := w054016 hd (Y := w253013 I) (Y' := w253013 D) le_rfl le_rfl
    rw [inf_eq_left.2 hIE, w777642 Finset.subset_union_left (Y := w253013 I) le_rfl] at e
    exact absurd (by linarith) hD

theorem w348679 (h : w882850 I x x') : w882850 I x' x := by
  exact ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem w437843 (h : x.w892331 I) (h' : x'.w892331 I) (hd : Disjoint I D) (hc : w882850 (I ∪ D) x x') :
    w401833 (I ∪ D) x x' = w401833 I x x' := by
  have w042989 : 0 ≤ w536605 D (w253013 D) := w482438 _ _
  have hf : ∀ s, w740982 D v665726 s = if s ≤ 0 then w536605 D (w253013 D) else 0 := fun s => by
    split_ifs with hs <;> simp [w740982, w168728, hs, w844830]
  have hg : ∀ y : w142571 N, y.w892331 I → ∀ s, w740982 (I ∪ D) y s = w740982 I y s + w740982 D v665726 s :=
    fun y hy s => by
    simp only [w740982, w989899 hy hd, w054016 hd (w245513 _ _ _) (w245513 _ _ _)]
  have w808970 := w836055 (I := D) (v665726 : w142571 N)
  simp only [w142571.w401833, w638248] at w808970 ⊢
  have hz := w507505 (x := v665726) (I := D) w413883
  rw [v515806.v524633 (w507505 h) (w507505 h') hz hz (w507505 (h.v426630 Finset.subset_union_left))
    (w507505 (h'.v426630 Finset.subset_union_left)) ?_, w808970, add_zero]
  intro s t
  rw [hg x h, hg x' h', hf, hf]
  rcases eq_or_ne (w536605 D (w253013 D)) 0 with hF | hF
  · simp [hF]
  by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0 <;> simp only [hs, ht, ↓reduceIte, w740982, min_def] <;>
    split_ifs <;> first
    | linarith
    | linarith [w757052 I (w140099 h h' hd hc hF hs ht)]
    | linarith [w757052 I (w140099 h' h hd (w348679 hc) hF ht hs)]

theorem w139030 (h : x.w892331 I) (h' : x'.w892331 I) (le : I ⊆ I') (hc : w882850 I' x x') :
    w401833 I' x x' = w401833 I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact w437843 h h' Finset.disjoint_sdiff hc

theorem w443841 (h : x.w892331 I) : w882850 I x x := by
  exact ⟨h, h, fun s t => (le_total s t).imp (w196757 h ·) (w196757 h ·)⟩

theorem w866072 (h : x.w892331 I) (h₀ : w401833 I x x = 0) : x = v665726 := by
  obtain ⟨hp, hn⟩ := (w507505 h).w155085 h₀
  funext t
  by_cases ht : t ≤ 0
  · have e : w253013 I = x.v377247 I t := w201594 le_rfl (w245513 x I t) (hn t ht).ge
    rw [h.neg t ht, ← e, w918819]
    simp [w142571.v665726, w142571.F, ht]
  · have ht' : 0 < t := not_le.1 ht
    rw [← w845438 h ht', w201594 (w245513 x I t) le_top (by rw [w844830]; exact (hp t ht').le)]
    simp [w142571.v665726, w142571.F, ht]

end w357961.w889567
