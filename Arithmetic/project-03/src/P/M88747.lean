module

public import P.M68071
public import P.M40893

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {K : Type} [Field K] {W : w058570 K} {Γ Δ : Type}

section w851305
variable {I J : Finset v642603}
private theorem w266268 (I : Finset v642603) : (w142571.F (w253013 I)).w892331 I := w142571.w861120 le_rfl
private theorem w844298 (I : Finset v642603) : (w142571.w747705 ⊤ I).w892331 I := w142571.w566887 le_top

private theorem w793539 (I J : Finset v642603) :
    (w142571.F (w253013 I)).add (w142571.F (w253013 J)) = w142571.F (w253013 (I ∪ J)) := by
  funext t
  simp only [w142571.add, w142571.F, w318515]
  split_ifs <;> simp
private theorem w756692 (I J : Finset v642603) : (w142571.w747705 ⊤ I).add (w142571.w747705 ⊤ J) = w142571.w747705 ⊤ (I ∪ J) := by
  funext t
  simp only [w142571.add, w142571.w747705, w337676, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]

theorem w244004 (hd : Disjoint I J) : w851296 W (w886509 (I ∪ J)) = w851296 W (w886509 I) ⊞₂ w851296 W (w886509 J) :=
  (congrArg W.F (w793539 I J)).symm.trans (W.add I J _ _ (w266268 I) (w266268 J) hd)
theorem w839758 (hd : Disjoint I J) : w457746 W (I ∪ J) = w457746 W I ⊞₂ w457746 W J :=
  (congrArg W.F (w756692 I J)).symm.trans (W.add I J _ _ (w844298 I) (w844298 J) hd)
theorem w616543 (I : Finset v642603) : w560912.w880964 (w851296 W (w886509 I)) (w457746 W I) := W.w562655 I
private theorem w674724 {x : w142571 v642603} (h : x.w892331 I) (hd : Disjoint I J) :
    w478944 (w851296 W (w886509 J)) (w457746 W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.w914592 h (w266268 J) hd) (W.w914592 h (w844298 J) hd)).trans (add_zero 0)
theorem w841144 (hd : Disjoint I J) : w457746 W I = w851296 W (w886509 J) ⊞₂ w457746 W (I ∪ J) := by
  rw [w839758 hd, w661912 (w851296 W (w886509 J))]
  exact (w478944.v193183 ((w661912 _ _).trans (w616543 J)) (w674724 (w844298 I) hd).symm).symm
theorem v385934 (hd : Disjoint I J) : w851296 W (w886509 I) = w851296 W (w886509 (I ∪ J)) ⊞₂ w457746 W J := by
  rw [w244004 hd]
  exact (w478944.v193183 (w616543 J) (w674724 (w266268 I) hd)).symm

private theorem w319030 (I : Finset v642603) : (w851296 W (w886509 I)).v463997 = 0 := (W.w292090 ⟨I, w266268 I⟩).1

theorem w313528 {S : W.M.Sub Unit} (h : S ∈ W.M.w056596 (w127576 w142571.v818032 W.F I) Unit) :
    w560912.w911999 (w851296 W (w886509 I)) (w457746 W I) S := by
  refine w322504.w092001 (w616543 I) (w319030 I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := W.w096182 on (w142571.w413883 (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [w142571.w020905] at this
theorem w560012 {S : W.M.Sub Unit} (h : w788341 W I S) : w560912.w911999 (w851296 W (w886509 I)) (w457746 W I) S := by
  refine w322504.w092001 (w616543 I) (w319030 I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := W.w096182 w142571.w413883 on hd a
  rwa [w142571.add_comm', w142571.w020905] at this

theorem w964890.w990904 [W.IsDense] {y : W.M.F} (h : w964890 I y) : w560912.w746031 (w851296 W (w886509 I)) (w457746 W I) y := by
  obtain ⟨α, h₀, h₁⟩ := w058570.IsDense.w641148 (W := W)
  refine ((w616543 I).w584887 y).2 ((w064423 _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, w305471, -, w395860⟩ := w631616 y (half_pos hε)
  obtain ⟨D, hd, w513829⟩ : ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have w224517 := w616543 (W := W) (I ∪ D)
  have cc := w076971 w224517
  have hz : w478944 (w851296 W (w886509 (I ∪ D))) (w457746 W (I ∪ D)) z := (w224517.w584887 z).1 fun t =>
    w313528 (w322504.w885135 (w345894 w513829) (w322504.w872098 (w395860 t)))
  have top : w560912.w746031 (w851296 W (w886509 D)) (w457746 W D) (w851296 W (w886509 (I ∪ D))) := by
    have := W.w096182 (w266268 D) (w266268 I) hd.symm
    rwa [w793539, Finset.union_comm] at this
  have neg : w560912.w746031 (w851296 W (w886509 D)) (w457746 W D) (w457746 W (I ∪ D)) := by
    have := W.w096182 (w844298 D) (w844298 I) hd.symm
    rwa [w756692, Finset.union_comm] at this
  have w403448 := w322504.w509215 h₀ h₁ (w616543 D) (w319030 D) w224517 top neg fun t => w560012 (h.v187697 hd.symm t)
  rw [(w616543 D).w584887] at top neg w403448
  refine ⟨proj _ y, ?_, ((w655158 cc y hz).trans w305471).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, v385934 hd, w841144 hd, w661912 (w851296 W (w886509 D))]
  exact (w710409 ((w661912 _ _).trans (w616543 D)) w224517 (w478944.symm top) (w478944.symm neg)).2 _ (w478944.symm w403448)
    (w441289 cc y)
end w851305

namespace w036615
theorem Is.top {B : w036615} {Z : w131897 → Γ} (h : B.Is Z) : B.top W = w851296 W Z := by rw [w036615.top, ← h]; rfl
theorem v385934 (B : w036615) : B.top W = B.g • w851296 W (w886509 B.I) := by
  rw [w851296, w787874, w515599 B.g ⟨_, w266268 B.I⟩, w142571.w838187]
  rfl
theorem w224517 (B : w036615) : w560912.w880964 (B.top W) (B.v480196 W) := by
  rw [v385934]
  exact w166382 B.g (w616543 B.I)
theorem w623670 (g : w328301) (B : w036615) : (B.move g).top W = g • B.top W ∧ (B.move g).v480196 W = g • B.v480196 W := by
  rw [v385934, v385934]
  exact ⟨mul_smul _ _ _, mul_smul _ _ _⟩
private theorem v114539 (B : w036615) :
    B.v480196 W = W.F fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then B.w511153 else ⊤ := by
  rw [w036615.v480196, w457746, w515599 B.g ⟨_, w844298 B.I⟩]
  refine congrArg W.F (funext fun t => ?_)
  rw [w142571.move, w142571.w747705, top_inf_eq]
  split_ifs
  exacts [Setoid.ext fun _ _ => B.g.1.symm.injective.eq_iff, rfl, rfl]
theorem w787614 {B B' : w036615} (h : B.w511153 = B'.w511153) : B.v480196 W = B'.v480196 W := by rw [v114539, v114539, h]
private theorem w932892.congr {B B' : w036615} (h : B.v910903 = B'.v910903) (h' : B.w511153 = B'.w511153) {y : W.M.F} (hy : B.w932892 W y) :
    B'.w932892 W y := by
  have back : ∀ {Y Y' : v973332 v642603}, Y.move B.g.1 = Y'.move B'.g.1 → Y.move (B'.g⁻¹ * B.g).1 = Y' := fun e => by
    rw [Subgroup.coe_mul, v973332.move_mul, e, ← v973332.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have := w117804.move (back h) (back h') hy
  rwa [smul_smul, mul_inv_cancel_right] at this
theorem w627451 {B B' : w036615} (h : B.v910903 = B'.v910903) (h' : B.w511153 = B'.w511153) (y : W.M.F) :
    B.w932892 W y ↔ B'.w932892 W y := ⟨w932892.congr h h', w932892.congr h.symm h'.symm⟩
theorem w208856 (B : w036615) : B.w662836 (B.top W) ∧ B.w662836 (B.v480196 W) := by
  rw [w036615.w662836, w036615.w662836, v385934, w036615.v480196, inv_smul_smul, inv_smul_smul]
  exact ⟨w622954 (w266268 B.I), w622954 (w844298 B.I)⟩
private theorem w999629 {g : w328301} {Y : v973332 v642603} {Z : w131897 → Γ} (h : Y.move g.1 ≤ Setoid.ker Z) :
    Y ≤ Setoid.ker (w205776 g⁻¹ Z) := by
  rw [← v973332.w529775 g.1, w651897, ← v973332.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
  exact h
theorem v265048.symm {B B₁ B₂ : w036615} (h : B.v265048 B₁ B₂) : B.v265048 B₂ B₁ := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  exact ⟨g, I₂, I₁, hd.symm, v₂, c₂, v₁, c₁, Finset.union_comm I₁ I₂ ▸ v, Finset.union_comm I₁ I₂ ▸ c⟩
theorem v265048.w076362 {B B₁ B₂ : w036615} (h : B.v265048 B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.v480196 W = B₁.v480196 W ⊞₂ B₂.v480196 W ∧ B₁.v480196 W = B₂.top W ⊞₂ B.v480196 W := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top : ∀ {B : w036615} {I}, B.v910903 = (w036615.mk g I).v910903 → B.top W = g • w851296 W (w886509 I) := fun {B I} e => by
    rw [← v385934 ⟨g, I⟩, w036615.top, w036615.top, e]
  have neg : ∀ {B : w036615} {I}, B.w511153 = (w036615.mk g I).w511153 → B.v480196 W = g • w457746 W I := w787614
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← w497732, ← w497732, ← w497732, ← w244004 hd, ← w841144 hd,
    ← w839758 hd]
  exact ⟨rfl, rfl, rfl⟩
theorem v265048.on {B B₁ B₂ : w036615} (h : B.v265048 B₁ B₂) {y : W.M.F} (hy : B₁.w662836 y) : B.w662836 y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (w381547 v c y).2 (w964890.mono ((w381547 v₁ c₁ y).1 hy) Finset.subset_union_left)
theorem v265048.v187697 {B B₁ B₂ : w036615} (h : B.v265048 B₁ B₂) {y : W.M.F} (hy : B.w932892 W y) : B₁.w932892 W y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (w627451 v₁ c₁ y).2 (w117804.mono ((w627451 v c y).1 hy) Finset.subset_union_left)
theorem w980889 (B : w036615) : w848504 {y | B.w932892 W y} ∧ IsClosed {y | B.w932892 W y} := by
  obtain ⟨cone, closed⟩ := w720760 (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, closed.preimage (continuous_const_smul B.g⁻¹)⟩
  · rw [Set.mem_ofPred_eq, w036615.w932892, w834850]
    exact cone.zero
  · rw [Set.mem_ofPred_eq, w036615.w932892, smul_comm]
    exact cone.smul c _ hx
  · rw [Set.mem_ofPred_eq, w036615.w932892, w497732]
    exact cone.box _ hx _ hy
private theorem w104331 {B : w036615} {y : W.M.F}
    (h : w560912.w746031 (w851296 W (w886509 B.I)) (w457746 W B.I) (B.g⁻¹ • y)) : w560912.w746031 (B.top W) (B.v480196 W) y := by
  have := w278211 B.g h
  rwa [smul_inv_smul, ← v385934] at this
theorem w043260 {B : w036615} {y : W.M.F} (h : B.w932892 W y) : w560912.w746031 (B.top W) (B.v480196 W) y :=
  w104331 fun t => w560012 (h t)
end w036615

variable [W.IsDense]
theorem w036615.v265048.w334061 {B B₁ B₂ : w036615} (h : B.v265048 B₁ B₂) {y : W.M.F} (hy : B₂.w662836 y) : B₁.w932892 W y := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, -, -⟩ := h
  exact (w036615.w627451 v₁ c₁ y).2 (w964890.v187697 ((w036615.w381547 v₂ c₂ y).1 hy) hd)
theorem v050344.v187697 {Z : w131897 → Γ} {y : W.M.F} (h : v050344 Z y) {B : w036615} (w512847 : B.w490609 Z) : B.w932892 W y := by
  obtain ⟨A, hA⟩ := (w512847.1.w205776 B.g⁻¹).w086469
  have on : v973332.w662836 (Setoid.ker (w205776 B.g⁻¹ Z)) (A \ B.I) :=
    (w183232 A B.I).le.trans (sup_le hA (w036615.w999629 w512847.2))
  exact ((h.smul B.g⁻¹).w658189 (w736670.2 on)).v187697 Finset.disjoint_sdiff
theorem w036615.w626181 {B : w036615} {y : W.M.F} (h : B.w662836 y) : w560912.w746031 (B.top W) (B.v480196 W) y :=
  w036615.w104331 (w964890.w990904 h)
theorem w036615.w326123 {B : w036615} {x y : W.M.F} (hx : B.w662836 x) (hy : B.w662836 y) :
    w530770 (B.top W) (x ⊞₂ y) = w530770 (B.top W) x + w530770 (B.top W) y :=
  w478944.w772878 B.w224517 ((B.w224517.w584887 x).1 (w036615.w626181 hx)) ((B.w224517.w584887 y).1 (w036615.w626181 hy))
theorem w326123 [Fintype Γ] {E : w131897 → Γ} (hE : w369767 E) {x y : W.M.F} (hx : v050344 E x) (hy : v050344 E y) :
    w530770 (w851296 W E) (x ⊞₂ y) = w530770 (w851296 W E) x + w530770 (w851296 W E) y := by
  obtain ⟨E', -, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  rw [← hB.top]
  exact w036615.w326123 (hx.on hB.ge) (hy.on hB.ge)

end w357961.w080701
