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

private theorem w765135 (I : Finset v642603) : w851296 W (w886509 I) = W.F (w142571.F (w253013 I)) := by
  rw [w851296, w787874]

private theorem w498758 {I D : Finset v642603} {x : w142571 v642603} (hx : x.w892331 I)
    (h : Disjoint I D) : w478944 (w851296 W (w886509 D)) (w457746 W D) (W.F x) := by
  rw [w765135]
  show w530770 (W.F x) (W.F (w142571.F (w253013 D))) + w530770 (W.F x) (W.F (w142571.w747705 ⊤ D)) = 0
  rw [W.w914592 hx (w142571.w861120 le_rfl) h, W.w914592 hx (w142571.w566887 le_top) h, add_zero]

private theorem w044284 {I D : Finset v642603} (h : Disjoint I D) :
    w478944 (w851296 W (w886509 D)) (w457746 W D) (w851296 W (w886509 I)) :=
  w765135 (W := W) I ▸ w498758 (w142571.w861120 le_rfl) h

theorem w244004 (hd : Disjoint I J) : w851296 W (w886509 (I ∪ J)) = w851296 W (w886509 I) ⊞₂ w851296 W (w886509 J) := by
  rw [← (w878789 (w188743 (w063112.w866709 I)
    (w063112.w866709 J) hd)).1, w851296, w851296, w981021, w787874, w787874, w787874, w318515]

theorem w839758 (hd : Disjoint I J) : w457746 W (I ∪ J) = w457746 W I ⊞₂ w457746 W J := by
  refine (congrArg W.F (funext fun t => ?_)).trans <|
    W.add I J _ _ (w142571.w566887 le_top) (w142571.w566887 le_top) hd
  simp only [w142571.w747705, w142571.add, w337676]; split_ifs <;> first | rfl | simp

theorem w616543 (I : Finset v642603) : w560912.w880964 (w851296 W (w886509 I)) (w457746 W I) :=
  w765135 (W := W) I ▸ W.w562655 I

theorem w841144 (hd : Disjoint I J) : w457746 W I = w851296 W (w886509 J) ⊞₂ w457746 W (I ∪ J) := by
  rw [w839758 hd, w661912]
  exact (w478944.v193183 ((w661912 _ _).trans (w616543 J))
    (w498758 (w142571.w566887 le_top) hd).symm).symm

theorem v385934 (hd : Disjoint I J) : w851296 W (w886509 I) = w851296 W (w886509 (I ∪ J)) ⊞₂ w457746 W J := by
  rw [w244004 hd]; exact (w478944.v193183 (w616543 J) (w044284 hd)).symm

theorem w313528 {S : W.M.Sub Unit} (h : S ∈ W.M.w056596 (w127576 w142571.v818032 W.F I) Unit) :
    w560912.w911999 (w851296 W (w886509 I)) (w457746 W I) S := by
  rw [w765135]
  refine w322504.w092001 (W.w562655 I) (W.w292090 ⟨I, w142571.w861120 le_rfl⟩).1 ?_ h
  rintro U ⟨x, a, -, hx, rfl⟩
  simpa only [w142571.w020905] using
    W.w096182 hx (w142571.w413883 (I := ∅)) (Finset.disjoint_empty_right I) a

theorem w560012 {S : W.M.Sub Unit} (h : w788341 W I S) :
    w560912.w911999 (w851296 W (w886509 I)) (w457746 W I) S := by
  rw [w765135]
  refine w322504.w092001 (W.w562655 I) (W.w292090 ⟨I, w142571.w861120 le_rfl⟩).1 ?_ h
  rintro U ⟨I', hd, x, a, -, hx, rfl⟩
  simpa only [w142571.add_comm', w142571.w020905] using W.w096182 (w142571.w413883 (I := I)) hx hd a

theorem w964890.w990904 [W.IsDense] {y : W.M.F} (h : w964890 I y) :
    w560912.w746031 (w851296 W (w886509 I)) (w457746 W I) y := by
  obtain ⟨α, α₀, α₁⟩ := w058570.IsDense.w641148 W
  rw [(w616543 I).w083920]
  refine (w064423 _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, w395860⟩ := w631616 y (half_pos hε)
  have hID : Disjoint I (J \ I) := Finset.disjoint_sdiff
  have w647082 := w616543 (W := W) (J \ I)
  have w567828 : w560912.w880964 (w457746 W (J \ I)) (w851296 W (w886509 (J \ I))) := (w661912 _ _).trans w647082
  have w336964 := w616543 (W := W) (I ∪ J \ I)
  have pm := w244004 (W := W) hID ▸ w478944.box w647082 (w044284 hID) (w216329 w647082)
  have pm' := w839758 (W := W) hID ▸
    w478944.box w647082 (w498758 (w142571.w566887 le_top) hID) (w216329 w567828).symm
  have w127156 := w322504.w509215 α₀ α₁ w647082
    (w765135 (W := W) _ ▸ (W.w292090 ⟨_, w142571.w861120 le_rfl⟩).1) w336964
    (w647082.w083920.2 pm) (w647082.w083920.2 pm') (w560012 <| w964890.v187697 h hID.symm ·)
  have w557745 := w903466.w710409 w567828 w336964 pm.symm pm'.symm
  have w990904 := (show w560912.w880964 _ _ from w557745.1).w083920.2
    (w557745.2 _ (w647082.w083920.1 w127156).symm (v767560.w441289 (w076971 w336964) y))
  rw [← v385934 hID, w661912, ← w841144 hID] at w990904
  refine ⟨_, (w616543 I).w083920.1 w990904, (v767560.w655158 (w076971 w336964) y
    (w336964.w083920.1 fun t => w313528 (w322504.w885135 (w345894 ?_)
      (w322504.w872098 (w395860 t))))).trans_lt (hz.trans_lt (half_lt_self hε))⟩
  rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right

end w851305

namespace w036615

private theorem w232185 (g : w328301) : (⊥ : v973332 v642603).move g.1 = ⊥ :=
  Setoid.ext fun a b => by rw [v973332.move]; simp

private theorem w050285 (g : w328301) : (⊤ : v973332 v642603).move g.1 = ⊤ :=
  Setoid.ext fun a b => by rw [v973332.move]

theorem Is.top {B : w036615} {Z : w131897 → Γ} (h : B.Is Z) : B.top W = w851296 W Z := by
  simp only [w036615.top, w851296, show Setoid.ker Z = B.v910903 from h]

theorem v385934 (B : w036615) : B.top W = B.g • w851296 W (w886509 B.I) := by
  rw [w700113 B.g (w063112.w977788 B.I)]
  simp only [w036615.top, w851296, w651897, w787874, w036615.v910903]

theorem w224517 (B : w036615) : w560912.w880964 (B.top W) (B.v480196 W) :=
  (w036615.v385934 (W := W) B) ▸ w166382 B.g (w616543 B.I)

theorem w623670 (g : w328301) (B : w036615) :
    (B.move g).top W = g • B.top W ∧ (B.move g).v480196 W = g • B.v480196 W := by
  simp [w036615.v385934, w036615.v480196, w036615.move, mul_smul]

theorem w787614 {B B' : w036615} (h : B.w511153 = B'.w511153) : B.v480196 W = B'.v480196 W := by
  simp only [w036615.v480196, w457746]; repeat rw [w515599 _ ⟨_, w142571.w566887 le_top⟩]
  congr 1; funext t; simp only [w142571.move, w142571.w747705, top_inf_eq]
  split_ifs <;> first | exact h | rw [w232185, w232185] | rw [w050285, w050285]

theorem w627451 {B B' : w036615} (h : B.v910903 = B'.v910903) (h' : B.w511153 = B'.w511153) (y : W.M.F) :
    B.w932892 W y ↔ B'.w932892 W y := by
  suffices ∀ {B B' : w036615}, B.v910903 = B'.v910903 → B.w511153 = B'.w511153 → w036615.w932892 W B y → w036615.w932892 W B' y from
    ⟨this h h', this h.symm h'.symm⟩
  intro B B' w573381 hc hy
  have back {V U} (e : v973332.move B.g.1 V = v973332.move B'.g.1 U) : v973332.move (B'.g⁻¹ * B.g).1 V = U :=
    (congrArg (v973332.move (B'.g⁻¹).1) e).trans (congrArg (v973332.move ·.1 U) (inv_mul_cancel B'.g))
  simpa only [w036615.w932892, smul_smul, mul_assoc, mul_inv_cancel, mul_one] using
    w117804.move (back w573381) (back hc) hy

theorem w208856 (B : w036615) : B.w662836 (B.top W) ∧ B.w662836 (B.v480196 W) := by
  simp only [w036615.w662836, w036615.v385934, w036615.v480196, inv_smul_smul, w851296, w787874, w457746]
  exact ⟨w622954 (w142571.w861120 le_rfl), w622954 (w142571.w566887 le_top)⟩

theorem v265048.symm {B B₁ B₂ : w036615} (h : B.v265048 B₁ B₂) : B.v265048 B₂ B₁ := by
  obtain ⟨g, I, J, hd, a, b, c, d, e, f⟩ := h
  exact ⟨g, J, I, hd.symm, c, d, a, b, by rwa [Finset.union_comm], by rwa [Finset.union_comm]⟩

theorem v265048.w076362 {B B₁ B₂ : w036615} (h : B.v265048 B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.v480196 W = B₁.v480196 W ⊞₂ B₂.v480196 W ∧ B₁.v480196 W = B₂.top W ⊞₂ B.v480196 W := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  have top {C : w036615} {I : Finset v642603} (w573381 : C.v910903 = ({ g := g, I := I } : w036615).v910903) :
      C.top W = g • w851296 W (w886509 I) := by simp only [w036615.top, w573381]; exact w036615.v385934 _
  have neg {C : w036615} {I : Finset v642603} (hc : C.w511153 = ({ g := g, I := I } : w036615).w511153) :
      C.v480196 W = g • w457746 W I := w036615.w787614 hc
  refine ⟨?_, ?_, ?_⟩
  · rw [top h, top h₁, top h₂, w080701.w244004 hd, w497732]
  · rw [neg h', neg h₁', neg h₂', w080701.w839758 hd, w497732]
  · rw [neg h₁', top h₂, neg h', w080701.w841144 hd, w497732]

theorem v265048.on {B B₁ B₂ : w036615} (h : B.v265048 B₁ B₂) {y : W.M.F} (hy : B₁.w662836 y) : B.w662836 y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (w381547 h h' y).2 fun k I' hr hdis =>
    (w381547 h₁ h₁' y).1 hy k I' hr (hdis.mono_left Finset.subset_union_left)

theorem v265048.v187697 {B B₁ B₂ : w036615} (h : B.v265048 B₁ B₂) {y : W.M.F} (hy : B.w932892 W y) :
    B₁.w932892 W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (w036615.w627451 h₁ h₁' y).2
    (w117804.mono ((w036615.w627451 h h' y).1 hy) Finset.subset_union_left)

theorem w980889 (B : w036615) : w848504 {y | B.w932892 W y} ∧ IsClosed {y | B.w932892 W y} := by
  obtain ⟨cone, closed⟩ := w720760 (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩,
    closed.preimage (isometry_smul W.M.F B.g⁻¹).continuous⟩
  · exact (w834850 (X := W.M.F) B.g⁻¹ ▸ cone.zero :)
  · exact (w027568 W B.g⁻¹ c x ▸ cone.smul c _ hx :)
  · exact (w497732 B.g⁻¹ x y ▸ cone.box _ hx _ hy :)

private theorem w973256 {B : w036615} {y : W.M.F}
    (h : w560912.w746031 (w851296 W (w886509 B.I)) (w457746 W B.I) (B.g⁻¹ • y)) : w560912.w746031 (B.top W) (B.v480196 W) y := by
  have w043798 := w278211 B.g h
  rwa [smul_inv_smul, ← w036615.v385934] at w043798

theorem w043260 {B : w036615} {y : W.M.F} (h : B.w932892 W y) : w560912.w746031 (B.top W) (B.v480196 W) y :=
  w973256 fun a => w560012 (h a)

end w036615

variable [W.IsDense]

theorem w036615.v265048.w334061 {B B₁ B₂ : w036615} (h : B.v265048 B₁ B₂) {y : W.M.F} (hy : B₂.w662836 y) :
    B₁.w932892 W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (w036615.w627451 h₁ h₁' y).2 (w964890.v187697 ((w036615.w381547 h₂ h₂' y).1 hy) hd)

theorem v050344.v187697 {Z : w131897 → Γ} {y : W.M.F} (h : v050344 Z y) {B : w036615} (w512847 : B.w490609 Z) : B.w932892 W y := by
  obtain ⟨⟨J, w513829⟩, hle⟩ := w063112.w965917 B ▸ w063112.w968837 w512847 B.g⁻¹
  have dep : DependsOn (w205776 B.g⁻¹ Z) ((J \ B.I : Finset v642603) : Set v642603) :=
    w736670.2 (show w253013 (J \ B.I) ≤ _ from
      w183232 J B.I ▸ sup_le (w736670.1 w513829) hle)
  exact w964890.v187697 (fun k I' hr hdis =>
    v050344.smul h B.g⁻¹ k (Renaming.w238273 hr hdis.symm dep))
    (Finset.disjoint_sdiff : Disjoint B.I (J \ B.I))

theorem w036615.w626181 {B : w036615} {y : W.M.F} (h : B.w662836 y) : w560912.w746031 (B.top W) (B.v480196 W) y :=
  w036615.w973256 (w964890.w990904 h)

theorem w036615.w326123 {B : w036615} {x y : W.M.F} (hx : B.w662836 x) (hy : B.w662836 y) :
    w530770 (B.top W) (x ⊞₂ y) = w530770 (B.top W) x + w530770 (B.top W) y :=
  w560912.w880964.w772878 (w036615.w224517 B) (w036615.w626181 hx) (w036615.w626181 hy)

theorem w326123 [Fintype Γ] {E : w131897 → Γ} (hE : w369767 E) {x y : W.M.F} (hx : v050344 E x)
    (hy : v050344 E y) :
    w530770 (w851296 W E) (x ⊞₂ y) = w530770 (w851296 W E) x + w530770 (w851296 W E) y := by
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := w369767.w503276 hE <| w188743
    (Z' := fun _ => ()) (I' := ∅) hI (fun _ _ _ => rfl) I.disjoint_empty_right
  rw [← w036615.Is.top hB]
  exact w036615.w326123 (v050344.on hx hB.ge) (v050344.on hy hB.ge)

end w357961.w080701
