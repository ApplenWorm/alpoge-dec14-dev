module

public import P.M50030

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w352282
open w903466 v767560
variable {K : Type} [Field K] {W : w058570 K} {Γ Δ Θ : Type}

theorem w879404 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (h : w369767 E) {f : Γ → Δ}
    (hf : Function.Bijective f) :
    w369767 (f ∘ E) :=
  h.comp (w546029 (Equiv.ofBijective f hf))
theorem w733382 (Z : w131897 → Γ) (f : Γ → Δ) : w704569 (f ∘ Z) Z :=
  w063112.w733382 Z f
theorem w918754 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') :=
  w063112.w918754 Z Z'
theorem w240671 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') :=
  w063112.w240671 Z Z'
theorem w061985 {B : w036615} {Z : w131897 → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) :
    B.Is (f ∘ Z) := by
  rw [w036615.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem w053417 {B : w036615} {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : B.Is Z) (h' : w704569 Z' Z) :
    B.w901580 Z' := by
  rw [w036615.w901580, ← h]
  exact w032979 h'
theorem w576648 {B : w036615} {Z : w131897 → Γ} (h : B.Is Z) {y : W.M.F} (hy : v050344 Z y) : B.w662836 y :=
  hy.on h.ge
structure v893965 [Fintype Γ] (I : Finset v642603) (e : w131897 → Γ) : Prop where
  w405995 : w369767 e
  is : (w036615.v114596 I).Is e

namespace v893965
variable [Fintype Γ] [Fintype Δ] {I J : Finset v642603} {e : w131897 → Γ} {w : w131897 → Δ}
theorem v616128 (h : v893965 I e) : DependsOn e (I : Set v642603) :=
  w063112.w963161 h.is
theorem v255836 (h : v893965 I e) (h' : v893965 J w) (hd : Disjoint I J) : Indep e w :=
  w188743 h.v616128 h'.v616128 hd
theorem v908891 (h : v893965 I e) (h' : v893965 J w) (hd : Disjoint I J) : v893965 (I ∪ J) (v908891 e w) :=
  ⟨w250976.2 ⟨h.w405995, h'.w405995, h.v255836 h' hd⟩, by
    rw [w063112.w420725, w981021, w063112.w420725.1 h.is,
      w063112.w420725.1 h'.is, w318515]⟩
theorem v754893 (h : v893965 I e) {f : Γ → Δ} (hf : Function.Bijective f) : v893965 I (f ∘ e) :=
  ⟨w879404 h.w405995 hf, w061985 h.is hf.injective⟩
theorem w658189 (h : v893965 I e) {y : W.M.F} (hy : v050344 e y) : w964890 I y :=
  hy.w658189 h.v616128
theorem w841144 (h' : v893965 J w) (hd : Disjoint I J) : w457746 W I = w851296 W w ⊞₂ w457746 W (I ∪ J) := by
  rw [w357961.w080701.w841144 hd]
  show W.F _ ⊞₂ _ = W.F _ ⊞₂ _
  rw [w063112.w420725.1 h'.is]
  rfl
end v893965

private theorem w514411 {S : Finset v642603} {z : w131897 → Γ} (hz : (w036615.v114596 S).Is z) {g : w328301}
    (hg : w205776 g z = z) : (w036615.mk g S).Is z := by
  show Setoid.ker z = v973332.move g.1 (w253013 S)
  rw [← w063112.w420725.1 hz, ← w651897, hg]

private theorem w278922 [Fintype Δ] {S₁ S₂ S : Finset v642603} (hd : Disjoint S₁ S₂)
    (hS : S₁ ∪ S₂ = S) {g : w328301} (hg : Renaming g.1 S) {z : w131897 → Δ} (hz : v893965 S₂ z) :
    (w036615.mk g S₁).v480196 W = w851296 W (w205776 g z) ⊞₂ w457746 W S := by
  have hn : g • w457746 W S = w457746 W S :=
    (w036615.w787614 (B := ⟨g, S⟩) (B' := w036615.v114596 S) hg.w901088.2).trans (one_smul _ _)
  show g • w457746 W S₁ = _
  rw [hz.w841144 hd, hS, w497732, w700113 g hz.w405995.1, hn]

private theorem w667821 [Fintype Δ] {S : Finset v642603} {Z : w131897 → Δ} (h : v893965 S Z) (F : Δ ≃ Δ) :
    ∃ g : w328301, Renaming g.1 S ∧ w205776 g Z = F ∘ Z :=
  w080701.conj h.v616128 (w063112.w366782 h.v616128 (w063112.w733382 Z F))
    (w063112.w664926 h.w405995 (h.w405995.comp (w546029 F)))

variable [W.IsDense]

theorem w952442 {B : w036615} {z : w131897 → Γ} {z' : w131897 → Δ} (h : Indep z z') (hz : B.w901580 z)
    (hz' : B.w901580 z') :
    w851296 W z ⊞₂ (w851296 W z' ⊞₂ B.v480196 W) = w851296 W (v908891 z z') ⊞₂ B.v480196 W := by
  rw [(w878789 h).1, w903466.w478944.v084743 (v431133 B) (w044284 ((w866599 h.1).on hz)).symm
    (w044284 ((w866599 h.2.1).on hz')).symm]
theorem w099452 {B : w036615} {x y : W.M.F} (hx : B.w662836 x) (hy : B.w662836 y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.v480196 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.v480196 W := by
  rw [w658576]
  exact (w903466.w478944.v084743 (w903466.w586972 (v431133 B) θ) ((w044284 hx).symm.v391426 θ)
    (((w044284 hy).symm.smul θ).v391426 θ)).symm
variable [Fintype Γ] [AddCommGroup Γ]
structure w345695 (θ : ℝ≥0) (M P : (w131897 → Γ) → W.M.F) : Prop where
  w830720 : w762319 M
  w716020 : w762319 P
  sum : ∀ e, w369767 e → P e ⊞₂ M e = θ • w851296 W e
  le : Le M fun e => θ • w851296 W e
  neg : ∀ e, w369767 e → M (fun ω => -e ω) = M e

def w654201 (W : w058570 K) (I : Finset v642603) (e w : w131897 → Γ) : W.M.F :=
  w851296 W (fun ω => e ω + w ω) ⊞₂ w457746 W I

variable {θ : ℝ≥0} {M P : (w131897 → Γ) → W.M.F} {I J J' : Finset v642603} {e w w' : w131897 → Γ}

omit [W.IsDense] in
private theorem w211927 (he : v893965 I e) (hw : v893965 J w) (hd : Disjoint I J) :
    w964890 (I ∪ J) (w851296 W fun ω => e ω + w ω) :=
  have f := w063112.w733382 (v908891 e w) fun p : Γ × Γ => p.1 + p.2
  (he.v908891 hw hd).w658189 ((w866599 ((he.v908891 hw hd).w405995.1.w966344 f)).mono f)

private theorem w316172 (he : v893965 I e) (hw : v893965 J w) (hw' : v893965 J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (w513829 : Disjoint J J') {g : w328301} (hg : Renaming g.1 (J ∪ J' ∪ I))
    (ge : w205776 g e = fun ω => e ω + w ω + w' ω) (w457555 : w205776 g w' = w') :
    (w036615.mk g J).v480196 W = w654201 W (I ∪ J) e w := by
  have h₂ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', w513829⟩
  rw [w278922 (Finset.disjoint_union_right.2 ⟨hd.symm, w513829⟩) (by ext; simp; tauto) hg
    (he.v908891 hw' hd')]
  show w851296 W (v908891 (w205776 g e) (w205776 g w')) ⊞₂ _ = _
  rw [ge, w457555, w654201, v893965.w841144 hw' h₂, show I ∪ J ∪ J' = J ∪ J' ∪ I by ext; simp; tauto,
    ← w903466.w478944.v084743 (w309608 (w616543 _))
      (w047611 (w616543 _) ((w211927 he hw hd).mono ?_).w990904).symm
      (w047611 (w616543 _) ((hw'.w658189 (w866599 hw'.w405995.1)).mono ?_).w990904).symm,
    ← (w878789 (((he.v908891 hw hd).v255836 hw' h₂).mono
      (w063112.w733382 _ fun p : Γ × Γ => p.1 + p.2) (w063112.w656511 _))).1]
  · congr 1
    exact w715882 (w063112.w733382 (v908891 _ w') fun p : Γ × Γ => (p.1 + p.2, p.2))
      fun x y h => by
        simp only [v908891, Prod.mk.injEq] at h ⊢
        exact ⟨by simpa [h.2] using h.1, h.2⟩
  all_goals intro x hx; simp at hx ⊢; tauto

omit [W.IsDense] in
private theorem w348408 (he : v893965 I e) (hw : v893965 J w) (hd : Disjoint I J) :
    ∃ B : w036615, B.Is e ∧ B.v480196 W = w654201 W (I ∪ J) e w := by
  obtain ⟨g, hg, h⟩ := w667821 (he.v908891 hw hd) (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
  exact ⟨_, w514411 he.is (congrArg (Prod.fst ∘ ·) h),
    (w278922 hd rfl hg hw).trans
      (congrArg (w851296 W · ⊞₂ w457746 W (I ∪ J)) (congrArg (Prod.snd ∘ ·) h))⟩

omit [W.IsDense] in
theorem w012118 (he : v893965 I e) (hw : v893965 J w) (hd : Disjoint I J) :
    (∃ B : w036615, B.Is e ∧ B.v480196 W = w654201 W (I ∪ J) e w) ∧
      ∃ B : w036615, B.Is w ∧ B.v480196 W = w654201 W (I ∪ J) e w := by
  refine ⟨w348408 he hw hd, ?_⟩
  simpa only [w654201, add_comm (w _), Finset.union_comm J I] using w348408 (W := W) hw he hd.symm
omit [W.IsDense] in
theorem w362617 (he : v893965 I e) (hw : v893965 J w) (hd : Disjoint I J) :
    w964890 (I ∪ J) (w654201 W (I ∪ J) e w) :=
  (w070183 (I ∪ J)).1.box _ (w211927 he hw hd) _ (w622954 (w142571.w566887 le_top))
theorem w345695.swap (h : w345695 θ M P) (he : v893965 I e) (hw : v893965 J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • w654201 W (I ∪ J) e w = M w ⊞₂ θ • w654201 W (I ∪ J) e w := by
  have k := h.le (fun ω => -e ω) (fun ω => e ω + w ω) ((he.v908891 hw hd).w405995.comp
    (w546029 (Equiv.prodShear (Equiv.neg Γ) Equiv.addLeft)))
  simp only [neg_add_cancel_left, h.neg e he.w405995] at k
  unfold w654201
  rw [← w953222, w099452
    (w078698.2 ((he.w658189 (h.w830720.eqv.v062926 he.w405995)).mono Finset.subset_union_left))
    (w078698.2 (w211927 he hw hd)), w099452
    (w078698.2 ((hw.w658189 (h.w830720.eqv.v062926 hw.w405995)).mono Finset.subset_union_right))
    (w078698.2 (w211927 he hw hd)), ← k]
theorem w345695.w224517 (h : w345695 θ M P) (hw : w369767 w) {B : w036615} (hB : B.Is w) :
    (M w ⊞₂ θ • B.v480196 W) ⊞₂ P w = 0 ∧ w521195 (M w ⊞₂ θ • B.v480196 W) ∧ B.w662836 (M w ⊞₂ θ • B.v480196 W) := by
  have w825371 := w903466.w586972 (v431133 (W := W) B) θ
  have w288029 := (h.w830720.eqv.v062926 hw).on hB.ge
  have h₀ : (M w ⊞₂ θ • B.v480196 W) ⊞₂ P w = 0 := by
    rw [w661912 _ (P w), ← w903466.w478944.v084743 w825371
      ((w044284 ((h.w716020.eqv.v062926 hw).on hB.ge)).symm.v391426 θ) ((w044284 w288029).symm.v391426 θ),
      h.sum w hw, ← hB.top (W := W), w661912, w825371]
  refine ⟨h₀, fun p hp => ?_,
    (w607628 B).1.box _ w288029 _ ((w607628 B).1.smul θ _ (w036615.w208856 B).2)⟩
  simpa [h₀, w044525 p, (h.w716020.w252960 w hw).w520991 ((h.w716020.eqv.v062926 hw).w590214 hw.1) hp] using
    w828581 p (M w ⊞₂ θ • B.v480196 W) (P w)
theorem w345695.w775305 (h : w345695 θ M P) (he : v893965 I e) (hw : v893965 J w) (hw' : v893965 J' w')
    (hd : Disjoint I J) (hd' : Disjoint I J') (w513829 : Disjoint J J') :
    w530770 (M e ⊞₂ θ • w654201 W (I ∪ J') e w') (M e ⊞₂ θ • w654201 W (I ∪ J) e w) = 0 ∧
      w530770 (M e ⊞₂ θ • w654201 W (I ∪ J') e w') (P w) = 0 := by
  obtain ⟨g, hg, hc⟩ := w667821 ((hw.v908891 hw' w513829).v908891 he (Finset.disjoint_union_left.2
    ⟨hd.symm, hd'.symm⟩)) (Equiv.prodShear (Equiv.refl _) fun p : Γ × Γ =>
      (Equiv.addRight p.1).trans (Equiv.addRight p.2))
  have ge : w205776 g e = fun ω => e ω + w ω + w' ω := congrArg (Prod.snd ∘ ·) hc
  have w942977 : w205776 g w = w := congrArg (Prod.fst ∘ Prod.fst ∘ ·) hc
  have w457555 : w205776 g w' = w' := congrArg (Prod.snd ∘ Prod.fst ∘ ·) hc
  rw [h.swap he hw hd, h.swap he hw' hd', ← w316172 he hw hw' hd hd' w513829 hg ge w457555,
    ← w316172 he hw' hw hd' hd w513829.symm (Finset.union_comm J J' ▸ hg)
      (ge.trans (funext fun ω => add_right_comm _ _ _)) w942977]
  have o := h.w224517 hw.w405995 (w514411 hw.is w942977)
  have o' := h.w224517 hw'.w405995 (w514411 hw'.is w457555)
  have sp := (w765380 g w513829).symm
  exact ⟨w887121 o'.2.1 o'.2.2 (sp.w334061 o.2.2),
    w887121 o'.2.1 o'.2.2 (sp.w334061 ((h.w716020.eqv.v062926 hw.w405995).on (w514411 hw.is w942977).ge))⟩
theorem w345695.w199037 (h : w345695 θ M P) (he : v893965 I e) {J : ℕ → Finset v642603} {w : ℕ → w131897 → Γ}
    (hw : ∀ i, v893965 (J i) (w i)) (hd : ∀ i, Disjoint I (J i))
    (w513829 : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : v050344 e ξ) (hip : θ * w530770 ξ (w851296 W e) ≤ w530770 ξ (M e)) (n : ℕ) :
    w225675 (w199037 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • w654201 W (I ∪ J i) e (w i)) n) ^ 2 ≤
            w225675 ξ ^ 2 + w225675 (P e) ^ 2 / (n + 1) ∧
      dist (w199037 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • w654201 W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤
        w225675 (P e) ^ 2 / (n + 1) := by
  have w339905 : ∀ i, (M e ⊞₂ θ • w654201 W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, hn⟩ := (w012118 (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← hn]
    exact (h.w224517 (hw i).w405995 hB).1
  have hP : ∀ i, w530770 ξ (P (w i)) = 0 := fun i => (w044525 _ _).trans (w145035
    (he.v255836 (hw i) (hd i)).symm (h.w716020.w252960 _ (hw i).w405995) (h.w716020.eqv.v062926 (hw i).w405995) hξ)
  have hm : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • w654201 W (I ∪ J i) e (w i) =
      ξ ⊞₂ (M e ⊞₂ θ • w654201 W (I ∪ J i) e (w i)) ∧
        0 ≤ w530770 ξ (M e ⊞₂ θ • w654201 W (I ∪ J i) e (w i)) := fun i => by
    obtain ⟨B, hB, hn⟩ := (w012118 (W := W) he (hw i) (hd i)).1
    have w825371 := w903466.w586972 (v431133 (W := W) B) θ
    have w545152 := (w044284 (hξ.on hB.ge)).symm.v391426 θ
    have pM := (w044284 ((h.w830720.eqv.v062926 he.w405995).on hB.ge)).symm.v391426 θ
    have e₁ := w545152.symm
    rw [w903466.w478944, w659468, hB.top] at e₁
    rw [← hn, w903466.w478944.w828581 w825371 pM w545152]
    exact ⟨w903466.w478944.v084743 w825371 w545152 pM, by linarith⟩
  rw [funext fun i => (hm i).1]
  refine w745482 (P := fun i => P (w i)) w339905 (fun i => ⟨le_antisymm ?_ (hm i).2, hP i⟩)
    (fun i i' w713276 => h.w775305 he (hw i) (hw i') (hd i) (hd i') (w513829 i i' (Ne.symm w713276)))
    (fun i => ?_) n
  · have h₁ := w828581 ξ (M e ⊞₂ θ • w654201 W (I ∪ J i) e (w i)) (P (w i))
    rw [w339905 i, hP i, w087532] at h₁
    linarith
  · obtain ⟨g, hg⟩ := conj' he.w405995.1 (hw i).w405995.1
      (w063112.w664926 he.w405995 (hw i).w405995)
    rw [← (w903466.w098175 (w339905 i)).1, ← hg, ← h.w716020.eqv g e he.w405995, w225675, w225675,
      ← dist_smul g (P e) 0, w834850]
end w357961.w080701.w352282
