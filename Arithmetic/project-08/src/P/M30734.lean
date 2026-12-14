module

public import P.M50030

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w352282
open w903466 v767560
variable {K : Type} [Field K] {W : w058570 K} {Γ Δ Θ : Type}

theorem w879404 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (h : w369767 E) {f : Γ → Δ} (hf : Function.Bijective f) :
    w369767 (f ∘ E) := h.comp (w546029 (Equiv.ofBijective f hf))
theorem w733382 (Z : w131897 → Γ) (f : Γ → Δ) : w704569 (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem w918754 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem w240671 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') := fun _ _ e => congrArg Prod.snd e
theorem w061985 {B : w036615} {Z : w131897 → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) : B.Is (f ∘ Z) := by
  rw [w036615.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem w053417 {B : w036615} {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : B.Is Z) (h' : w704569 Z' Z) : B.w901580 Z' := by
  rw [w036615.w901580, ← h]
  exact fun a b e => h' a b e
theorem w576648 {B : w036615} {Z : w131897 → Γ} (h : B.Is Z) {y : W.M.F} (hy : v050344 Z y) : B.w662836 y :=
  hy.on (w053417 h fun _ _ e => e)

structure v893965 [Fintype Γ] (I : Finset v642603) (e : w131897 → Γ) : Prop where
  w405995 : w369767 e
  is : (w036615.v114596 I).Is e

namespace v893965
variable [Fintype Γ] [Fintype Δ] {I J : Finset v642603} {e : w131897 → Γ} {w : w131897 → Δ}
theorem v616128 (h : v893965 I e) : DependsOn e (I : Set v642603) := w736670.2 h.is.ge
theorem v255836 (h : v893965 I e) (h' : v893965 J w) (hd : Disjoint I J) : Indep e w := w188743 h.v616128 h'.v616128 hd
theorem v908891 (h : v893965 I e) (h' : v893965 J w) (hd : Disjoint I J) : v893965 (I ∪ J) (v908891 e w) :=
  ⟨w250976.2 ⟨h.w405995, h'.w405995, h.v255836 h' hd⟩, by
    rw [w036615.Is, w981021, h.is, h'.is]; exact (w318515 I J).symm⟩
theorem v754893 (h : v893965 I e) {f : Γ → Δ} (hf : Function.Bijective f) : v893965 I (f ∘ e) :=
  ⟨w879404 h.w405995 hf, w061985 h.is hf.1⟩
theorem w658189 (h : v893965 I e) {y : W.M.F} (hy : v050344 e y) : w964890 I y := hy.w658189 h.v616128
theorem w841144 (h' : v893965 J w) (hd : Disjoint I J) : w457746 W I = w851296 W w ⊞₂ w457746 W (I ∪ J) := by
  have := (w765380 1 hd).w076362 (W := W) |>.2.2
  rwa [← w036615.v114596, ← w036615.v114596, ← w036615.v114596, w953222, w953222, h'.is.top] at this
end v893965

variable [W.IsDense]
theorem w952442 {B : w036615} {z : w131897 → Γ} {z' : w131897 → Δ} (h : Indep z z') (hz : B.w901580 z) (hz' : B.w901580 z') :
    w851296 W z ⊞₂ (w851296 W z' ⊞₂ B.v480196 W) = w851296 W (v908891 z z') ⊞₂ B.v480196 W := by
  rw [(w878789 h).1, w903466.w478944.v084743 (v431133 B) (w044284 ((w866599 h.1).on hz)).symm
    (w044284 ((w866599 h.2.1).on hz')).symm]

theorem w099452 {B : w036615} {x y : W.M.F} (hx : B.w662836 x) (hy : B.w662836 y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.v480196 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.v480196 W := by
  rw [w658576, w903466.w478944.v084743 (w586972 (v431133 B) θ) ((w044284 hx).symm.v391426 θ)
    ((w044284 ((w607628 B).1.smul θ _ hy)).symm.v391426 θ)]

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
theorem w012118 (he : v893965 I e) (hw : v893965 J w) (hd : Disjoint I J) :
    (∃ B : w036615, B.Is e ∧ B.v480196 W = w654201 W (I ∪ J) e w) ∧ ∃ B : w036615, B.Is w ∧ B.v480196 W = w654201 W (I ∪ J) e w := by
  have g₁ := (he.v908891 hw hd).v754893 (f := fun x => (x.1, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (add_left_cancel (h₂.trans (congrArg (· + y.2) h₁.symm))))
  have g₂ := (he.v908891 hw hd).v754893 (f := fun x => (x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁)
  obtain ⟨B₁, B₂, s, b₁, b₂⟩ := w036615.w528022 (E := e) (E' := fun ω => e ω + w ω) g₁.is g₁.w405995
  obtain ⟨B₃, B₄, s', b₃, b₄⟩ := w036615.w528022 (E := w) (E' := fun ω => e ω + w ω) g₂.is g₂.w405995
  exact ⟨⟨B₁, b₁, by rw [s.w076362.2.2, b₂.top, w953222, w654201]⟩, B₃, b₃, by
    rw [s'.w076362.2.2, b₄.top, w953222, w654201]⟩

omit [W.IsDense] in
theorem w362617 (he : v893965 I e) (hw : v893965 J w) (hd : Disjoint I J) :
    w964890 (I ∪ J) (w654201 W (I ∪ J) e w) := by
  have g := he.v908891 hw hd
  have f : w704569 (fun ω => e ω + w ω) (v908891 e w) := w733382 (v908891 e w) fun x => x.1 + x.2
  refine (w070183 _).1.box _ (g.w658189 ((w866599 (g.w405995.1.w966344 f)).mono f)) _ ?_
  rw [← w953222]
  exact w078698.1 (w036615.w208856 _).2

theorem w345695.swap (h : w345695 θ M P) (he : v893965 I e) (hw : v893965 J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • w654201 W (I ∪ J) e w = M w ⊞₂ θ • w654201 W (I ∪ J) e w := by
  have g := he.v908891 hw hd
  have f : w704569 (fun ω => e ω + w ω) (v908891 e w) := w733382 (v908891 e w) fun x => x.1 + x.2
  have u := w250976.1 (w879404 g.w405995 (f := fun x => (-x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : x.2 = y.2 := neg_injective h₁
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁) :
    w369767 (v908891 (fun ω => -w ω) fun ω => e ω + w ω))
  have w109547 := w548543 h.w830720.eqv h.le u.1 u.2.2 id
  have on := w576648 g.is ((w866599 (W := W) u.2.1.1).mono f)
  simp only [id, neg_add_cancel_comm_assoc] at w109547
  rw [w654201, ← w953222, w099452 (w576648 g.is ((h.w830720.eqv.v062926 he.w405995).mono (w918754 e w))) on,
    w099452 (w576648 g.is ((h.w830720.eqv.v062926 hw.w405995).mono (w240671 e w))) on, ← h.neg w hw.w405995, ← w109547]

theorem w345695.w224517 (h : w345695 θ M P) (hw : w369767 w) {B : w036615} (hB : B.Is w) :
    (M w ⊞₂ θ • B.v480196 W) ⊞₂ P w = 0 ∧ w521195 (M w ⊞₂ θ • B.v480196 W) ∧ B.w662836 (M w ⊞₂ θ • B.v480196 W) := by
  have w580566 := w576648 hB (h.w830720.eqv.v062926 hw)
  have w289015 := w576648 hB (h.w716020.eqv.v062926 hw)
  refine ⟨?_, (w524001 B.w224517 ⟨B.w252960.1, B.w208856.1.w590214⟩ ⟨B.w252960.2, B.w208856.2.w590214⟩ (h.w830720.w252960 w hw)
    (w036615.w626181 w580566) θ).2, (w607628 B).1.box _ w580566 _ ((w607628 B).1.smul θ _ B.w208856.2)⟩
  rw [w661912, ← w903466.w478944.v084743 (w586972 (v431133 B) θ) ((w044284 w289015).symm.v391426 θ)
    ((w044284 w580566).symm.v391426 θ), h.sum w hw, ← hB.top]
  exact w586972 B.w224517 θ

theorem w345695.w775305 (h : w345695 θ M P) (he : v893965 I e) (hw : v893965 J w) (hw' : v893965 J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (w513829 : Disjoint J J') :
    w530770 (M e ⊞₂ θ • w654201 W (I ∪ J') e w') (M e ⊞₂ θ • w654201 W (I ∪ J) e w) = 0 ∧
      w530770 (M e ⊞₂ θ • w654201 W (I ∪ J') e w') (P w) = 0 := by
  have d₃ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', w513829⟩
  have w431198 : Disjoint (I ∪ J') J := Finset.disjoint_union_left.2 ⟨hd, w513829.symm⟩
  constructor
  · let x : w131897 → Γ := fun ω => e ω + w ω + w' ω
    have g : v893965 (I ∪ J ∪ J') (v908891 w (v908891 w' x)) := ((he.v908891 hw hd).v908891 hw' d₃).v754893
      (f := fun y => (y.1.2, y.2, y.1.1 + y.1.2 + y.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun y => ((y.2.2 - y.2.1 - y.1, y.1), y.2.1), fun y => by simp, fun y => by simp⟩)
    obtain ⟨w585824, w093729, w507647⟩ := w250976.1 g.w405995
    obtain ⟨B₁, B₂, s, b₁, b₂⟩ := w036615.w528022 g.is g.w405995
    obtain ⟨B₃, B₄, s', b₃, b₄⟩ := w036615.w528022 b₂ w093729
    have w665339 := w918754 w (v908891 w' x)
    have fw' : w704569 w' (v908891 w (v908891 w' x)) := w733382 (v908891 w (v908891 w' x)) fun y => y.2.1
    have fx : w704569 x (v908891 w (v908891 w' x)) := w733382 (v908891 w (v908891 w' x)) fun y => y.2.2
    have w499190 : ∀ {J J' : Finset v642603} {w w' : w131897 → Γ}, v893965 J w → v893965 J' w' → Disjoint I J → Disjoint (I ∪ J) J' →
        w654201 W (I ∪ J) e w = w851296 W (v908891 (fun ω => e ω + w ω + w' ω) w') ⊞₂ w457746 W (I ∪ J ∪ J') := by
      intro J J' w w' hw hw' hd d₃
      have g := (he.v908891 hw hd).v908891 hw' d₃
      have f : w704569 (fun ω => e ω + w ω) (v908891 e w) := w733382 (v908891 e w) fun x => x.1 + x.2
      rw [w654201, hw'.w841144 d₃, ← w953222, w952442 (((he.v908891 hw hd).v255836 hw' d₃).mono f fun _ _ e => e)
        (w053417 g.is fun a b e => f a b (w918754 _ _ a b e)) (w053417 g.is (w240671 _ _))]
      congr 1
      refine w715882 (fun a b h => ?_) fun a b h => ?_ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      · exact Prod.ext (add_right_cancel (h₁.trans (congrArg _ h₂.symm))) h₂
      · exact Prod.ext (congrArg₂ (· + ·) h₁ h₂) h₂
    have n₁ : B₁.v480196 W = w654201 W (I ∪ J) e w := by
      rw [s.w076362.2.2, b₂.top, w953222, w499190 hw hw' hd d₃]
      congr 1
      exact w715882 (w733382 _ Prod.swap) (w733382 _ Prod.swap)
    have n₃ : B₃.v480196 W = w654201 W (I ∪ J') e w' := by
      rw [s'.w076362.2.2, b₄.top, s.symm.w076362.2.2, b₁.top,
        w952442 (w507647.symm.mono (w240671 w' x) fun _ _ e => e) (w053417 g.is fx) (w053417 g.is w665339),
        w499190 hw' hw hd' w431198, w953222, Finset.union_right_comm]
      simp only [x, add_right_comm]
    rw [h.swap he hw hd, h.swap he hw' hd', ← n₁, ← n₃, w044525]
    exact w887121 (h.w224517 w585824 b₁).2.1 (h.w224517 w585824 b₁).2.2 (s.w334061 (s'.on (h.w224517 hw'.w405995 b₃).2.2))
  · rw [w044525]
    exact w450247 w431198.symm (h.w716020.w252960 w hw.w405995) (hw.w658189 (h.w716020.eqv.v062926 hw.w405995))
      ((w070183 _).1.box _ ((he.w658189 (h.w830720.eqv.v062926 he.w405995)).mono Finset.subset_union_left) _
        ((w070183 _).1.smul θ _ (w362617 he hw' hd')))

theorem w345695.w199037 (h : w345695 θ M P) (he : v893965 I e) {J : ℕ → Finset v642603} {w : ℕ → w131897 → Γ}
    (hw : ∀ i, v893965 (J i) (w i)) (hd : ∀ i, Disjoint I (J i)) (w513829 : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : v050344 e ξ) (hip : θ * w530770 ξ (w851296 W e) ≤ w530770 ξ (M e)) (n : ℕ) :
    w225675 (w199037 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • w654201 W (I ∪ J i) e (w i)) n) ^ 2 ≤ w225675 ξ ^ 2 + w225675 (P e) ^ 2 / (n + 1) ∧
      dist (w199037 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • w654201 W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤ w225675 (P e) ^ 2 / (n + 1) := by
  have par : ∀ i {y : W.M.F}, v050344 e y → w903466.w478944 (w654201 W (I ∪ J i) e (w i)) (w851296 W e) y ∧
      w654201 W (I ∪ J i) e (w i) ⊞₂ w851296 W e = 0 := fun i y hy => by
    obtain ⟨B, hB, n⟩ := (w012118 (W := W) he (hw i) (hd i)).1
    rw [← n, ← hB.top]
    exact ⟨(w044284 (w576648 hB hy)).symm, v431133 B⟩
  have w224517 : ∀ i, (M e ⊞₂ θ • w654201 W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, n⟩ := (w012118 (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← n]
    exact (h.w224517 (hw i).w405995 hB).1
  have assoc : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • w654201 W (I ∪ J i) e (w i) = ξ ⊞₂ (M e ⊞₂ θ • w654201 W (I ∪ J i) e (w i)) :=
    fun i => w903466.w478944.v084743 (w586972 (par i hξ).2 θ) ((par i hξ).1.v391426 θ)
      ((par i (h.w830720.eqv.v062926 he.w405995)).1.v391426 θ)
  simp only [assoc]
  refine w745482 w224517 (fun i => ?_) (fun i i' hi => h.w775305 he (hw i) (hw i') (hd i) (hd i') (w513829 i i' hi.symm))
    (fun i => ?_) n
  · have h₁ : w530770 ξ (P (w i)) = 0 := by
      rw [w044525]
      exact w145035 ((hw i).v255836 he (hd i).symm) (h.w716020.w252960 _ (hw i).w405995) (h.w716020.eqv.v062926 (hw i).w405995) hξ
    have h₂ := w677269 (w224517 i) ξ
    have h₃ := w828581 ξ (M e) (θ • w654201 W (I ∪ J i) e (w i))
    have h₄ : _ + _ = _ := (par i hξ).1
    rw [w659468] at h₃
    exact ⟨le_antisymm (by linarith) (by nlinarith), h₁⟩
  · obtain ⟨g, hg⟩ := conj' he.w405995.1 (hw i).w405995.1 fun c => (he.w405995.2 c).trans ((hw i).w405995.2 c).symm
    rw [← (w098175 (w224517 i)).1, ← hg, ← h.w716020.eqv g e he.w405995, ← w206583, w446982, w206583]

end w357961.w080701.w352282
