module
public import P.M44762
import P.M92599
import P.M01645
import P.M62551
import P.M88747
import P.M68071
import P.M61418
import P.M74183
import P.M25480
import P.M14974
import P.M79006
import P.M17602
import P.M10674
import P.M26108

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (w886607 : w357961.w560388.w911996 D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w954852 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (θ : ℝ≥0) : w849085 n fun i μ => min (a i μ) θ := by
  refine ⟨fun m => (ha.1 m).min measurable_const, ⟨θ, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right θ (ha.2.2.1 m μ), fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem w743047 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (θ : ℝ≥0) : w849085 n fun i μ => a i μ - θ := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => (ha.1 m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (ha.2.2.1 m μ) θ, fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem w612804 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (x x' y : X) :
    dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using w933315 x y x' y

theorem w968021 {J J' : Finset v642603} (hd : Disjoint J J') {z : W.M.F} (hz : w964890 J' z) :
    w560912.w746031 (w851296 W (w886509 J)) (w457746 W J) z := by
  have htop : w964890 J (w851296 W (w886509 J)) := v050344.w658189 (w866599 (w063112.w977788 J)) (w063112.w866709 J)
  have hneg : w521195 (w457746 W J) := w090610 (w497121 J)
  refine ((w616543 J).w584887 z).2 ?_
  rw [w044525 z, w044525 z, w450247 hd (w386961 (w063112.w977788 J)) htop hz, w450247 hd hneg (w114564.w732726 J) hz]
  simp

theorem w404089 {I I' : Finset v642603} (hd : Disjoint I I') {x y : W.M.F} (hx : w964890 I x)
    (hy : w964890 I' y) (θ T : ℝ≥0) :
    (((x ⊞₂ T • w851296 W (w886509 I)) ⊞₂ (y ⊞₂ θ • w851296 W (w886509 I'))) ⊞₂ T • w457746 W I) ⊞₂ θ • w457746 W I' = x ⊞₂ y := by
  have w578022 : w964890 I' (w851296 W (w886509 I')) := v050344.w658189 (w866599 (w063112.w977788 I')) (w063112.w866709 I')
  have hu : w964890 I' (y ⊞₂ θ • w851296 W (w886509 I')) :=
    (w070183 I').1.box _ hy _ ((w070183 I').1.smul θ _ w578022)
  have ho := (w616543 (W := W) I).smul T
  have ho' := (w616543 (W := W) I').smul θ
  have w349351 : w560912.w746031 (T • w851296 W (w886509 I)) (T • w457746 W I) x := (w616543 I).w305559 (w964890.w990904 hx) T
  have w450018 : w560912.w746031 (T • w851296 W (w886509 I)) (T • w457746 W I) (y ⊞₂ θ • w851296 W (w886509 I')) :=
    (w616543 I).w305559 (w968021 hd hu) T
  have w766698 : w560912.w746031 (θ • w851296 W (w886509 I')) (θ • w457746 W I') x :=
    (w616543 I').w305559 (w968021 hd.symm hx) θ
  have ky' : w560912.w746031 (θ • w851296 W (w886509 I')) (θ • w457746 W I') y := (w616543 I').w305559 (w964890.w990904 hy) θ
  have h1 : (x ⊞₂ T • w851296 W (w886509 I)) ⊞₂ (y ⊞₂ θ • w851296 W (w886509 I')) =
      (x ⊞₂ (y ⊞₂ θ • w851296 W (w886509 I'))) ⊞₂ T • w851296 W (w886509 I) := by
    rw [w661912 (x ⊞₂ _) _, ← ho.w184614 w450018 w349351, w661912 _ x]
  rw [h1, ho.w527326 (ho.w867545 w349351 w450018), ← ho'.w184614 w766698 ky', ho'.w527326 (ho'.w867545 w766698 ky')]


theorem w368987 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ w357961.w560388.v383305 p, A α 0 μ ≤ T) {Θ w223361 : Type} [Fintype Θ] [Fintype w223361]
    {F F' : w131897 → σ → ZMod (p ^ n)} {Q : w131897 → Θ} {Q' : w131897 → w223361} (hU : w369767 (v908891 (v908891 F Q) (v908891 F' Q'))) :
    (Cone.v896483 w886607 n A (fun o => F o + F' o) ⊞₂ θ • w851296 W (v908891 F' Q')) ⊞₂ T • w851296 W (v908891 F Q) =
      (Cone.v896483 w886607 n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • w851296 W (v908891 F Q)) ⊞₂
        (Cone.v896483 w886607 n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • w851296 W (v908891 F' Q')) := by
  have w133356 : w369767 (v908891 F Q) := hU.v206528
  have w329375 : w369767 (v908891 F' Q') := hU.snd
  have hF : w369767 F := w133356.v206528
  have hF' : w369767 F' := w329375.v206528
  have hQ : w369767 Q := w133356.snd
  have hQ' : w369767 Q' := w329375.snd
  have hP : w369767 (v908891 (v908891 F F') (v908891 Q Q')) := by
    have := w063112.w523873 hU (Equiv.prodProdProdComm _ _ _ _)
    exact this
  have w528654 : w369767 (v908891 F F') := hP.v206528
  have w061138 : Indep Q (v908891 (v908891 F F') Q') := by
    have := w063112.w523873 hU
      { toFun := fun x => (x.1.2, ((x.1.1, x.2.1), x.2.2))
        invFun := fun y => ((y.2.1.1, y.1), (y.2.1.2, y.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact w369767.v255836 this
  have w629535 : Indep Q' (v908891 F F') := by
    have := w063112.w523873 hU
      { toFun := fun x => (x.2.2, ((x.1.1, x.2.1), x.1.2))
        invFun := fun y => ((y.2.1.1, y.2.2), (y.2.1.2, y.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h3 : Indep Q' (v908891 (v908891 F F') Q) := w369767.v255836 this
    exact h3.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have w095033 : w704569 F (v908891 F F') := fun _ _ h => congrArg Prod.fst h
  have w742679 : w704569 F' (v908891 F F') := fun _ _ h => congrArg Prod.snd h
  have w488672 : w704569 (v908891 F F') (v908891 (v908891 F F') Q') := fun _ _ h => congrArg Prod.fst h
  have w584041 : w704569 Q' (v908891 (v908891 F F') Q') := fun _ _ h => congrArg Prod.snd h
  have hsum : w704569 (fun o => F o + F' o) (v908891 F F') := fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    simp only [h.1, h.2]
  rw [(w878789 (w369767.v255836 w133356)).1, (w878789 (w369767.v255836 w329375)).1, w658576, w658576]
  have w845713 : ∀ α, w849085 n (fun i μ => min (A α i μ) θ) := fun α => w954852 (hA α) θ
  have w372289 : ∀ α, w849085 n (fun i μ => A α i μ - θ) := fun α => w743047 (hA α) θ
  have w633877 := Cone.w441696 w886607 hA hT w528654 (θ := θ)
  set m := Cone.v896483 w886607 n A (fun o => F o + F' o) with hm
  set c := Cone.v896483 w886607 n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.v896483 w886607 n (fun α i μ => A α i μ - θ) F' with hl
  have w357546 : v050344 (v908891 F F') m := (Cone.w320221 w886607 hA (w849039.w082672 w528654)).mono hsum
  have w249014 : v050344 (v908891 F F') c := (Cone.w320221 w886607 w845713 hF).mono w095033
  have fl : v050344 (v908891 F F') l := (Cone.w320221 w886607 w372289 hF').mono w742679
  have w140031 : v050344 (v908891 F F') (T • w851296 W F) := (w181844.w979112 (w866599 hF.1) T).mono w095033
  have w845464 : v050344 (v908891 F F') (θ • w851296 W F') := (w181844.w979112 (w866599 hF'.1) θ).mono w742679
  have w173738 : w521195 (T • w851296 W Q) := (w386961 hQ.1).smul T
  have nb : w521195 (θ • w851296 W Q') := (w386961 hQ'.1).smul θ
  have fa : v050344 Q (T • w851296 W Q) := w181844.w979112 (w866599 hQ.1) T
  have fb : v050344 Q' (θ • w851296 W Q') := w181844.w979112 (w866599 hQ'.1) θ
  have up : ∀ {x : W.M.F}, v050344 (v908891 F F') x → v050344 (v908891 (v908891 F F') Q') x := fun h => h.mono w488672
  have w363997 : v050344 (v908891 (v908891 F F') Q') (θ • w851296 W Q') := fb.mono w584041
  have L1 : m ⊞₂ (θ • w851296 W F' ⊞₂ θ • w851296 W Q') = θ • w851296 W Q' ⊞₂ (m ⊞₂ θ • w851296 W F') := by
    rw [w661912 (θ • w851296 W F') (θ • w851296 W Q')]
    exact (w181844.w867783 w629535 nb fb w357546 w845464).symm
  have L2 : (θ • w851296 W Q' ⊞₂ (m ⊞₂ θ • w851296 W F')) ⊞₂ (T • w851296 W F ⊞₂ T • w851296 W Q) =
      T • w851296 W Q ⊞₂ ((θ • w851296 W Q' ⊞₂ (m ⊞₂ θ • w851296 W F')) ⊞₂ T • w851296 W F) := by
    rw [w661912 (T • w851296 W F) (T • w851296 W Q)]
    exact (w181844.w867783 w061138 w173738 fa
      (w181844.w005887 w363997 (up (w181844.w005887 w357546 w845464))) (up w140031)).symm
  have w556393 : (θ • w851296 W Q' ⊞₂ (m ⊞₂ θ • w851296 W F')) ⊞₂ T • w851296 W F =
      θ • w851296 W Q' ⊞₂ ((m ⊞₂ θ • w851296 W F') ⊞₂ T • w851296 W F) :=
    ((w408906 w629535 nb fb (w181844.w005887 w357546 w845464) w140031).2).symm
  have w588463 : c ⊞₂ (T • w851296 W F ⊞₂ T • w851296 W Q) = T • w851296 W Q ⊞₂ (c ⊞₂ T • w851296 W F) := by
    rw [w661912 (T • w851296 W F) (T • w851296 W Q)]
    exact (w181844.w867783 w061138 w173738 fa (up w249014) (up w140031)).symm
  have w678882 : l ⊞₂ (θ • w851296 W F' ⊞₂ θ • w851296 W Q') = θ • w851296 W Q' ⊞₂ (l ⊞₂ θ • w851296 W F') := by
    rw [w661912 (θ • w851296 W F') (θ • w851296 W Q')]
    exact (w181844.w867783 w629535 nb fb fl w845464).symm
  have w355143 : (T • w851296 W Q ⊞₂ (c ⊞₂ T • w851296 W F)) ⊞₂ (θ • w851296 W Q' ⊞₂ (l ⊞₂ θ • w851296 W F')) =
      T • w851296 W Q ⊞₂ ((c ⊞₂ T • w851296 W F) ⊞₂ (θ • w851296 W Q' ⊞₂ (l ⊞₂ θ • w851296 W F'))) :=
    ((w408906 w061138 w173738 fa (up (w181844.w005887 w249014 w140031))
      (w181844.w005887 w363997 (up (w181844.w005887 fl w845464)))).2).symm
  have w886707 : (c ⊞₂ T • w851296 W F) ⊞₂ (θ • w851296 W Q' ⊞₂ (l ⊞₂ θ • w851296 W F')) =
      θ • w851296 W Q' ⊞₂ ((c ⊞₂ T • w851296 W F) ⊞₂ (l ⊞₂ θ • w851296 W F')) :=
    (w181844.w867783 w629535 nb fb (w181844.w005887 w249014 w140031) (w181844.w005887 fl w845464)).symm
  rw [L1, L2, w556393, w588463, w678882, w355143, w886707, w633877]


theorem w368971 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ w357961.w560388.v383305 p, A α 0 μ ≤ T) {I I' : Finset v642603} (hd : Disjoint I I') {Γ Γ' : Type}
    {Z : w131897 → Γ} {X' : w131897 → Γ'} (w512847 : w704569 Z (w886509 I)) (hZ' : w704569 (w886509 I) Z) (hX : w704569 X' (w886509 I'))
    (hX' : w704569 (w886509 I') X') {Θ w223361 : Type} [Fintype Θ] [Fintype w223361] {F F' : w131897 → σ → ZMod (p ^ n)}
    {Q : w131897 → Θ} {Q' : w131897 → w223361} (hU : w369767 (v908891 (v908891 F Q) (v908891 F' Q'))) {η₁ η₂ : ℝ}
    (h₁ : dist (w851296 W Z) (w851296 W (v908891 F Q)) ≤ η₁) (h₁' : dist (w851296 W X') (w851296 W (v908891 F' Q')) ≤ η₁)
    (h₂ : dist (Cone.v896483 w886607 n (fun α i μ => min (A α i μ) θ) F)
      (w831599 Z (Cone.v896483 w886607 n (fun α i μ => min (A α i μ) θ) F)) ≤ η₂)
    (h₂' : dist (Cone.v896483 w886607 n (fun α i μ => A α i μ - θ) F')
      (w831599 X' (Cone.v896483 w886607 n (fun α i μ => A α i μ - θ) F')) ≤ η₂) :
    dist ((((Cone.v896483 w886607 n A (fun o => F o + F' o) ⊞₂ θ • w851296 W X') ⊞₂ T • w851296 W Z) ⊞₂ T • w457746 W I) ⊞₂
        θ • w457746 W I')
      (Cone.v896483 w886607 n (fun α i μ => min (A α i μ) θ) F ⊞₂ Cone.v896483 w886607 n (fun α i μ => A α i μ - θ) F') ≤
      (2 * θ + 2 * T) * η₁ + 4 * η₂ := by
  have w633877 := w368987 w886607 hA hT hU (θ := θ)
  set m := Cone.v896483 w886607 n A (fun o => F o + F' o) with hm
  set c := Cone.v896483 w886607 n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.v896483 w886607 n (fun α i μ => A α i μ - θ) F' with hl
  have w179284 : w851296 W Z = w851296 W (w886509 I) := w715882 w512847 hZ'
  have w636690 : w851296 W X' = w851296 W (w886509 I') := w715882 hX hX'
  have hpc : w964890 I (w831599 Z c) :=
    v050344.w658189 (w849039.w348128 Z c) (w046331.w601567 w512847 (w063112.w866709 I))
  have w618899 : w964890 I' (w831599 X' l) :=
    v050344.w658189 (w849039.w348128 X' l) (w046331.w601567 hX (w063112.w866709 I'))
  have w651705 := w404089 hd hpc w618899 θ T
  rw [← w179284, ← w636690] at w651705
  have hθ : (0 : ℝ) ≤ θ := θ.2
  have w404670 : (0 : ℝ) ≤ T := T.2
  have d1 : dist ((((m ⊞₂ θ • w851296 W X') ⊞₂ T • w851296 W Z) ⊞₂ T • w457746 W I) ⊞₂ θ • w457746 W I')
      ((((m ⊞₂ θ • w851296 W (v908891 F' Q')) ⊞₂ T • w851296 W (v908891 F Q)) ⊞₂ T • w457746 W I) ⊞₂ θ • w457746 W I') ≤
      θ * η₁ + T * η₁ := by
    refine (w612804 _ _ _).trans ((w612804 _ _ _).trans ((w933315 _ _ _ _).trans ?_))
    refine add_le_add ((w933315 _ _ _ _).trans ?_) ?_
    · rw [dist_self, zero_add, w903466.v039638]
      exact mul_le_mul_of_nonneg_left h₁' hθ
    · rw [w903466.v039638]
      exact mul_le_mul_of_nonneg_left h₁ w404670
  have d2 : dist ((((c ⊞₂ T • w851296 W (v908891 F Q)) ⊞₂ (l ⊞₂ θ • w851296 W (v908891 F' Q'))) ⊞₂ T • w457746 W I) ⊞₂ θ • w457746 W I')
      ((((c ⊞₂ T • w851296 W Z) ⊞₂ (l ⊞₂ θ • w851296 W X')) ⊞₂ T • w457746 W I) ⊞₂ θ • w457746 W I') ≤
      T * η₁ + θ * η₁ := by
    refine (w612804 _ _ _).trans ((w612804 _ _ _).trans ((w933315 _ _ _ _).trans ?_))
    refine add_le_add ((w933315 _ _ _ _).trans ?_) ((w933315 _ _ _ _).trans ?_)
    · rw [dist_self, zero_add, w903466.v039638, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁ w404670
    · rw [dist_self, zero_add, w903466.v039638, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁' hθ
  have d3 : dist ((((c ⊞₂ T • w851296 W Z) ⊞₂ (l ⊞₂ θ • w851296 W X')) ⊞₂ T • w457746 W I) ⊞₂ θ • w457746 W I')
      ((((w831599 Z c ⊞₂ T • w851296 W Z) ⊞₂ (w831599 X' l ⊞₂ θ • w851296 W X')) ⊞₂ T • w457746 W I) ⊞₂ θ • w457746 W I') ≤
      η₂ + η₂ := by
    refine (w612804 _ _ _).trans ((w612804 _ _ _).trans ((w933315 _ _ _ _).trans ?_))
    exact add_le_add ((w612804 _ _ _).trans h₂) ((w612804 _ _ _).trans h₂')
  have w485701 : dist (w831599 Z c ⊞₂ w831599 X' l) (c ⊞₂ l) ≤ η₂ + η₂ := by
    refine (w933315 _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]; exact h₂
    · rw [dist_comm]; exact h₂'
  rw [w633877] at d1
  rw [w651705] at d3
  have key := (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add d1 d2) ((dist_triangle _ _ _).trans (add_le_add d3 w485701)))
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

end w883580
