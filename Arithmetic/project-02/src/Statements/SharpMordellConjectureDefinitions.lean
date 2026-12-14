import Statements.SharpMordellConjecture
import P.M68378
import P.M12372
import P.M08516

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace w888971

theorem w685450 :
    @_root_.SharpMordellConjecture.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.w439130.V.w618655.w126701 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight = @_root_.w439130.w705092.w266979 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc = @_root_.w439130.w705092.w374000 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HeightLe = @_root_.w439130.w705092.w493557 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPluriform = @_root_.w439130.w705092.w183589 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsIntegralForm = @_root_.w439130.w705092.w947869 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HasUnitMass = @_root_.w439130.w705092.w681354 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.FormsLe = @_root_.w439130.w705092.w630947 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.extend = @_root_.w439130.w705092.v973109 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.regularOff = @_root_.w439130.w705092.w801563 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDivisorDisc = @_root_.w439130.w705092.w206849 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightLe = @_root_.w439130.w705092.w148381 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPolarForm = @_root_.w439130.w705092.w939771 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PolarFormsLe = @_root_.w439130.w705092.w375980 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.SamePoints = @_root_.w439130.w705092.w262729 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.formsOn = @_root_.w439130.w285463.w334086 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.constants = @_root_.w439130.w285463.v996365 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.localRing = @_root_.w439130.w285463.w461946 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.VanishesAt = @_root_.w439130.w285463.w593040 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.bound = @_root_.w439130.w285463.bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.power = @_root_.w439130.w285463.v440608 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.pluriformsOn = @_root_.w439130.w285463.w108540 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsLogarithmic = @_root_.w439130.w285463.w931088 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HasValue = @_root_.w439130.w285463.w271602 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.jacobianWith = @_root_.w439130.w285463.w094155 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsDualising = @_root_.w439130.w285463.w251316 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodal = @_root_.w439130.w285463.w300133 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsUnitAt = @_root_.w439130.w285463.w784698 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Value = @_root_.w439130.w285463.v230335 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsFrame = @_root_.w439130.w285463.w012146 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsImage = @_root_.w439130.w285463.v720516 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPresentation = @_root_.w439130.w285463.v381033 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Base = @_root_.w439130.w285463.Base ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodalChart = @_root_.w439130.w285463.w290935 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsAmple = @_root_.w439130.w285463.w440953 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.primeSum = @_root_.w439130.w705092.w563039 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPointedCurve = @_root_.w439130.w705092.w742906 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.GoodReduction = @_root_.w439130.w705092.w060234 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsMarkedDisc = @_root_.w439130.w705092.w405005 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedReduction = @_root_.w439130.w705092.w188439 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightLe = @_root_.w439130.w705092.w061031 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorReduction = @_root_.w439130.w705092.w486990 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w937818 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound = @_root_.w439130.w705092.w906611 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound _root_.w439130.w705092.w906611
  rw [w685450.1]

theorem w486962 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightAt = @_root_.w439130.w705092.w803467 := rfl

theorem w874719 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal = @_root_.w439130.w705092.w589158 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal _root_.w439130.w705092.w589158
  rw [w937818, w486962]

theorem w287323 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightAt = @_root_.w439130.w705092.w820005 := rfl

theorem w394393 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightAt = @_root_.w439130.w705092.w905256 := rfl

theorem w503772 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith = @_root_.w439130.w705092.w265161 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith _root_.w439130.w705092.w265161
  rw [w287323, w394393]

theorem w957390 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal = @_root_.w439130.w705092.w106655 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal _root_.w439130.w705092.w106655
  rw [w937818, w503772]

abbrev w479329 {F : Type} [Field F] (C : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F) : _root_.w439130.w285463 F :=
  @_root_.w439130.w285463.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev w804694 {F : Type} [Field F] (C : _root_.w439130.w285463 F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev w050390 {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) : _root_.w439130.w285463.Pair F :=
  @_root_.w439130.w285463.Pair.mk F _ (w479329 P.C) P.x P.Δ P.closed P.off

abbrev w258928 {F : Type} [Field F] (P : _root_.w439130.w285463.Pair F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.mk F _ (w804694 P.C) P.x P.Δ P.closed P.off

abbrev w638122 {F : Type} [Field F] {P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.Split E n) : (w050390 P).v265048 E n :=
  @_root_.w439130.w285463.Pair.v265048.mk F _ (w050390 P) E _ _ n (w479329 σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev w455887 {F : Type} [Field F] {P : _root_.w439130.w285463.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.v265048 E n) : (w258928 P).Split E n :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.Split.mk F _ (w258928 P) E _ _ n (w804694 σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev w297093 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily) : _root_.w439130.w285463.w919280 :=
  @_root_.w439130.w285463.w919280.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.properBase Φ.connected Φ.θ Φ.ne Φ.c
    Φ.chart

abbrev w171199 (Φ : _root_.w439130.w285463.w919280) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.w442472 Φ.connected Φ.θ Φ.ne Φ.c
    Φ.w667821

abbrev w171133 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) : _root_.w439130.w285463.w945100 :=
  @_root_.w439130.w285463.w945100.mk (w297093 Φ.toNodalFamily) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.equation

abbrev w519904 (Φ : _root_.w439130.w285463.w945100) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily.mk (w171199 Φ.tow919280) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.w399135

abbrev w811971 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily) : _root_.w439130.w285463.w903946 :=
  @_root_.w439130.w285463.w903946.mk (w171133 Φ.toPointedFamily) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos Φ.presentation

abbrev w797216 (Φ : _root_.w439130.w285463.w903946) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily.mk (w519904 Φ.tow945100) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.w649625 Φ.pos Φ.presentation

abbrev w791031 (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) : _root_.w439130.w285463.w769627 :=
  fun F w674330 w399631 P => @h F w674330 w399631 (w258928 P)

abbrev w966344 (h : _root_.w439130.w285463.w769627) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction :=
  fun F w674330 w399631 P => @h F w674330 w399631 (w050390 P)

theorem w797334 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) (w : ℝ)
    (H : Φ.HasHeight s r k n P w) : (w171133 Φ).w749004 s r k n (w050390 P) w := by
  obtain ⟨E, w630743, w367541, w030712, σ, w433116⟩ := H
  exact ⟨E, w630743, w367541, w030712, w638122 σ, w433116⟩

theorem w060669 (Φ : _root_.w439130.w285463.w945100) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.w439130.w285463.Pair F) (w : ℝ)
    (H : Φ.w749004 s r k n P w) : (w519904 Φ).HasHeight s r k n (w258928 P) w := by
  obtain ⟨E, w630743, w367541, w030712, σ, w433116⟩ := H
  exact ⟨E, w630743, w367541, w030712, w455887 σ, w433116⟩

theorem w695714 (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n h) :
    _root_.w439130.w285463.w467316 γ n (w791031 h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (w797216 Φ)
  exact ⟨c, fun F w674330 w399631 P w hg hw =>
    @hc F w674330 w399631 (w258928 P) w hg (w060669 Φ.tow945100 Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem w503010 (γ n : ℕ) (h : _root_.w439130.w285463.w769627) (H : _root_.w439130.w285463.w467316 γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n (w966344 h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (w811971 Φ)
  exact ⟨c, fun F w674330 w399631 P w hg hw =>
    @hc F w674330 w399631 (w050390 P) w hg (w797334 Φ.toPointedFamily Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem w403663 (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n h) :
    _root_.w439130.w285463.w847648 γ n (w791031 h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨w171133 Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (w804694 C) x y, hk, hp, ?_⟩
  intro F w674330 w399631 P hg hd
  obtain ⟨w, ⟨E, w630743, w367541, w030712, σ, w433116⟩, hc⟩ := @hw F w674330 w399631 (w258928 P) hg hd
  exact ⟨w, ⟨E, w630743, w367541, w030712, w638122 σ, w433116⟩, hc⟩

theorem w383697 (γ n : ℕ) (h : _root_.w439130.w285463.w769627) (H : _root_.w439130.w285463.w847648 γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n (w966344 h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨w519904 Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (w479329 C) x y, hk, hp, ?_⟩
  intro F w674330 w399631 P hg hd
  obtain ⟨w, ⟨E, w630743, w367541, w030712, σ, w433116⟩, hc⟩ := @hw F w674330 w399631 (w050390 P) hg hd
  exact ⟨w, ⟨E, w630743, w367541, w030712, w455887 σ, w433116⟩, hc⟩

theorem w358939 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists) : _root_.w439130.w285463.w738975 := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨w791031 h, w695714 γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (w966344 h')).1 (w503010 γ n h' H')
    exact ⟨c, fun F w674330 w399631 P hg hd => @hc F w674330 w399631 (w258928 P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact w695714 γ n (w966344 h') ((hu (w966344 h')).2 ⟨c, fun F w674330 w399631 P hg hd => @hc F w674330 w399631 (w050390 P) hg hd⟩)

theorem w681895 (H : _root_.w439130.w285463.w738975) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨w966344 h, w503010 γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (w791031 h')).1 (w695714 γ n h' H')
    exact ⟨c, fun F w674330 w399631 P hg hd => @hc F w674330 w399631 (w050390 P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact w503010 γ n (w791031 h') ((hu (w791031 h')).2 ⟨c, fun F w674330 w399631 P hg hd => @hc F w674330 w399631 (w258928 P) hg hd⟩)

theorem w120441 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll) : _root_.w439130.w285463.w083630 := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (w966344 h) (w503010 γ n h hh)
  exact ⟨C, fun F w674330 w399631 hr P hg hd => @hC F w674330 w399631 hr (w258928 P) hg hd⟩

theorem w617703 (H : _root_.w439130.w285463.w083630) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (w791031 h) (w695714 γ n h hh)
  exact ⟨C, fun F w674330 w399631 hr P hg hd => @hC F w674330 w399631 hr (w050390 P) hg hd⟩

theorem w460876 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad) : _root_.w439130.w285463.w679749 :=
  fun F w674330 w399631 P => @H F w674330 w399631 (w258928 P)

theorem w723970 (H : _root_.w439130.w285463.w679749) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad :=
  fun F w674330 w399631 P => @H F w674330 w399631 (w050390 P)

theorem w641892 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete) : _root_.w439130.w285463.v875870 := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => w811971 (Φ i), fun F w674330 w399631 P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F w674330 w399631 (w258928 P) hg hd
  exact ⟨i, w, w797334 (Φ i).toPointedFamily (Φ i).s (Φ i).r (Φ i).k m (w258928 P) w hw⟩

theorem w695331 (H : _root_.w439130.w285463.v875870) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => w797216 (Φ i), fun F w674330 w399631 P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F w674330 w399631 (w050390 P) hg hd
  exact ⟨i, w, w060669 (Φ i).tow945100 (Φ i).s (Φ i).r (Φ i).k m (w050390 P) w hw⟩

theorem w937362 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable) : _root_.w439130.w285463.v497744 := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (w797216 Φ) (w797216 Ψ) g m h
  exact ⟨c, fun F w674330 w399631 P w w' hg hw hw' => @hc F w674330 w399631 (w258928 P) w w' hg
    (w060669 Φ.tow945100 Φ.s Φ.r Φ.k m P w hw) (w060669 Ψ.tow945100 Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem w339008 (H : _root_.w439130.w285463.v497744) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (w811971 Φ) (w811971 Ψ) g m h
  exact ⟨c, fun F w674330 w399631 P w w' hg hw hw' => @hc F w674330 w399631 (w050390 P) w w' hg
    (w797334 Φ.toPointedFamily Φ.s Φ.r Φ.k m P w hw) (w797334 Ψ.toPointedFamily Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem w417050 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne) : _root_.w439130.w285463.w513719 := by
  intro γ n h1 h2 h hh
  exact w695714 γ n (w966344 h) (H γ n h1 h2 (w966344 h) (w383697 γ n h hh))

theorem oneOf (H : _root_.w439130.w285463.w513719) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne := by
  intro γ n h1 h2 h hh
  exact w503010 γ n (w791031 h) (H γ n h1 h2 (w791031 h) (w403663 γ n h hh))

theorem w156071 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G) : _root_.w439130.w285463.w304701 G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (w966344 h) (w503010 γ n h hh)
  exact ⟨c, fun s F w674330 w399631 hr hs P hg hd => @hc s F w674330 w399631 hr hs (w258928 P) hg hd⟩

theorem w685887 (G : ℕ → ℕ) (H : _root_.w439130.w285463.w304701 G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (w791031 h) (w695714 γ n h hh)
  exact ⟨c, fun s F w674330 w399631 hr hs P hg hd => @hc s F w674330 w399631 hr hs (w050390 P) hg hd⟩

theorem w719770 {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.w439130.w285463.Pair.w850296 (w050390 P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe P := rfl

theorem w762989 {F : Type} [Field F] [NumberField F] (P : _root_.w439130.w285463.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe (w258928 P) = _root_.w439130.w285463.Pair.w850296 P := rfl

theorem w520442 {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.w439130.w285463.w140487 F (w050390 P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (w719770 P)

theorem valueOf {F : Type} [Field F] [NumberField F] (P : _root_.w439130.w285463.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F (w258928 P) = _root_.w439130.w285463.w140487 F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (w762989 P)

theorem w267978 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi) : _root_.w439130.w285463.w328296 := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := w695714 γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F w674330 w399631 P w hg hw => ?_⟩
  rw [← valueOf P]
  exact @hc F w674330 w399631 P w hg hw

theorem w151734 (H : _root_.w439130.w285463.w328296) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := w503010 γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F w674330 w399631 P w hg hw => ?_⟩
  rw [← w520442 P]
  exact @hc F w674330 w399631 P w hg hw

theorem w027085 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G) : _root_.w439130.w285463.w885285 G := by
  intro s F w674330 w399631 P hr hy hs
  rw [← valueOf P]
  exact @H s F w674330 w399631 (w258928 P) hr hy hs

theorem w083981 (G : ℕ → ℕ) (H : _root_.w439130.w285463.w885285 G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G := by
  intro s F w674330 w399631 P hr hy hs
  rw [← w520442 P]
  exact @H s F w674330 w399631 (w050390 P) hr hy hs

theorem w192348 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil) : _root_.w439130.w285463.w376205 := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (w519904 Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F w674330 w399631 P w hg hw =>
    (congrFun (w762989 P) (w + c)).mp (@hc F w674330 w399631 (w258928 P) w hg (w060669 Φ s r k n P w hw))⟩

theorem w915193 (H : _root_.w439130.w285463.w376205) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (w171133 Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F w674330 w399631 P w hg hw =>
    (congrFun (w719770 P) (w + c)).mp (@hc F w674330 w399631 (w050390 P) w hg (w797334 Φ s r k n P w hw))⟩

theorem w683844 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G) : _root_.w439130.w285463.w025196 G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := w695714 γ n _ hp Φ
    refine ⟨c, fun F w674330 w399631 P w hg hw => ?_⟩
    rw [← valueOf P]
    exact @hc F w674330 w399631 P w hg hw
  · intro r s ε hr hs he F w674330 w399631 hd P hg hn
    rw [← valueOf P]
    exact @hi r s ε hr hs he F w674330 w399631 hd (w258928 P) hg hn

theorem w126405 (G : ℕ → ℕ) (H : _root_.w439130.w285463.w025196 G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := w503010 γ n _ hp Φ
    refine ⟨c, fun F w674330 w399631 P w hg hw => ?_⟩
    rw [← w520442 P]
    exact @hc F w674330 w399631 P w hg hw
  · intro r s ε hr hs he F w674330 w399631 hd P hg hn
    rw [← w520442 P]
    exact @hi r s ε hr hs he F w674330 w399631 hd (w050390 P) hg hn

theorem w523618 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G) : _root_.w439130.w285463.w369725 G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (w966344 h) (w383697 γ n h hh)
  exact ⟨c, fun s F w674330 w399631 hr hs P hg hd => @hc s F w674330 w399631 hr hs (w258928 P) hg hd⟩

theorem w204828 (G : ℕ → ℕ) (H : _root_.w439130.w285463.w369725 G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (w791031 h) (w403663 γ n h hh)
  exact ⟨c, fun s F w674330 w399631 hr hs P hg hd => @hc s F w674330 w399631 hr hs (w050390 P) hg hd⟩

theorem w658500 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs) : _root_.w439130.w285463.w871506 := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (w519904 Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F w674330 w399631 P w hg hw
  obtain ⟨E, w630743, w367541, w030712, σ, w433116⟩ := hw
  exact @hc F w674330 w399631 (w258928 P) w hg ⟨E, w630743, w367541, w030712, w455887 σ, w433116⟩

theorem w691994 (H : _root_.w439130.w285463.w871506) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (w171133 Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F w674330 w399631 P w hg hw
  obtain ⟨E, w630743, w367541, w030712, σ, w433116⟩ := hw
  exact @hc F w674330 w399631 (w050390 P) w hg ⟨E, w630743, w367541, w030712, w638122 σ, w433116⟩

theorem w622605 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell) : _root_.w439130.w285463.w948860 := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (w966344 h) (w383697 γ n h hh)
  exact ⟨C, fun F w674330 w399631 hr P hg hd => @hC F w674330 w399631 hr (w258928 P) hg hd⟩

theorem w535428 (H : _root_.w439130.w285463.w948860) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (w791031 h) (w403663 γ n h hh)
  exact ⟨C, fun F w674330 w399631 hr P hg hd => @hC F w674330 w399631 hr (w050390 P) hg hd⟩

theorem w169998 (g n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n) : _root_.w439130.w285463.w569122 g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (w519904 Φ) ν ν' s r k ha (fun K i C x y => @hf K i (w479329 C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E w674330 w399631 w514551 w532452 w760360 P σ S
  exact @hB F E w674330 w399631 w514551 w532452 w760360 (w258928 P) (w455887 σ) S

theorem w474583 (g n : ℕ) (h : _root_.w439130.w285463.w569122 g n) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (w171133 Φ) ν ν' s r k ha (fun K i C x y => @hf K i (w804694 C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E w674330 w399631 w514551 w532452 w760360 P σ S
  exact @hB F E w674330 w399631 w514551 w532452 w760360 (w050390 P) (w638122 σ) S

theorem w325843 (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties) : _root_.w439130.w285463.w665982 := by
  intro F w674330 w399631 P E w514551 w532452 w760360
  obtain ⟨h1, E', w630743, w367541, w030712, w437510, w908106, ⟨σ⟩⟩ := @h F w674330 w399631 (w258928 P) E w514551 w532452 w760360
  exact ⟨fun n τ => h1 n (w455887 τ), E', w630743, w367541, w030712, w437510, w908106, ⟨w638122 σ⟩⟩

theorem w281089 (h : _root_.w439130.w285463.w665982) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties := by
  intro F w674330 w399631 P E w514551 w532452 w760360
  obtain ⟨h1, E', w630743, w367541, w030712, w437510, w908106, ⟨σ⟩⟩ := @h F w674330 w399631 (w050390 P) E w514551 w532452 w760360
  exact ⟨fun n τ => h1 n (w638122 τ), E', w630743, w367541, w030712, w437510, w908106, ⟨w455887 σ⟩⟩

theorem inverse {F : Type} [Field F] [NumberField F] :
    (∀ P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F, w258928 (w050390 P) = P ∧ (w050390 P).C.w236986 = P.C.genus ∧
      (w050390 P).v838020 = P.degree ∧ (w050390 P).v579723 = P.conductor) ∧
    (∀ P : _root_.w439130.w285463.Pair F, w050390 (w258928 P) = P) ∧
    (∀ Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily, w797216 (w811971 Φ) = Φ) ∧ ∀ Φ : _root_.w439130.w285463.w903946, w811971 (w797216 Φ) = Φ :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem w703992 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.w439130.w285463.w304701 (_root_.w439130.w705092.w906611 24) := by
  rw [w937818]
  exact ⟨w156071 _, w685887 _⟩

theorem w090105 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.w439130.w285463.w885285 (_root_.w439130.w705092.w906611 24) := by
  rw [w937818]
  exact ⟨w027085 _, w083981 _⟩

theorem least : _root_.SharpMordellConjecture.Least ↔ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.w439130.w285463.Pair F),
    2 < 2 * P.C.w236986 + P.v838020 → IsGLB {h | P.w850296 h} (_root_.w439130.w285463.w140487 F P) :=
  ⟨fun H F w674330 w399631 P hy => @H F w674330 w399631 (w258928 P) hy, fun H F w674330 w399631 P hy => @H F w674330 w399631 (w050390 P) hy⟩

theorem w739387 (G : ℕ → ℕ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscMordell G ↔ _root_.w439130.w285463.w245319 G := by
  constructor
  · intro h s F w674330 w399631 P
    exact @h s F w674330 w399631 (w258928 P)
  · intro h s F w674330 w399631 P
    exact @h s F w674330 w399631 (w050390 P)

theorem line (n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith n r a b B ↔ _root_.w439130.w285463.w341530 n r a b B := by
  constructor
  · intro h F E w674330 w399631 w514551 w532452 w760360 P
    exact @h F E w674330 w399631 w514551 w532452 w760360 (w258928 P)
  · intro h F E w674330 w399631 w514551 w532452 w760360 P
    exact @h F E w674330 w399631 w514551 w532452 w760360 (w050390 P)

theorem point (g r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscHeightAt g r ε B ↔ _root_.w439130.w285463.w212658 g r ε B := by
  constructor
  · intro h F w674330 w399631 C
    exact @h F w674330 w399631 (w804694 C)
  · intro h F w674330 w399631 C
    exact @h F w674330 w399631 (w479329 C)

theorem w930249 (g r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightWith g r a b B ↔ _root_.w439130.w285463.w685212 g r a b B := by
  constructor
  · intro h F E w674330 w399631 w514551 w532452 w760360 C
    exact @h F E w674330 w399631 w514551 w532452 w760360 (w804694 C)
  · intro h F E w674330 w399631 w514551 w532452 w760360 C
    exact @h F E w674330 w399631 w514551 w532452 w760360 (w479329 C)

theorem pair (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairHeightAt g n r ε B ↔ _root_.w439130.w285463.w199020 g n r ε B := by
  constructor
  · intro h F w674330 w399631 P
    exact @h F w674330 w399631 (w258928 P)
  · intro h F w674330 w399631 P
    exact @h F w674330 w399631 (w050390 P)

theorem pole (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PoleHeightAt g n r ε B ↔ _root_.w439130.w285463.w036227 g n r ε B := by
  constructor
  · intro h F E w674330 w399631 w514551 w532452 w760360 P
    exact @h F E w674330 w399631 w514551 w532452 w760360 (w258928 P)
  · intro h F E w674330 w399631 w514551 w532452 w760360 P
    exact @h F E w674330 w399631 w514551 w532452 w760360 (w050390 P)

theorem canonical (g n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalHeightWith g n r a b B ↔ _root_.w439130.w285463.w944474 g n r a b B := by
  constructor
  · intro h F E w674330 w399631 w514551 w532452 w760360 P C
    exact @h F E w674330 w399631 w514551 w532452 w760360 (w258928 P) (w804694 C)
  · intro h F E w674330 w399631 w514551 w532452 w760360 P C
    exact @h F E w674330 w399631 w514551 w532452 w760360 (w050390 P) (w479329 C)

theorem forms (g n d : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorFormsAt g n d ε B ↔ _root_.w439130.w285463.w261524 g n d ε B := by
  constructor
  · intro h F E w674330 w399631 w514551 w532452 w760360 P σ S
    exact @h F E w674330 w399631 w514551 w532452 w760360 (w258928 P) (w455887 σ) S
  · intro h F E w674330 w399631 w514551 w532452 w760360 P σ S
    exact @h F E w674330 w399631 w514551 w532452 w760360 (w050390 P) (w638122 σ) S

theorem w688782 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiFibre ↔ _root_.w439130.w285463.w106897 :=
  ⟨fun ⟨h, H⟩ => ⟨_, w403663 0 4 h H⟩, fun ⟨h, H⟩ => ⟨_, w383697 0 4 h H⟩⟩

theorem w670620 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds ↔ _root_.w439130.w285463.w680429 := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds _root_.w439130.w285463.w680429
  exact forall_congr' fun s => and_congr (forall_congr' fun n => imp_congr_right fun _ => line _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => and_congr
      (imp_congr_right fun _ => and_congr (point _ _ _ _) (w930249 _ _ _ _ _))
      (forall_congr' fun n => imp_congr_right fun _ => and_congr (pair _ _ _ _ _) (pole _ _ _ _ _)))

theorem w285260 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds ↔ _root_.w439130.w285463.w128231 := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds _root_.w439130.w285463.w128231
  exact forall_congr' fun s => forall_congr' fun g => forall_congr' fun n =>
    imp_congr_right fun _ => imp_congr_right fun _ => canonical _ _ _ _ _ _

theorem w211664 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds ↔ _root_.w439130.w285463.w456057 := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds _root_.w439130.w285463.w456057
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem named (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G ↔ _root_.w439130.w285463.w025196 G :=
  ⟨w683844 G, w126405 G⟩

theorem w952326 (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G ↔ _root_.w439130.w285463.w304701 G :=
  ⟨w156071 G, w685887 G⟩

theorem w841928 (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G ↔ _root_.w439130.w285463.w369725 G :=
  ⟨w523618 G, w204828 G⟩

theorem w975502 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms ↔ _root_.w439130.w285463.w110312 := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms _root_.w439130.w285463.w110312
  rw [w937818]
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem w297038 : _root_.SharpMordellConjecture.ExplicitInequalities ↔
    ((_root_.w439130.w285463.w025196 fun s => ack 19 (s + 5)) ∧
      _root_.w439130.w285463.w304701 fun s => ack 19 (s + 5)) := by
  unfold _root_.SharpMordellConjecture.ExplicitInequalities
  rw [named, w952326]

theorem w919388 : _root_.SharpMordellConjecture.SharpInequality ↔
    (_root_.w439130.w285463.w738975 ∧ _root_.w439130.w285463.w083630 ∧ _root_.w439130.w285463.w679749) :=
  and_congr ⟨w358939, w681895⟩ (and_congr ⟨w120441, w617703⟩ ⟨w460876, w723970⟩)

theorem w047254 : _root_.SharpMordellConjecture.Comparisons ↔
    (_root_.w439130.w285463.v875870 ∧ _root_.w439130.w285463.v497744 ∧ _root_.w439130.w285463.w513719 ∧
      _root_.w439130.w285463.w304701 (_root_.w439130.w705092.w906611 24)) :=
  and_congr ⟨w641892, w695331⟩ (and_congr ⟨w937362, w339008⟩ (and_congr ⟨w417050, oneOf⟩ w703992))

theorem w462809 : _root_.SharpMordellConjecture.ExplicitConstantsForm ↔
    (_root_.w439130.w285463.w328296 ∧ _root_.w439130.w285463.w885285 (_root_.w439130.w705092.w906611 24) ∧
      _root_.w439130.w285463.w376205 ∧ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.w439130.w285463.Pair F),
        2 < 2 * P.C.w236986 + P.v838020 → IsGLB {h | P.w850296 h} (_root_.w439130.w285463.w140487 F P)) :=
  and_congr ⟨w267978, w151734⟩ (and_congr w090105 (and_congr ⟨w192348, w915193⟩ least))

theorem w357693 : _root_.SharpMordellConjecture.AckermannBounds ↔
    ((_root_.w439130.w285463.w369725 fun s => ack 19 (s + 5)) ∧
      (_root_.w439130.w285463.w245319 fun s => ack 19 (s + 5)) ∧
      _root_.w439130.w285463.w680429 ∧ _root_.w439130.w285463.w128231 ∧ _root_.w439130.w285463.w456057) := by
  unfold _root_.SharpMordellConjecture.AckermannBounds
  rw [w841928, w739387, w670620, w285260, w211664]

theorem w724987 : _root_.SharpMordellConjecture.AuxiliaryInequalities ↔
    (_root_.w439130.w285463.w871506 ∧ _root_.w439130.w285463.w106897 ∧ _root_.w439130.w285463.w948860) :=
  and_congr ⟨w658500, w691994⟩ (and_congr w688782 ⟨w622605, w535428⟩)

theorem w258880 : _root_.SharpMordellConjecture.Families ↔
    ((∀ g n : ℕ, 2 < 2 * g + n → _root_.w439130.w285463.w569122 g n) ∧
      _root_.w439130.w285463.w110312 ∧ _root_.w439130.w285463.w665982) :=
  and_congr (forall_congr' fun g => forall_congr' fun n => imp_congr_right fun _ => ⟨w169998 g n, w474583 g n⟩)
    (and_congr w975502 ⟨w325843, w281089⟩)

theorem w088338 : _root_.SharpMordellConjecture.Rings ↔
    (_root_.w439130.w705092.w589158 ∧ _root_.w439130.w705092.w106655) :=
  Iff.of_eq (congrArg₂ And w874719 w957390)

end w888971

end
