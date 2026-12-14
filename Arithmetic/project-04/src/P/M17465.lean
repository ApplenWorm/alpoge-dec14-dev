import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w660148

open MeasureTheory Set Filter Topology w772194
open scoped ENNReal

variable {n : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X n)

open Classical in
def w122806 (z : U.Ω) (σ : v506607 n → X) (ξ : v506607 n) : U.Ω :=
  if h : σ ξ ∈ U.Ω then ⟨σ ξ, h⟩ else z

omit [TopologicalSpace X] in
theorem w481834 {z : U.Ω} {σ : v506607 n → X} {ξ : v506607 n} (h : σ ξ ∈ U.Ω) :
    (w122806 U z σ ξ : X) = σ ξ := by
  simp [w122806, h]

theorem w374342 [MeasurableSpace U.Ω] (hU : U.w169128) (C : w310941 U.Ω n)
    (hp : ∀ x, C.p x = U.p x) (hb : C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}) (z : U.Ω)
    {O : Set (v506607 n)} {σ : v506607 n → X} (h : U.w166675 O σ) : C.w166675 O (w122806 U z σ) := by
  obtain ⟨hO, hc, hσ⟩ := h
  refine ⟨hO, fun ξ hξ => ?_, ?_, fun ξ hξ => ?_⟩
  · rw [hb]
    have := hU.2.1 _ (hσ ξ hξ).1
    rwa [(hσ ξ hξ).2] at this
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hc.congr fun ξ hξ => w481834 U (hσ ξ hξ).1
  · rw [hp, w481834 U (hσ ξ hξ).1, (hσ ξ hξ).2]

theorem v951689 (w752278 : ∀ O σ, U.w166675 O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x)
    {O O' : Set (v506607 n)} {σ τ : v506607 n → X} (hσ : U.w166675 O σ) (hτ : U.w166675 O' τ)
    {ξ : v506607 n} (hξ : ξ ∈ O) (w474137 : ξ ∈ O') (he : σ ξ = τ ξ) : σ =ᶠ[𝓝 ξ] τ := by
  have hO : O ∈ 𝓝 ξ := hσ.1.mem_nhds hξ
  have ht : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (τ ξ)) := by
    rw [← he, tendsto_nhdsWithin_iff]
    exact ⟨(hσ.2.1.continuousAt hO).tendsto,
      Filter.mem_of_superset hO fun η h => (hσ.2.2 η h).1⟩
  filter_upwards [ht.eventually (w752278 O' τ hτ ξ w474137), hO] with η h1 h2
  rw [(hσ.2.2 η h2).2] at h1
  exact h1.symm

end w660148

open w660148 MeasureTheory Set Filter Topology w772194 in
open scoped ENNReal in
open Classical in
theorem w660148 : w646899 := by
  intro w382286 w378954 w678757 n X _ U _ _ hU
  obtain ⟨hpc, -, hsplit, w752278, w938110, -, -, -⟩ := w378954 n X U hU
  obtain ⟨⟨w342257, w890153, -, hμ⟩, -⟩ := w678757 n X U hU
  obtain ⟨μ, -, -, w749115⟩ := hμ
  have hbase : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1
  have hex : ∀ x : U.Ω, ∃ (O : Set (v506607 n)) (σ : v506607 n → X),
      U.w166675 O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x
    have h0 : U.w750543 0 := fun O σ _ => (differentiableOn_const (0 : ℂ)).congr fun _ _ => rfl
    obtain ⟨O, σ, hs, hO, hx, -⟩ := (w938110 0).1 h0 x x.2
    exact ⟨O, σ, hs, hO, hx⟩
  choose O σ hs hO hx using hex
  let C : w310941 U.Ω n :=
    ⟨fun x => U.p x, fun x => w122806 U x (σ x), {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}, μ⟩
  have w800729 : ∀ (z : U.Ω) {O' : Set (v506607 n)} {τ : v506607 n → X}, U.w166675 O' τ →
      C.w166675 O' (w122806 U z τ) := fun z _ _ h => w374342 U hU C (fun _ => rfl) rfl z h
  refine ⟨C, ⟨w342257, w890153, inferInstance, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl, rfl, ?_, ?_⟩
  · exact isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  · exact continuousOn_iff_continuous_domRestrict.mp hpc
  · intro x _
    refine ⟨⟨O x, w800729 x (hs x), hO x⟩, ?_⟩
    have hT : Tendsto (fun y : U.Ω => (y : X)) (𝓝 x) (𝓝[U.Ω] (x : X)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Filter.Eventually.of_forall fun y => y.2⟩
    have h1 := w752278 _ _ (hs x) _ (hO x)
    rw [hx x] at h1
    filter_upwards [hT.eventually h1] with y hy
    apply Subtype.ext
    change ((w122806 U x (σ x) (U.p y) : U.Ω) : X) = y
    rw [w481834 U (by rw [hy]; exact y.2), hy]
  · intro O' w494166 hc hsub
    rcases isEmpty_or_nonempty U.Ω with hE | hN
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun ξ _ =>
        ⟨fun i _ => i.elim0, fun i _ => i.elim0, fun y _ => isEmptyElim y⟩⟩
    obtain ⟨z⟩ := hN
    obtain ⟨τ, hτ, hbij⟩ := hsplit O' w494166 hc fun ξ h => hsub h
    refine ⟨U.v957260, fun i => w122806 U z (τ i), ⟨fun i => w800729 z (hτ i), fun ξ hξ => ?_⟩⟩
    have hb := hbij ξ hξ
    have hm : ∀ i, τ i ξ ∈ U.v288850 ξ := fun i => hb.mapsTo (mem_univ i)
    refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_, fun y hy => ?_⟩
    · change U.p (w122806 U z (τ i) ξ : X) = ξ
      rw [w481834 U (hm i).1]
      exact (hm i).2
    · apply hb.injOn (mem_univ i) (mem_univ j)
      have := congrArg Subtype.val hij
      simp only at this
      rwa [w481834 U (hm i).1, w481834 U (hm j).1] at this
    · obtain ⟨i, -, hi⟩ := hb.surjOn (show (y : X) ∈ U.v288850 ξ from ⟨y.2, hy⟩)
      refine ⟨i, mem_univ i, Subtype.ext ?_⟩
      simp only at hi ⊢
      rw [w481834 U (hm i).1, hi]
  · intro g hg
    let g' : X → ℝ≥0∞ := fun y => if h : y ∈ U.Ω then g ⟨y, h⟩ else 0
    have hr : U.Ω.domRestrict g' = g := funext fun x => by simp [Set.domRestrict, g', x.2]
    obtain ⟨-, hm⟩ := w749115 g' (by rw [hr]; exact hg)
    have hg' : ∀ x : U.Ω, g' x = g x := fun x => by simp [g', x.2]
    calc ∫⁻ x, g x ∂C.μ = ∫⁻ x, g' x ∂μ := lintegral_congr fun x => (hg' x).symm
      _ = ∫⁻ ξ, ∑' x : U.v288850 ξ, g' x := hm.symm
      _ = ∫⁻ ξ in C.base, ∑' x : U.v288850 ξ, g' x := by
        refine (setLIntegral_eq_of_support_subset fun ξ hξ => ?_).symm
        by_contra hn
        apply hξ
        have : IsEmpty (U.v288850 ξ) :=
          ⟨fun y => hn ((show U.p y = ξ from y.2.2) ▸ hbase y y.2.1)⟩
        exact tsum_empty
      _ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x := by
        refine lintegral_congr fun ξ => ?_
        let e : (C.p ⁻¹' {ξ}) ≃ U.v288850 ξ :=
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact (e.tsum_eq fun y => g' y).symm.trans (tsum_congr fun x => hg' x.1)
  · intro f
    constructor
    · intro hf x _
      have hN : O x ∈ 𝓝 (U.p x) := (hs x).1.mem_nhds (hO x)
      refine ((hf _ _ (hs x)).differentiableAt hN).congr_of_eventuallyEq ?_
      filter_upwards [hN] with η hη
      change f (w122806 U x (σ x) η : X) = f (σ x η)
      rw [w481834 U ((hs x).2.2 η hη).1]
    · intro hf O' τ hτ ξ hξ
      let x : U.Ω := ⟨τ ξ, (hτ.2.2 ξ hξ).1⟩
      have hpx : U.p x = ξ := (hτ.2.2 ξ hξ).2
      have hd := hf x (hbase x x.2)
      have w267754 : ξ ∈ O x := hpx ▸ hO x
      have he : τ ξ = σ x ξ := by
        have := hx x
        rw [hpx] at this
        exact this.symm
      have hg := v951689 U w752278 hτ (hs x) hξ w267754 he
      have hN : O x ∈ 𝓝 ξ := (hs x).1.mem_nhds w267754
      rw [show C.p x = ξ from hpx] at hd
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hg, hN] with η h1 h2
      change f (τ η) = f (w122806 U x (σ x) η : X)
      rw [w481834 U ((hs x).2.2 η h2).1, h1]
  · exact fun g hg => (w749115 g hg).2

end w439130.w705092.v651840
