import P.M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w439130.w705092.Core
open w772194 (v506607)

variable {Y : Type} [TopologicalSpace Y] {m : ℕ}

private lemma w171932 (l : v602443) {V : w166840 Y m} (hV : V.w169128) {x : Y} (hx : x ∈ V.Ω) :
    ∃ (r : ℝ) (σ : v506607 m → Y), 0 < r ∧ V.w166675 (ball (V.p x) r) σ ∧ σ (V.p x) = x := by
  obtain ⟨-, -, hsplit, -⟩ := l.w793227 m Y V hV
  have hopen : IsOpen {ξ : v506607 m | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (V.p x) (hV.2.1 x hx)
  obtain ⟨σ, hσ, hbij⟩ := hsplit (ball (V.p x) r) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  obtain ⟨i, -, hi⟩ := (hbij (V.p x) (mem_ball_self hr)).surjOn (show x ∈ V.v288850 (V.p x) from ⟨hx, rfl⟩)
  exact ⟨r, σ i, hr, hσ i, hi⟩

private lemma w479617 (l : v602443) {V : w166840 Y m} (hV : V.w169128) {x : Y}
    (hx : x ∈ V.Ω) : connectedComponentIn V.Ω x ∈ 𝓝[V.Ω] x := by
  obtain ⟨hcont, -, -, hloc, -⟩ := l.w793227 m Y V hV
  obtain ⟨r, σ, hr, hσ, w507174⟩ := w171932 l hV hx
  have hsub : σ '' ball (V.p x) r ⊆ connectedComponentIn V.Ω x := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨V.p x, mem_ball_self hr, w507174⟩ ?_
    · exact (convex_ball _ _).isPreconnected.image _ hσ.2.1
    · rintro _ ⟨ξ, hξ, rfl⟩
      exact (hσ.2.2 ξ hξ).1
  have h₁ : ∀ᶠ y in 𝓝[V.Ω] x, σ (V.p y) = y := by
    have h := hloc _ σ hσ (V.p x) (mem_ball_self hr)
    rwa [w507174] at h
  have h₂ : ∀ᶠ y in 𝓝[V.Ω] x, V.p y ∈ ball (V.p x) r := (hcont x hx) (ball_mem_nhds _ hr)
  filter_upwards [h₁, h₂] with y hy hyb
  exact hsub ⟨V.p y, hyb, hy⟩

private lemma w877424 (l : v602443) {V : w166840 Y m} (hV : V.w169128) :
    ∃ T : Set Y, T.Countable ∧ T ⊆ V.Ω ∧
      ∀ y ∈ V.Ω, ∃ x ∈ T, connectedComponentIn V.Ω y = connectedComponentIn V.Ω x := by
  obtain ⟨⟨-, w890153, -⟩, -⟩ := l.mass m Y V hV
  let W : V.Ω → Set V.Ω := fun x => Subtype.val ⁻¹' connectedComponentIn V.Ω x
  have hW : ∀ x, IsOpen (W x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hxy : connectedComponentIn V.Ω x = connectedComponentIn V.Ω y := connectedComponentIn_eq hy
    show Subtype.val ⁻¹' connectedComponentIn V.Ω x ∈ 𝓝 y
    rw [hxy, preimage_coe_mem_nhds_subtype]
    exact w479617 l hV y.2
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  refine ⟨Subtype.val '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro y hy
    have hmem : (⟨y, hy⟩ : V.Ω) ∈ ⋃ x ∈ S, W x := by
      rw [hSU]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, mem_connectedComponentIn hy⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hmem
    exact ⟨x, ⟨x, hx, rfl⟩, (connectedComponentIn_eq hyx).symm⟩

private lemma w846973 (l : v602443) {V : w166840 Y m} (hV : V.w169128) {x : Y} (hx : x ∈ V.Ω) :
    volume (V.p '' V.Ω) ≠ 0 := by
  obtain ⟨r, σ, hr, hσ, -⟩ := w171932 l hV hx
  intro h
  refine (measure_ball_pos volume (V.p x) hr).ne' (measure_mono_null ?_ h)
  intro ξ hξ
  exact ⟨σ ξ, (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩

theorem w405335 : w997360 := by
  intro l v us iso w825404 n X _ A U hU hA
  obtain ⟨c, hc⟩ := us (n + 1) U.Δ
  have w660042 : ∀ j, (U.pull (A.proj j)).w169128 := fun j =>
    (l.cover (n + 1) X (A.v752461 j) U (A.proj j) _ hU.1 ((v X A j).2.1 (n + 1) U)).1
  have hsep : ∀ j, (U.pull (A.proj j)).w948751 c := fun j => hc _ _ (w660042 j) rfl
  refine ⟨c, fun μ => ?_⟩
  by_contra w713276
  push Not at w713276
  choose T w236722 w894881 hT using fun j => w877424 l (w660042 j)
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  apply w846973 l hU.1 hx₀
  refine measure_mono_null (t := ⋃ j, ⋃ z ∈ T j, (U.p ∘ A.proj j) ''
    {w ∈ ((U.pull (A.proj j)).comp z).Ω | ((U.pull (A.proj j)).comp z).w090445 c w μ}) ?_
    (measure_iUnion_null fun j => (measure_biUnion_null_iff (w236722 j)).2 fun z hz => w713276 j z (w894881 j hz))
  rintro _ ⟨x, hx, rfl⟩
  have w183632 : (A.proj 0 ⁻¹' {x}).Nonempty := by
    rw [← Set.encard_ne_zero, ((v X A 0).2.1 (n + 1) U).2 x hx]
    exact_mod_cast (v X A 0).1.ne'
  obtain ⟨y₀, hy₀⟩ := w183632
  obtain ⟨z₀, rfl⟩ := Quotient.mk''_surjective y₀
  have hπ : A.π z₀ = x := hy₀
  have hz₀ : A.π z₀ ∈ U.Ω := hπ ▸ hx
  obtain ⟨j, hfin⟩ := iso (n + 1) c μ X A U z₀ hU.1 hA hsep hz₀
  have hy : (Quotient.mk'' z₀ : A.v752461 j) ∈ (U.pull (A.proj j)).Ω := hz₀
  have w615373 := (w825404 n c μ (A.v752461 j) (U.pull (A.proj j)) (w660042 j) (hsep j) _ hy hfin).2
  obtain ⟨z, w650175, hcomp⟩ := hT j _ hy
  have hreg : (U.pull (A.proj j)).comp (Quotient.mk'' z₀) = (U.pull (A.proj j)).comp z := by
    unfold w166840.comp
    rw [hcomp]
  rw [hreg] at w615373
  refine mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨z, w650175, Quotient.mk'' z₀, ⟨?_, w615373⟩, congrArg U.p hπ⟩⟩
  show _ ∈ connectedComponentIn _ z
  rw [← hcomp]
  exact mem_connectedComponentIn hy

end w439130.w705092.Core
