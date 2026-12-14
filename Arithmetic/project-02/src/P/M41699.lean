import P.M16685
import P.M03102
import P.M26656

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w303889.w027204
open v776857
open w772194 (v506607 w142498)

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : w166840 B 1} {u : B → w209440 k d} {Δ : MvPolynomial (Fin 2) ℂ}
  {O : Set (v506607 2)} {O₁ : Set (v506607 1)} {σ : Fin U.v957260 → v506607 1 → B} {g : Fin U.v957260 → Fin k → v506607 2 → ℂ}

structure w449565 (u : B → w209440 k d) (Δ : MvPolynomial (Fin 2) ℂ) (O : Set (v506607 2)) (O₁ : Set (v506607 1))
    (σ : Fin U.v957260 → v506607 1 → B) (g : Fin U.v957260 → Fin k → v506607 2 → ℂ) : Prop where
  isOpen : IsOpen O
  w936693 : ∀ ζ ∈ O, v929462 ζ ∈ O₁
  eval_ne : ∀ ζ ∈ O, MvPolynomial.eval ζ Δ ≠ 0
  w793227 : ∀ i, U.w166675 O₁ (σ i)
  bijOn : ∀ v ∈ O₁, BijOn (fun i => σ i v) univ (U.v288850 v)
  roots : ∀ i, ∀ ζ ∈ O, BijOn (fun j => g i j ζ) univ {Y | ((u (σ i (v929462 ζ))).F (ζ 1)).IsRoot Y}
  differentiableOn : ∀ i j, DifferentiableOn ℂ (g i j) O

def v076777 (σ : Fin U.v957260 → v506607 1 → B) (g : Fin U.v957260 → Fin k → v506607 2 → ℂ) (a : Fin U.v957260 × Fin k)
    (ζ : v506607 2) : B × ℂ × ℂ := (σ a.1 (v929462 ζ), ζ 1, g a.1 a.2 ζ)

theorem w456912 (l : v602443) (hu : ∀ p, U.w750543 fun x => (u x).1 p) {τ : v506607 1 → B} (hτ : U.w166675 O₁ τ)
    {ξ : v506607 2} (hξ : v929462 ξ ∈ O₁) (Y : ℂ) :
    AnalyticAt ℂ (fun v : v506607 2 × ℂ => ((u (τ (v929462 v.1))).F (v.1 1)).eval v.2) (ξ, Y) := by
  have h1 : AnalyticAt ℂ (fun v : v506607 2 × ℂ => v.1 1) (ξ, Y) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt ξ).comp_of_eq analyticAt_fst rfl
  have h2 : ∀ p, AnalyticAt ℂ (fun v : v506607 2 × ℂ => (u (τ (v929462 v.1))).1 p) (ξ, Y) := fun p =>
    (((l.w519636.w357069 1 O₁ hτ.1).1 _ (hu p O₁ τ hτ)).1 _ hξ).comp_of_eq
      ((w602143 ξ).comp_of_eq analyticAt_fst rfl) rfl
  simp only [w209440.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  exact ((analyticAt_snd.pow _).sub (h1.pow _)).add (Finset.analyticAt_fun_sum _ fun p _ =>
    ((h2 p).mul (h1.pow _)).mul (analyticAt_snd.pow _))

theorem w490146 (l : v602443) (hk : 0 < k) (hU : U.w169128) (hu : ∀ p, U.w750543 fun x => (u x).1 p)
    (hΔ : w337320 U u Δ) {ξ : v506607 2} (hξ : MvPolynomial.eval ξ Δ ≠ 0) :
    ∃ O O₁, ∃ (σ : Fin U.v957260 → v506607 1 → B) (g : Fin U.v957260 → Fin k → v506607 2 → ℂ), ξ ∈ O ∧ w449565 u Δ O O₁ σ g := by
  obtain ⟨h0, hs⟩ := hΔ ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := w653116 l.w793227 hU h0
  have hm := mem_ball_self (x := v929462 ξ) hr
  choose g hg hroots using fun i => w543464 (P := fun ζ => (u (σ i (v929462 ζ))).F (ζ 1))
    (w456912 l hu (h1 i) hm) (fun ζ => w742786.w874483 hk _ _) (fun ζ => w742786.w626644 hk _ _)
    (hs _ ((h2 _ hm).mapsTo (mem_univ i)))
  obtain ⟨O, hO, hopen, w509855⟩ := _root_.eventually_nhds_iff.1
    ((w051018.continuousAt.eventually (ball_mem_nhds _ hr)).and
      (((w637747 Δ).eventually_mem hξ).and ((eventually_all.2 hroots).and
        (eventually_all.2 fun i => eventually_all.2 fun j => (hg i j).eventually_analyticAt))))
  exact ⟨O, _, σ, g, w509855, hopen, fun ζ h => (hO ζ h).1, fun ζ h => (hO ζ h).2.1, h1, h2,
    fun i ζ h => (hO ζ h).2.2.1 i, fun i j ζ h => ((hO ζ h).2.2.2 i j).differentiableAt.differentiableWithinAt⟩

omit [TopologicalSpace B] in
theorem w654982 (z : B × ℂ × ℂ) : v929462 ((w323645 U u Δ).p z) = U.p z.1 := w055272 _ _

theorem v151688 (l : v602443) (hU : U.w169128) : ContinuousOn (w323645 U u Δ).p (w323645 U u Δ).Ω := by
  have h : ContinuousOn (fun z : B × ℂ × ℂ => U.p z.1) (w323645 U u Δ).Ω :=
    (l.w793227 1 B U hU).1.comp continuous_fst.continuousOn fun z hz => hz.1
  exact continuousOn_pi.2 (Fin.forall_fin_two.2
    ⟨continuousOn_pi.1 h 0, (continuous_fst.comp continuous_snd).continuousOn⟩)

namespace w449565

theorem w974868 (h : w449565 u Δ O O₁ σ g) (a : Fin U.v957260 × Fin k) {ζ : v506607 2} (hζ : ζ ∈ O) :
    (w323645 U u Δ).p (v076777 σ g a ζ) = ζ :=
  funext (Fin.forall_fin_two.2 ⟨congrFun ((h.w793227 a.1).2.2 _ (h.w936693 ζ hζ)).2 0, rfl⟩)

theorem w374342 (h : w449565 u Δ O O₁ σ g) (a : Fin U.v957260 × Fin k) : (w323645 U u Δ).w166675 O (v076777 σ g a) := by
  refine ⟨h.isOpen, ((h.w793227 a.1).2.1.comp w051018.continuousOn h.w936693).prodMk
    ((continuous_apply 1).continuousOn.prodMk (h.differentiableOn _ _).continuousOn), fun ζ hζ =>
      ⟨⟨((h.w793227 a.1).2.2 _ (h.w936693 ζ hζ)).1, ?_, (h.roots a.1 ζ hζ).mapsTo (mem_univ a.2)⟩, h.w974868 a hζ⟩⟩
  exact (congrArg (MvPolynomial.eval · Δ) (h.w974868 a hζ)).trans_ne (h.eval_ne ζ hζ)

theorem w432280 (h : w449565 u Δ O O₁ σ g) {z : B × ℂ × ℂ} (hz : z ∈ (w323645 U u Δ).Ω)
    (hO : (w323645 U u Δ).p z ∈ O) {i : Fin U.v957260} (hi : σ i (U.p z.1) = z.1) :
    ∃ j, v076777 σ g (i, j) ((w323645 U u Δ).p z) = z := by
  obtain ⟨j, -, hj⟩ := (h.roots i _ hO).surjOn (show z.2.2 ∈ _ by
    rw [mem_ofPred_eq, w654982, hi]
    exact hz.2.2)
  exact ⟨j, Prod.ext ((congrArg (σ i) (w654982 z)).trans hi) (Prod.ext rfl hj)⟩

theorem w271488 (h : w449565 u Δ O O₁ σ g) {ζ : v506607 2} (hζ : ζ ∈ O) :
    BijOn (fun a => v076777 σ g a ζ) univ ((w323645 U u Δ).v288850 ζ) := by
  refine ⟨fun a _ => (h.w374342 a).2.2 ζ hζ, ?_, ?_⟩
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - e
    obtain rfl : i = i' := (h.bijOn _ (h.w936693 ζ hζ)).injOn (mem_univ i) (mem_univ i') (congrArg Prod.fst e)
    rw [(h.roots i ζ hζ).injOn (mem_univ j) (mem_univ j') (congrArg (fun z => z.2.2) e)]
  · rintro z ⟨hz, rfl⟩
    have hb := h.w936693 _ hζ
    rw [w654982] at hb
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hb).surjOn (show z.1 ∈ U.v288850 (U.p z.1) from ⟨hz.1, rfl⟩)
    obtain ⟨j, hj⟩ := h.w432280 hz hζ hi
    exact ⟨(i, j), mem_univ _, hj⟩

theorem w084958 (h : w449565 u Δ O O₁ σ g) (l : v602443) (hU : U.w169128) (a : Fin U.v957260 × Fin k)
    {ζ : v506607 2} (hζ : ζ ∈ O) :
    ∀ᶠ z in 𝓝[(w323645 U u Δ).Ω] (v076777 σ g a ζ), v076777 σ g a ((w323645 U u Δ).p z) = z := by
  obtain ⟨i, j⟩ := a
  have h1 : Tendsto Prod.fst (𝓝[(w323645 U u Δ).Ω] (v076777 σ g (i, j) ζ)) (𝓝[U.Ω] (σ i (v929462 ζ))) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun z hz => hz.1
  have h2 : Tendsto (w323645 U u Δ).p (𝓝[(w323645 U u Δ).Ω] (v076777 σ g (i, j) ζ)) (𝓝 ζ) := by
    have := v151688 l hU _ ((h.w374342 (i, j)).2.2 ζ hζ).1
    rwa [ContinuousWithinAt, h.w974868 _ hζ] at this
  have h3 : ∀ᶠ z in 𝓝[(w323645 U u Δ).Ω] (v076777 σ g (i, j) ζ), ∀ j', j' ≠ j →
      g i j' ((w323645 U u Δ).p z) ≠ z.2.2 := by
    refine eventually_all.2 fun j' => eventually_imp_distrib_left.2 fun hj => ?_
    refine ((((h.differentiableOn i j').continuousOn.continuousAt (h.isOpen.mem_nhds hζ)).tendsto.comp h2).prodMk_nhds
      (continuous_snd.comp continuous_snd).continuousWithinAt).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds fun e => hj ?_)
    exact (h.roots i ζ hζ).injOn (mem_univ j') (mem_univ j) e
  filter_upwards [self_mem_nhdsWithin, h1.eventually ((l.w793227 1 B U hU).2.2.2.1 O₁ _ (h.w793227 i) _ (h.w936693 ζ hζ)),
    h2.eventually (h.isOpen.mem_nhds hζ), h3] with z hz hi hO w713276
  obtain ⟨j', hj'⟩ := h.w432280 hz hO hi
  obtain rfl : j' = j := by_contra fun hj => w713276 j' hj (congrArg (fun z => z.2.2) hj')
  exact hj'

end w449565

variable (l : v602443) (hk : 0 < k) (hU : U.w169128) (hu : ∀ p, U.w750543 fun x => (u x).1 p) (hΔ : w337320 U u Δ)
  (h₀ : Δ ≠ 0)
include l hk hU hu hΔ h₀

theorem w216538 : (w323645 U u Δ).w169128 := by
  refine w498878 h₀ (fun z hz => hz.2.1) (v151688 l hU) fun ξ hξ => ?_
  obtain ⟨O, O₁, σ, g, w509855, h⟩ := w490146 l hk hU hu hΔ hξ
  exact ⟨_, inferInstance, O, v076777 σ g, h.isOpen, w509855, h.w374342, fun a ζ hζ => h.w084958 l hU a hζ,
    fun ζ hζ => h.w271488 hζ⟩

theorem w474100 {F : B × ℂ × ℂ → ℂ} (hF : ∀ O O₁ (σ : Fin U.v957260 → v506607 1 → B) g a, w449565 u Δ O O₁ σ g →
    DifferentiableOn ℂ (F ∘ v076777 σ g a) O) : (w323645 U u Δ).w750543 F := by
  refine ((l.w793227 2 _ _ (w216538 l hk hU hu hΔ h₀)).2.2.2.2.1 F).2 fun z hz => ?_
  obtain ⟨O, O₁, σ, g, hO, h⟩ := w490146 l hk hU hu hΔ hz.2.1
  obtain ⟨a, -, ha⟩ := (h.w271488 hO).surjOn (show z ∈ _ from ⟨hz, rfl⟩)
  exact ⟨O, v076777 σ g a, h.w374342 a, hO, ha, hF O O₁ σ g a h⟩

theorem w623702 : (w323645 U u Δ).w750543 fun z => z.2.2 :=
  w474100 l hk hU hu hΔ h₀ fun _ _ _ _ a h => h.differentiableOn a.1 a.2

theorem w534324 {f : B → ℂ} (hf : U.w750543 f) : (w323645 U u Δ).w750543 fun z => f z.1 :=
  w474100 l hk hU hu hΔ h₀ fun _ _ _ _ a h => (hf _ _ (h.w793227 a.1)).comp
    (fun ζ _ => (w602143 ζ).differentiableAt.differentiableWithinAt) h.w936693

end w439130.w705092.w303889.w027204
