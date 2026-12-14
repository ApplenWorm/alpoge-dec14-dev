import P.M45309
import P.M24923

noncomputable section

namespace w439130.w705092.w303889

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open w541206 w742786
open w772194 (v506607 w142498)
open w541206 w742786
open w772194 (v506607 w142498)

namespace w999511

open w439130.w705092

section Splitting
variable {E B ι : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B} {O : Set B}
  {σ : ι → B → E}

structure w964126 (q : E → B) (O : Set B) (σ : ι → B → E) : Prop where
  isOpen : IsOpen O
  continuousOn_proj : ContinuousOn q (q ⁻¹' O)
  continuousOn : ∀ i, ContinuousOn (σ i) O
  isOpen_image : ∀ i, IsOpen (σ i '' O)
  bijOn : ∀ b ∈ O, BijOn (fun i => σ i b) univ (q ⁻¹' {b})

theorem w964126.v055241 (h : w964126 q O σ) (i : ι) {b : B} (hb : b ∈ O) :
    q (σ i b) = b :=
  (h.bijOn b hb).mapsTo (mem_univ i)

theorem w964126.v415167 (h : w964126 q O σ) : q ⁻¹' O = ⋃ i, σ i '' O := by
  ext x
  simp only [mem_preimage, mem_iUnion, mem_image]
  constructor
  · intro hx
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
    exact ⟨i, q x, hx, hi⟩
  · rintro ⟨i, b, hb, rfl⟩
    rwa [h.v055241 i hb]

theorem w964126.w886041 (h : w964126 q O σ) (i : ι) {O' : Set B}
    (w494166 : IsOpen O') (hs : O' ⊆ O) : IsOpen (σ i '' O') := by
  have e : σ i '' O' = σ i '' O ∩ q ⁻¹' O' := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hs hb, rfl⟩, by rwa [mem_preimage, h.v055241 i (hs hb)]⟩
    · rintro ⟨⟨b, hb, rfl⟩, hx⟩
      exact ⟨b, by rwa [mem_preimage, h.v055241 i hb] at hx, rfl⟩
  rw [e]
  refine (h.continuousOn_proj.mono ?_).isOpen_inter_preimage (h.isOpen_image i) w494166
  rw [h.v415167]
  exact subset_iUnion (fun i => σ i '' O) i

theorem w964126.w976565 (h : w964126 q O σ) {b : B} (hb : b ∈ O) :
    IsEvenlyCovered q b (q ⁻¹' {b}) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hmem (z : O × ι) : σ z.2 z.1 ∈ q ⁻¹' O := by
    rw [mem_preimage, h.v055241 z.2 z.1.2]
    exact z.1.2
  let G : O × ι → q ⁻¹' O := fun z => ⟨σ z.2 z.1, hmem z⟩
  have hbij : Function.Bijective G := by
    constructor
    · rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨c', hc'⟩, j⟩ e
      have e' : σ i c = σ j c' := congrArg Subtype.val e
      obtain rfl : c = c' := by rw [← h.v055241 i hc, e', h.v055241 j hc']
      rw [(h.bijOn c hc).injOn (mem_univ i) (mem_univ j) e']
    · rintro ⟨x, hx⟩
      obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
      exact ⟨(⟨q x, hx⟩, i), Subtype.ext hi⟩
  have hcont : Continuous G := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_right.mpr fun i => ?_) _
    exact continuousOn_iff_continuous_domRestrict.mp (h.continuousOn i)
  have hopen : IsOpenMap G := by
    refine isOpenMap_prod_of_discrete_right.mpr fun i V hV => ?_
    have e : (fun c : O => G (c, i)) '' V = Subtype.val ⁻¹' (σ i '' (Subtype.val '' V)) := by
      ext x
      simp only [mem_image, mem_preimage, exists_exists_and_eq_and, G, Subtype.ext_iff]
    rw [e]
    exact (h.w886041 i (h.isOpen.isOpenMap_subtype_val V hV)
      (Subtype.coe_image_subset O V)).preimage continuous_subtype_val
  let H : O × ι ≃ₜ q ⁻¹' O := (Equiv.ofBijective G hbij).toHomeomorphOfContinuousOpen hcont hopen
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ι)
    ⟨inferInstance, O, hb, h.isOpen, ?_, H.symm, fun x => ?_⟩
  · rw [h.v415167]
    exact isOpen_iUnion h.isOpen_image
  · obtain ⟨z, rfl⟩ := H.surjective x
    rw [H.symm_apply_apply]
    exact (h.v055241 z.2 z.1.2).symm

end Splitting


theorem w498878 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} (hΔ : U.Δ ≠ 0)
    (w976298 : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) (hp : ContinuousOn U.p U.Ω)
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (ι : Type) (_ : Finite ι) (O : Set (v506607 n))
      (σ : ι → v506607 n → X), IsOpen O ∧ ξ ∈ O ∧ (∀ i, U.w166675 O (σ i)) ∧
        (∀ i, ∀ ζ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ i ζ), σ i (U.p x) = x) ∧
        ∀ ζ ∈ O, BijOn (fun i => σ i ζ) univ (U.v288850 ζ)) : U.w169128 := by
  classical
  have hc : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.mp hp
  refine ⟨hΔ, w976298, fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨ι, -, O, σ, hO, w509855, hs, hinv, hb⟩ := h ξ hξ
    let τ : ι → v506607 n → U.Ω := fun i ζ =>
      if hζ : ζ ∈ O then ⟨σ i ζ, ((hs i).2.2 ζ hζ).1⟩ else ⟨σ i ξ, ((hs i).2.2 ξ w509855).1⟩
    have hτ (i : ι) {ζ : v506607 n} (hζ : ζ ∈ O) : (τ i ζ : X) = σ i ζ :=
      congrArg Subtype.val (dite_eq_left hζ)
    refine w964126.w976565 (σ := τ) ⟨hO, hc.continuousOn, fun i => ?_, fun i => ?_,
      fun ζ hζ => ⟨fun i _ => ?_, fun i _ k _ e => ?_, fun x hx => ?_⟩⟩ w509855
    · exact IsInducing.subtypeVal.continuousOn_iff.mpr ((hs i).2.1.congr fun ζ hζ => hτ i hζ)
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨ζ, hζ, rfl⟩
      have h₁ := hinv i ζ hζ
      rw [← hτ i hζ, nhdsWithin_eq_map_subtype_coe (τ i ζ).2, eventually_map] at h₁
      have h₂ : U.Ω.domRestrict U.p (τ i ζ) ∈ O := by
        change U.p (τ i ζ) ∈ O
        rwa [hτ i hζ, ((hs i).2.2 ζ hζ).2]
      filter_upwards [h₁, hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h₂)] with x e hx
      exact ⟨U.p x, hx, Subtype.ext ((hτ i hx).trans e)⟩
    · change U.p (τ i ζ) = ζ
      rw [hτ i hζ, ((hs i).2.2 ζ hζ).2]
    · exact (hb ζ hζ).injOn (mem_univ i) (mem_univ k)
        ((hτ i hζ).symm.trans ((congrArg Subtype.val e).trans (hτ k hζ)))
    · obtain ⟨i, -, hi⟩ := (hb ζ hζ).surjOn (show x.1 ∈ U.v288850 ζ from ⟨x.2, hx⟩)
      exact ⟨i, mem_univ i, Subtype.ext ((hτ i hζ).trans hi)⟩
  · by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
    · refine (finite_empty).subset fun x hx => w976298 x hx.1 ?_
      rwa [(hx.2 : U.p x = ξ)]
    · obtain ⟨ι, _, O, σ, -, w509855, -, -, hb⟩ := h ξ hξ
      rw [← (hb ξ w509855).image_eq]
      exact finite_univ.image _

theorem w363425 {σ τ : Type} (v : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem w692591 {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (v : v506607 n)
    (w573381 : MvPolynomial.eval v P ≠ 0) : ∃ r > 0, ball v r ⊆ {w | MvPolynomial.eval w P ≠ 0} :=
  Metric.isOpen_iff.mp (isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const) v w573381

theorem w519557 {X : Type} (f : X → v506607 1) (x : X) : f x = fun _ => f x 0 := by
  funext i
  rw [Subsingleton.elim i 0]

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] {C : w166840 B 1} {T : w166840 Y 2}
  {q : Y → B}

theorem w528696 (hS : w686225 C T q) {y : Y} (hy : y ∈ T.Ω) : T.p y = ![C.p (q y) 0, T.p y 1] := by
  funext i
  fin_cases i
  · exact (hS.2.2.2.1 y hy).2
  · rfl

theorem w085838 (x : B) (ζ : v506607 1) :
    MvPolynomial.eval ζ (w363010 C T q x).Δ = MvPolynomial.eval ![C.p x 0, ζ 0] T.Δ := by
  simp only [w363010]
  rw [w363425]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> simp

theorem w302743 (F : w166840 Y 1) (N : ℕ) (ζ : v506607 N) :
    MvPolynomial.eval ζ (v440608 F N).Δ = ∏ j, MvPolynomial.eval (fun _ => ζ j) F.Δ := by
  simp only [v440608, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  rfl

theorem w439644 (N : ℕ) (ξ : v506607 (N + 1)) :
    MvPolynomial.eval ξ (w683153 C T q N).Δ = MvPolynomial.eval (fun _ => ξ 0) C.Δ *
      ∏ j : Fin N, MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ := by
  simp only [w683153, map_mul, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> rfl

theorem w328206 {X : Type} {n : ℕ} (U : w166840 X (n + 1)) (c : ℂ) (v : v506607 n) :
    MvPolynomial.eval v (U.slice (Pi.single 0 c)).Δ = MvPolynomial.eval (Fin.cons c v) U.Δ := by
  simp only [w166840.slice]
  rw [w363425]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]


theorem v670676 (l : v602443) (hS : w686225 C T q) {w652802 : Set (v506607 1)}
    {w666333 : Fin C.v957260 → v506607 1 → B} (w994122 : ∀ a, C.w166675 w652802 (w666333 a))
    (w532205 : ∀ η ∈ w652802, BijOn (fun a => w666333 a η) univ (C.v288850 η)) {w722469 : Set (v506607 2)}
    {τ : v506607 2 → Y} (hτ : T.w166675 w722469 τ) {w : v506607 2} (hw : w ∈ w722469)
    (hw0 : (fun _ => w 0) ∈ w652802) : ∃ a, ∀ᶠ v in 𝓝 w, q (τ v) = w666333 a (fun _ => v 0) := by
  obtain ⟨-, -, -, w690237, -⟩ := l.w793227 1 B C hS.1
  have hy := hτ.2.2 w hw
  have w566506 : q (τ w) ∈ C.v288850 (fun _ => w 0) := by
    refine ⟨(hS.2.2.2.1 _ hy.1).1, ?_⟩
    rw [mem_preimage, mem_singleton_iff, w519557 C.p (q (τ w)), ← (hS.2.2.2.1 _ hy.1).2, hy.2]
  obtain ⟨a, -, ha⟩ := (w532205 _ hw0).surjOn w566506
  refine ⟨a, ?_⟩
  have h1 := w690237 w652802 (w666333 a) (w994122 a) _ hw0
  have ha' : w666333 a (fun _ => w 0) = q (τ w) := ha
  rw [ha'] at h1
  have w903384 : w722469 ∈ 𝓝 w := hτ.1.mem_nhds hw
  have w242877 : Tendsto τ (𝓝 w) (𝓝[T.Ω] (τ w)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt w903384, Filter.mem_of_superset w903384
      fun v w573381 => (hτ.2.2 v w573381).1⟩
  have hqc : Tendsto (fun v => q (τ v)) (𝓝 w) (𝓝[C.Ω] (q (τ w))) :=
    tendsto_nhdsWithin_iff.2 ⟨((hS.2.2.1 _ hy.1).tendsto).comp w242877, Filter.mem_of_superset w903384
      fun v w573381 => (hS.2.2.2.1 _ (hτ.2.2 v w573381).1).1⟩
  filter_upwards [hqc.eventually h1, w903384] with v w573381 w772319
  rw [w519557 C.p (q (τ v)), ← (hS.2.2.2.1 _ (hτ.2.2 v w772319).1).2, (hτ.2.2 v w772319).2] at w573381
  exact w573381.symm

theorem w392210 (N : ℕ) : Continuous fun ζ : v506607 (N + 1) => (fun _ : Fin 1 => ζ 0) :=
  continuous_pi fun _ => continuous_apply 0

theorem w181647 {N : ℕ} (j : Fin N) : Continuous fun ζ : v506607 (N + 1) => ![ζ 0, ζ j.succ] := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply j.succ

theorem w750814 {N : ℕ} (j : Fin N) : Function.Injective ![(0 : Fin (N + 1)), j.succ] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all
  exact absurd h.symm (Fin.succ_ne_zero j)


theorem w145023 (l : v602443) (hS : w686225 C T q) (N : ℕ) :
    (w683153 C T q N).w169128 := by
  classical
  obtain ⟨w222260, -, hCs, w690237, -⟩ := l.w793227 1 B C hS.1
  obtain ⟨w337249, -, hTs, hTi, -⟩ := l.w793227 2 Y T hS.2.1
  refine w498878 ?_ (fun z hz => ?_) ?_ (fun ξ hξ => ?_)
  · simp only [w683153]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · exact fun h => hS.1.1 (MvPolynomial.rename_injective _
        (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
    · exact fun h => hS.2.1.1 (MvPolynomial.rename_injective _ (w750814 j)
        (by rw [h, map_zero]))
  · rw [w439644]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · have h := hS.1.2.1 _ hz.1
      rwa [w519557 C.p z.1] at h
    · have h := hS.2.1.2.1 _ (hz.2 j).1
      rw [w528696 hS (hz.2 j).1, (hz.2 j).2] at h
      exact h
  · refine continuousOn_pi.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      show ContinuousOn (fun z : B × (Fin N → Y) => C.p z.1 0) (w683153 C T q N).Ω
      exact (continuous_apply 0).comp_continuousOn
        (w222260.comp continuous_fst.continuousOn fun z hz => hz.1)
    | succ j =>
      show ContinuousOn (fun z : B × (Fin N → Y) => T.p (z.2 j) 1) (w683153 C T q N).Ω
      exact (continuous_apply 1).comp_continuousOn
        (w337249.comp ((continuous_apply j).comp continuous_snd).continuousOn fun z hz => (hz.2 j).1)
  rw [w439644] at hξ
  have w353267 : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := left_ne_zero_of_mul hξ
  have w514293 (j : Fin N) : MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hξ) j (Finset.mem_univ j)
  obtain ⟨w373212, w045884, w112960⟩ := w692591 C.Δ _ w353267
  obtain ⟨w666333, w994122, w532205⟩ := hCs _ isOpen_ball (convex_ball _ _) w112960
  choose w294984 w287887 w154640 using fun j => w692591 T.Δ _ (w514293 j)
  choose w853791 w940100 w108647 using fun j => hTs _ isOpen_ball (convex_ball _ _) (w154640 j)
  choose A hA using fun j k => v670676 l hS w994122 w532205 (w940100 j k) (mem_ball_self (w287887 j))
    (by simp only [Matrix.cons_val_zero]; exact mem_ball_self w045884)
  have w000881 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) w373212 ∧
      ∀ j, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (w294984 j) ∧
        ∀ k, q (w853791 j k ![ζ 0, ζ j.succ]) = w666333 (A j k) (fun _ => ζ 0) := by
    have h0 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) w373212 :=
      (w392210 N).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self w045884))
    have hj : ∀ j, ∀ᶠ ζ in 𝓝 ξ, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (w294984 j) := fun j =>
      (w181647 j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (w287887 j)))
    have hk : ∀ j k, ∀ᶠ ζ in 𝓝 ξ, q (w853791 j k ![ζ 0, ζ j.succ]) = w666333 (A j k) (fun _ => ζ 0) :=
      fun j k => by
        have h := ((w181647 j).tendsto ξ).eventually (hA j k)
        simp only [Matrix.cons_val_zero] at h
        exact h
    exact h0.and (eventually_all.2 fun j => (hj j).and (eventually_all.2 (hk j)))
  obtain ⟨O, w916612, hO, w509855⟩ := _root_.mem_nhds_iff.mp w000881
  let σ : {x : Fin C.v957260 × (Fin N → Fin T.v957260) // ∀ j, A j (x.2 j) = x.1} →
      v506607 (N + 1) → B × (Fin N → Y) := fun i ζ =>
    (w666333 i.1.1 (fun _ => ζ 0), fun j => w853791 j (i.1.2 j) ![ζ 0, ζ j.succ])
  have w291618 : ∀ i, (w683153 C T q N).w166675 O (σ i) := by
    intro i
    refine ⟨hO, ?_, fun ζ hζ => ?_⟩
    · exact ((w994122 i.1.1).2.1.comp (w392210 N).continuousOn fun ζ hζ => (w916612 hζ).1).prodMk
        (continuousOn_pi.2 fun j => (w940100 j (i.1.2 j)).2.1.comp (w181647 j).continuousOn
          fun ζ hζ => ((w916612 hζ).2 j).1)
    · obtain ⟨h0, hj⟩ := w916612 hζ
      refine ⟨⟨((w994122 _).2.2 _ h0).1, fun j => ⟨((w940100 j _).2.2 _ (hj j).1).1, ?_⟩⟩, ?_⟩
      · change q (w853791 j (i.1.2 j) ![ζ 0, ζ j.succ]) = w666333 i.1.1 (fun _ => ζ 0)
        rw [(hj j).2 (i.1.2 j), i.2 j]
      · have w819175 : C.p (w666333 i.1.1 (fun _ => ζ 0)) = fun _ => ζ 0 := ((w994122 _).2.2 _ h0).2
        have w022437 : ∀ j, T.p (w853791 j (i.1.2 j) ![ζ 0, ζ j.succ]) = ![ζ 0, ζ j.succ] :=
          fun j => ((w940100 j _).2.2 _ (hj j).1).2
        change Fin.cons (C.p (w666333 i.1.1 (fun _ => ζ 0)) 0)
          (fun j => T.p (w853791 j (i.1.2 j) ![ζ 0, ζ j.succ]) 1) = ζ
        simp only [w819175, w022437]
        exact Fin.cons_self_tail ζ
  refine ⟨_, inferInstance, O, σ, hO, w509855, w291618, fun i ζ hζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨h0, hj⟩ := w916612 hζ
    have e1 := w690237 _ _ (w994122 i.1.1) _ h0
    have e2 := fun j => hTi _ _ (w940100 j (i.1.2 j)) _ (hj j).1
    have t1 : Tendsto Prod.fst (𝓝[(w683153 C T q N).Ω] (σ i ζ)) (𝓝[C.Ω] (σ i ζ).1) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => hz.1⟩
    have t2 (j : Fin N) : Tendsto (fun z : B × (Fin N → Y) => z.2 j)
        (𝓝[(w683153 C T q N).Ω] (σ i ζ)) (𝓝[T.Ω] ((σ i ζ).2 j)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((continuous_apply j).comp continuous_snd).tendsto _).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => (hz.2 j).1⟩
    filter_upwards [t1.eventually e1, eventually_all.2 fun j => (t2 j).eventually (e2 j),
      eventually_mem_nhdsWithin] with z h1 h2 hz
    have w333658 : (fun _ : Fin 1 => (w683153 C T q N).p z 0) = C.p z.1 := (w519557 C.p z.1).symm
    have w004750 (j : Fin N) : ![(w683153 C T q N).p z 0, (w683153 C T q N).p z j.succ] =
        T.p (z.2 j) := by
      rw [w528696 hS (hz.2 j).1, (hz.2 j).2]
      rfl
    refine Prod.ext ?_ (funext fun j => ?_)
    · change w666333 i.1.1 (fun _ => (w683153 C T q N).p z 0) = z.1
      rw [w333658]
      exact h1
    · change w853791 j (i.1.2 j) ![(w683153 C T q N).p z 0, (w683153 C T q N).p z j.succ] = z.2 j
      rw [w004750 j]
      exact h2 j
  · obtain ⟨h0, hj⟩ := w916612 hζ
    refine ⟨fun i _ => ((w291618 i).2.2 ζ hζ), fun i _ i' _ e => ?_, fun z hz => ?_⟩
    · have w986238 : i.1.1 = i'.1.1 :=
        (w532205 _ h0).injOn (mem_univ _) (mem_univ _) (congrArg Prod.fst e)
      have w568829 : ∀ j, i.1.2 j = i'.1.2 j := fun j =>
        (w108647 j _ (hj j).1).injOn (mem_univ _) (mem_univ _) (congrFun (congrArg Prod.snd e) j)
      exact Subtype.ext (Prod.ext w986238 (funext w568829))
    · have w042980 : (w683153 C T q N).p z = ζ := hz.2
      have hp0 : C.p z.1 = fun _ => ζ 0 := by
        rw [w519557 C.p z.1, ← w042980]
        rfl
      have hpj : ∀ j, T.p (z.2 j) = ![ζ 0, ζ j.succ] := fun j => by
        rw [w528696 hS (hz.1.2 j).1, (hz.1.2 j).2, ← w042980]
        rfl
      obtain ⟨a, -, ha⟩ := (w532205 _ h0).surjOn ⟨hz.1.1, hp0⟩
      choose k _ hk using fun j => (w108647 j _ (hj j).1).surjOn ⟨(hz.1.2 j).1, hpj j⟩
      have hcomp : ∀ j, A j (k j) = a := fun j => (w532205 _ h0).injOn (mem_univ _) (mem_univ _)
        (((hj j).2 (k j)).symm.trans ((congrArg q (hk j)).trans ((hz.1.2 j).2.trans ha.symm)))
      exact ⟨⟨(a, k), hcomp⟩, mem_univ _, Prod.ext ha (funext hk)⟩


theorem w021508 (l : v602443) (hS : w686225 C T q) {x : B} (hx : x ∈ C.Ω) :
    (w363010 C T q x).w169128 := by
  classical
  obtain ⟨-, -, hCs, -, -⟩ := l.w793227 1 B C hS.1
  obtain ⟨w337249, -, hTs, hTi, -⟩ := l.w793227 2 Y T hS.2.1
  have hcx : C.p x = fun _ => C.p x 0 := w519557 C.p x
  refine w498878 (hS.2.2.2.2 x hx) (fun y hy => ?_) ?_ (fun η hη => ?_)
  · rw [w085838]
    have h := hS.2.1.2.1 y hy.1
    rw [w528696 hS hy.1, hy.2] at h
    exact h
  · exact continuousOn_pi.2 fun _ =>
      (continuous_apply 1).comp_continuousOn (w337249.mono fun y hy => hy.1)
  · rw [w085838] at hη
    obtain ⟨w373212, w045884, w112960⟩ := w692591 C.Δ (fun _ => C.p x 0)
      (by rw [← hcx]; exact hS.1.2.1 x hx)
    obtain ⟨w666333, w994122, w532205⟩ := hCs _ isOpen_ball (convex_ball _ _) w112960
    obtain ⟨w294984, w287887, w154640⟩ := w692591 T.Δ ![C.p x 0, η 0] hη
    obtain ⟨w853791, w940100, w108647⟩ := hTs _ isOpen_ball (convex_ball _ _) w154640
    have hc0 : (fun _ : Fin 1 => C.p x 0) ∈ ball (fun _ : Fin 1 => C.p x 0) w373212 := mem_ball_self w045884
    obtain ⟨a0, -, ha0⟩ := (w532205 _ hc0).surjOn (show x ∈ C.v288850 (fun _ => C.p x 0) from ⟨hx, hcx⟩)
    choose A hA using fun k =>
      v670676 l hS w994122 w532205 (w940100 k) (mem_ball_self w287887) (by simpa using hc0)
    have hρ : Continuous fun ζ : v506607 1 => ![C.p x 0, ζ 0] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_apply 0
    have w000881 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] w294984 ∧
        ∀ k, q (w853791 k ![C.p x 0, ζ 0]) = w666333 (A k) (fun _ => C.p x 0) := by
      have h1 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] w294984 :=
        hρ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self w287887))
      refine h1.and (eventually_all.2 fun k => ?_)
      simpa using (hρ.tendsto η).eventually (hA k)
    obtain ⟨O, w916612, hO, w293111⟩ := _root_.mem_nhds_iff.mp w000881
    have w291618 : ∀ k : {k : Fin T.v957260 // A k = a0},
        (w363010 C T q x).w166675 O (fun ζ => w853791 k.1 ![C.p x 0, ζ 0]) := by
      intro k
      refine ⟨hO, (w940100 k.1).2.1.comp hρ.continuousOn fun ζ hζ => (w916612 hζ).1, fun ζ hζ => ?_⟩
      have hm := (w940100 k.1).2.2 _ (w916612 hζ).1
      refine ⟨⟨hm.1, ?_⟩, ?_⟩
      · rw [(w916612 hζ).2 k.1, k.2]
        exact ha0
      · funext i
        rw [Subsingleton.elim i 0]
        show T.p (w853791 k.1 ![C.p x 0, ζ 0]) 1 = ζ 0
        rw [hm.2]
        rfl
    refine ⟨{k : Fin T.v957260 // A k = a0}, inferInstance, O, fun k ζ => w853791 k.1 ![C.p x 0, ζ 0], hO,
      w293111, w291618, fun k ζ hζ => ?_, fun ζ hζ => ?_⟩
    · have e := hTi _ _ (w940100 k.1) _ (w916612 hζ).1
      filter_upwards [nhdsWithin_mono _ (fun y hy => hy.1) e, eventually_mem_nhdsWithin]
        with y h1 hy
      have hpy : T.p y = ![C.p x 0, T.p y 1] := by
        have h := w528696 hS hy.1
        rwa [hy.2] at h
      show w853791 k.1 ![C.p x 0, T.p y 1] = y
      rw [← hpy]
      exact h1
    · refine ⟨fun k _ => ⟨((w291618 k).2.2 ζ hζ).1, ((w291618 k).2.2 ζ hζ).2⟩,
        fun k _ k' _ e => Subtype.ext ((w108647 _ (w916612 hζ).1).injOn (mem_univ _) (mem_univ _) e),
        fun y hy => ?_⟩
      have hp : (w363010 C T q x).p y = ζ := hy.2
      have hyp : T.p y = ![C.p x 0, ζ 0] := by
        rw [w528696 hS hy.1.1, hy.1.2, ← hp]
        rfl
      obtain ⟨k, -, hk⟩ := (w108647 _ (w916612 hζ).1).surjOn ⟨hy.1.1, hyp⟩
      have w976842 : A k = a0 := (w532205 _ hc0).injOn (mem_univ _) (mem_univ _)
        (((w916612 hζ).2 k).symm.trans ((congrArg q hk).trans (hy.1.2.trans ha0.symm)))
      exact ⟨⟨k, w976842⟩, mem_univ _, hk⟩

theorem w791974 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) (N : ℕ) :
    (v440608 F N).w169128 := by
  classical
  obtain ⟨w608906, -, hFs, hFi, -⟩ := l.w793227 1 Y F hF
  refine w498878 ?_ (fun y hy => ?_) ?_ (fun ζ hζ => ?_)
  · simp only [v440608]
    exact Finset.prod_ne_zero_iff.mpr fun j _ h => hF.1 (MvPolynomial.rename_injective _
      (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
  · rw [w302743]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have h := hF.2.1 _ (hy j)
    rw [w519557 F.p (y j)] at h
    exact h
  · exact continuousOn_pi.2 fun j => (continuous_apply 0).comp_continuousOn
      (w608906.comp (continuous_apply j).continuousOn fun y hy => hy j)
  · rw [w302743] at hζ
    have w780545 : ∀ j, MvPolynomial.eval (fun _ => ζ j) F.Δ ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mp hζ j (Finset.mem_univ j)
    choose r hr hr' using fun j => w692591 F.Δ _ (w780545 j)
    choose w571368 w001928 hbF using fun j => hFs _ isOpen_ball (convex_ball _ _) (hr' j)
    have hcj : ∀ j : Fin N, Continuous fun ζ' : v506607 N => (fun _ : Fin 1 => ζ' j) := fun j =>
      continuous_pi fun _ => continuous_apply j
    have w000881 : ∀ᶠ ζ' in 𝓝 ζ, ∀ j, (fun _ : Fin 1 => ζ' j) ∈ ball (fun _ : Fin 1 => ζ j) (r j) :=
      eventually_all.2 fun j =>
        (hcj j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr j)))
    obtain ⟨O, w916612, hO, w826106⟩ := _root_.mem_nhds_iff.mp w000881
    have w291618 : ∀ k : Fin N → Fin F.v957260,
        (v440608 F N).w166675 O (fun ζ' j => w571368 j (k j) (fun _ => ζ' j)) := by
      intro k
      refine ⟨hO, continuousOn_pi.2 fun j => (w001928 j (k j)).2.1.comp (hcj j).continuousOn
        fun ζ' h => w916612 h j, fun ζ' h => ⟨fun j => ((w001928 j (k j)).2.2 _ (w916612 h j)).1,
        funext fun j => ?_⟩⟩
      show F.p (w571368 j (k j) (fun _ => ζ' j)) 0 = ζ' j
      rw [((w001928 j (k j)).2.2 _ (w916612 h j)).2]
    refine ⟨Fin N → Fin F.v957260, inferInstance, O, fun k ζ' j => w571368 j (k j) (fun _ => ζ' j), hO,
      w826106, w291618, fun k ζ' h => ?_, fun ζ' h => ?_⟩
    · have e : ∀ j, ∀ᶠ y in 𝓝[(v440608 F N).Ω] (fun j => w571368 j (k j) (fun _ => ζ' j)),
          w571368 j (k j) (F.p (y j)) = y j := by
        intro j
        have t : Tendsto (fun y : Fin N → Y => y j)
            (𝓝[(v440608 F N).Ω] (fun j => w571368 j (k j) (fun _ => ζ' j)))
            (𝓝[F.Ω] (w571368 j (k j) (fun _ => ζ' j))) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuous_apply j).tendsto _).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun y hy => hy j⟩
        exact t.eventually (hFi _ _ (w001928 j (k j)) _ (w916612 h j))
      filter_upwards [eventually_all.2 e] with y hy
      funext j
      show w571368 j (k j) (fun _ => F.p (y j) 0) = y j
      rw [← w519557 F.p (y j)]
      exact hy j
    · refine ⟨fun k _ => (w291618 k).2.2 ζ' h, fun k _ k' _ e => funext fun j =>
        (hbF j _ (w916612 h j)).injOn (mem_univ _) (mem_univ _) (congrFun e j), fun y hy => ?_⟩
      have hp : (v440608 F N).p y = ζ' := hy.2
      have w931535 : ∀ j, y j ∈ F.v288850 (fun _ => ζ' j) := fun j => by
        refine ⟨hy.1 j, ?_⟩
        show F.p (y j) = fun _ => ζ' j
        rw [w519557 F.p (y j), ← hp]
        rfl
      choose k _ hk using fun j => (hbF j _ (w916612 h j)).surjOn (w931535 j)
      exact ⟨k, mem_univ _, funext hk⟩


theorem w408799 (l : v602443) {n : ℕ} {X : Type} [TopologicalSpace X] {U : w166840 X n}
    (hU : U.w169128) {G : X → ℝ≥0∞} (hG : ContinuousOn G U.Ω) :
    Measurable fun ξ => ∑' x : U.v288850 ξ, G x := by
  let : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := (l.mass n X U hU).1.2.2.2
  exact (h G (continuousOn_iff_continuous_domRestrict.mp hG).measurable).1

theorem w560748 {N : ℕ} (t : ℂ) (ζ : v506607 N) (z : B × (Fin N → Y)) :
    z ∈ (w683153 C T q N).v288850 (Fin.cons t ζ) ↔
      z.1 ∈ C.v288850 (fun _ => t) ∧ z.2 ∈ (v440608 (w363010 C T q z.1) N).v288850 ζ := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have w977972 : Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : v506607 (N + 1)) := h3
    rw [Fin.cons_inj] at w977972
    exact ⟨⟨h1, show C.p z.1 = fun _ => t by rw [w519557 C.p z.1, w977972.1]⟩, fun j => h2 j, w977972.2⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    refine ⟨⟨h1, fun j => h2 j⟩, ?_⟩
    show Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : v506607 (N + 1))
    rw [Fin.cons_inj]
    exact ⟨congrFun h3 0, h4⟩

theorem w105068 {N : ℕ} (t : ℂ) (ζ : v506607 N) (G : B × (Fin N → Y) → ℝ≥0∞) :
    ∑' z : (w683153 C T q N).v288850 (Fin.cons t ζ), G z =
      ∑' x : C.v288850 (fun _ => t), ∑' y : (v440608 (w363010 C T q x) N).v288850 ζ, G (x, y) := by
  let e : (w683153 C T q N).v288850 (Fin.cons t ζ) ≃
      Σ x : C.v288850 (fun _ => t), (v440608 (w363010 C T q x) N).v288850 ζ :=
    { toFun := fun z => ⟨⟨z.1.1, ((w560748 t ζ z.1).1 z.2).1⟩,
        ⟨z.1.2, ((w560748 t ζ z.1).1 z.2).2⟩⟩
      invFun := fun w => ⟨(w.1.1, w.2.1), (w560748 t ζ _).2 ⟨w.1.2, w.2.2⟩⟩
      left_inv := fun z => rfl
      right_inv := fun w => rfl }
  exact (e.symm.tsum_eq (fun z => G z)).symm.trans (ENNReal.tsum_sigma'
    (fun w : Σ x : C.v288850 (fun _ => t), (v440608 (w363010 C T q x) N).v288850 ζ => G (w.1.1, w.2.1)))

theorem w896052 (l : v602443) (hS : w686225 C T q) {N : ℕ}
    {G : B × (Fin N → Y) → ℝ≥0∞} (hG : ContinuousOn G (w683153 C T q N).Ω) (t : ℂ) :
    ∫⁻ ζ, ∑' z : (w683153 C T q N).v288850 (Fin.cons t ζ), G z =
      ∑' x : C.v288850 (fun _ => t), (v440608 (w363010 C T q x) N).v296260 fun y => G (x, y) := by
  have : Countable (C.v288850 fun _ => t) := (hS.1.2.2.2 _).countable.to_subtype
  have hm : ∀ x : C.v288850 (fun _ => t),
      AEMeasurable (fun ζ => ∑' y : (v440608 (w363010 C T q x) N).v288850 ζ, G (x, y)) := fun x =>
    (w408799 l (w791974 l (w021508 l hS x.2.1) N)
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨x.2.1, fun j => hy j⟩)).aemeasurable
  calc ∫⁻ ζ, ∑' z : (w683153 C T q N).v288850 (Fin.cons t ζ), G z
      = ∫⁻ ζ, ∑' x : C.v288850 (fun _ => t),
          ∑' y : (v440608 (w363010 C T q x) N).v288850 ζ, G (x, y) :=
        lintegral_congr fun ζ => w105068 t ζ G
    _ = _ := lintegral_tsum hm


theorem w901801 (l : v602443) (hS : w686225 C T q) (N : ℕ) {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (w683153 C T q N).Ω) :
    (w683153 C T q N).v296260 G =
      C.v296260 fun x => (v440608 (w363010 C T q x) N).v296260 fun y => G (x, y) := by
  set S : v506607 (N + 1) → ℝ≥0∞ := fun ξ => ∑' z : (w683153 C T q N).v288850 ξ, G z with w677583
  have hmeas : Measurable S := w408799 l (w145023 l hS N) hG
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have he : MeasurePreserving e (volume : Measure (v506607 (N + 1)))
      (volume : Measure (ℂ × v506607 N)) := volume_preserving_piFinSuccAbove (fun _ => ℂ) 0
  have hsymm : ∀ w : ℂ × v506607 N, e.symm w = Fin.cons w.1 w.2 := fun w => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  let e1 := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he1 : MeasurePreserving e1 (volume : Measure (v506607 1)) (volume : Measure ℂ) :=
    volume_preserving_funUnique (Fin 1) ℂ
  have h1 : (w683153 C T q N).v296260 G = ∫⁻ w : ℂ × v506607 N, S (e.symm w) :=
    (he.symm.lintegral_comp_emb e.symm.measurableEmbedding S).symm
  rw [h1, Measure.volume_eq_prod, lintegral_prod (fun w : ℂ × v506607 N => S (e.symm w))
    (hmeas.comp e.symm.measurable).aemeasurable]
  rw [w166840.v296260, ← he1.symm.lintegral_comp_emb e1.symm.measurableEmbedding]
  refine lintegral_congr fun t => ?_
  simp only [hsymm, w677583]
  exact w896052 l hS hG t

theorem w504885 {N : ℕ} (c : ℂ) (ζ : v506607 N) :
    ((w683153 C T q N).slice (Pi.single 0 c)).v288850 ζ =
      (w683153 C T q N).v288850 (Fin.cons c ζ) := by
  have key : ∀ v : v506607 (N + 1), v = Fin.cons c ζ ↔ v 0 = c ∧ Fin.tail v = ζ := fun v => by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, ht⟩
      rw [← Fin.cons_self_tail v, h0, ht]
  ext z
  simp only [w166840.v288850, w166840.slice, mem_inter_iff, mem_preimage, mem_singleton_iff,
    mem_ofPred_eq, key]
  simp [Fin.succ_ne_zero, and_assoc]

theorem w642512 (l : v602443) (hS : w686225 C T q) {N : ℕ} {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (w683153 C T q N).Ω) (x : B) :
    ((w683153 C T q N).slice (Pi.single 0 (C.p x 0))).v296260 G =
      ∑' x' : C.v288850 (C.p x), (v440608 (w363010 C T q x') N).v296260 fun y => G (x', y) := by
  have hf : C.v288850 (C.p x) = C.v288850 (fun _ => C.p x 0) := congrArg C.v288850 (w519557 C.p x)
  rw [hf]
  calc ((w683153 C T q N).slice (Pi.single 0 (C.p x 0))).v296260 G
      = ∫⁻ ζ, ∑' z : (w683153 C T q N).v288850 (Fin.cons (C.p x 0) ζ), G z :=
        lintegral_congr fun ζ => by rw [w504885]
    _ = _ := w896052 l hS hG (C.p x 0)

theorem w547178 (hS : w686225 C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω) :
    ((w683153 C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 := by
  obtain ⟨v, w573381⟩ : ∃ v : v506607 1, MvPolynomial.eval v (w363010 C T q x).Δ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hS.2.2.2.2 x hx (MvPolynomial.funext fun v => by rw [h v, map_zero])
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin N => v 0)) h0
  rw [w328206, map_zero, w439644] at h1
  rw [w085838] at w573381
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_) h1
  · simp only [Fin.cons_zero]
    rw [← w519557 C.p x]
    exact hS.1.2.1 x hx
  · simpa using w573381

theorem w354565 (l : v602443) (hS : w686225 C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω)
    {F : B × (Fin N → Y) → ℂ} (hF : (w683153 C T q N).w750543 F) :
    (v440608 (w363010 C T q x) N).w750543 fun y => F (x, y) := by
  have w721173 := ((l.slice N _ (w683153 C T q N) (w145023 l hS N)).2 _
    (w547178 hS hx)).2.2.1 F hF
  intro O σ hσ
  refine w721173 O (fun ζ => (x, σ ζ)) ⟨hσ.1, continuousOn_const.prodMk hσ.2.1, fun ζ hζ => ?_⟩
  refine ⟨⟨⟨hx, fun j => (hσ.2.2 ζ hζ).1 j⟩, ?_⟩, (hσ.2.2 ζ hζ).2⟩
  simp [w683153, Fin.succ_ne_zero]

theorem v044035 : w009065 := by
  intro l N B Y _ _ C T q hS
  exact ⟨w145023 l hS N, fun G hG => w901801 l hS N hG, fun x hx =>
    ⟨w021508 l hS hx, w791974 l (w021508 l hS hx) N, w547178 hS hx,
      fun F hF => w354565 l hS hx hF, fun G hG => w642512 l hS hG x⟩⟩

end w999511

theorem w999511 : w009065 := by
  exact w999511.v044035

end w439130.w705092.w303889
