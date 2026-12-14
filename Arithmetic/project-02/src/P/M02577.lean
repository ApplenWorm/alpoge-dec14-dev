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

namespace w143813

variable {Y : Type} [TopologicalSpace Y] {g : ℕ}

theorem w934644 {F : w166840 Y 1} {N : ℕ} {ξ : v506607 N} {y : Fin N → Y} :
    y ∈ (v440608 F N).v288850 ξ ↔ ∀ j, y j ∈ F.Ω ∧ F.p (y j) 0 = ξ j := by
  simp only [w166840.v288850, v440608, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    Set.mem_singleton_iff, funext_iff]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

theorem w439178 (ξ : v506607 1) : (fun _ : Fin 1 => ξ 0) = ξ :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem w558658 {F : w166840 Y 1} {t : ℂ} {x : Y} :
    x ∈ F.v288850 (fun _ => t) ↔ x ∈ F.Ω ∧ F.p x 0 = t := by
  simp only [w166840.v288850, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, congrFun h2 0⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← w439178 (F.p x), h2]⟩

theorem w288992 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) {x : Y} (hx : x ∈ F.Ω) :
    ∃ O τ, F.w166675 O τ ∧ F.p x ∈ O ∧ τ (F.p x) = x ∧
      ∀ᶠ x' in 𝓝[F.Ω] x, τ (F.p x') = x' := by
  obtain ⟨-, -, -, w000881, w938110, -⟩ := l.w793227 1 Y F hF
  obtain ⟨O, τ, hs, hO, hτ, -⟩ := (w938110 0).1 (fun O σ _ => differentiableOn_const 0) x hx
  refine ⟨O, τ, hs, hO, hτ, ?_⟩
  have := w000881 O τ hs (F.p x) hO
  rwa [hτ] at this

theorem w689600 {F : w166840 Y 1} {N : ℕ} {w848696 : Set (v506607 1)} {τ : v506607 1 → Y}
    {O : Set (v506607 N)} {σ : v506607 N → Fin N → Y} (h₀ : F.w166675 w848696 τ)
    (h : (v440608 F N).w166675 O σ) :
    (v440608 F (N + 1)).w166675 {ξ | (fun _ => ξ 0) ∈ w848696 ∧ Fin.tail ξ ∈ O}
      (fun ξ => Fin.cons (τ fun _ => ξ 0) (σ (Fin.tail ξ))) := by
  have hc0 : Continuous fun ξ : v506607 (N + 1) => (fun _ : Fin 1 => ξ 0) :=
    continuous_pi fun _ => continuous_apply 0
  have hct : Continuous fun ξ : v506607 (N + 1) => Fin.tail ξ :=
    continuous_pi fun j => continuous_apply j.succ
  refine ⟨(h₀.1.preimage hc0).inter (h.1.preimage hct), ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · have := h₀.2.1.comp hc0.continuousOn
        (s := {ξ : v506607 (N + 1) | (fun _ => ξ 0) ∈ w848696 ∧ Fin.tail ξ ∈ O}) (fun ξ hξ => hξ.1)
      simpa [Function.comp_def] using this
    · simpa using (continuousOn_pi.1 (h.2.1.comp hct.continuousOn (fun ξ hξ => hξ.2))) k
  · intro ξ hξ
    have h0 := h₀.2.2 _ hξ.1
    have h1 := h.2.2 _ hξ.2
    simp only [v440608, Set.mem_ofPred_eq] at h1 ⊢
    refine ⟨fun j => Fin.cases h0.1 (fun k => h1.1 k) j,
      funext fun j => Fin.cases ?_ (fun k => ?_) j⟩
    · simp [h0.2]
    · simpa [Fin.tail] using congrFun h1.2 k


theorem w850036 (F : w166840 Y 1) (x : Y) : (fun _ : Fin 1 => F.p x 0) = F.p x := w439178 _

theorem w070034 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) (N : ℕ) :
    ContinuousOn (v440608 F N).p (v440608 F N).Ω := by
  obtain ⟨hpc, -⟩ := l.w793227 1 Y F hF
  refine continuousOn_pi.2 fun j => ?_
  exact (continuous_apply 0).comp_continuousOn
    (hpc.comp (continuous_apply j).continuousOn fun y hy => hy j)

theorem w634692 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) :
    ∀ (N : ℕ) (y : Fin N → Y), y ∈ (v440608 F N).Ω → ∃ O σ, (v440608 F N).w166675 O σ ∧
      (v440608 F N).p y ∈ O ∧ σ ((v440608 F N).p y) = y ∧
      ∀ᶠ y' in 𝓝[(v440608 F N).Ω] y, σ ((v440608 F N).p y') = y'
  | 0, y, _ => ⟨univ, fun _ => y, ⟨isOpen_univ, continuousOn_const,
      fun _ _ => ⟨fun j => j.elim0, Subsingleton.elim _ _⟩⟩, trivial, rfl,
      Eventually.of_forall fun _ => Subsingleton.elim _ _⟩
  | N + 1, y, hy => by
    obtain ⟨w848696, τ, h₀, w474133, hτ, w933932⟩ := w288992 l hF (hy 0)
    obtain ⟨O, σ, h, hO, hσ, w000881⟩ := w634692 l hF N (Fin.tail y) (fun j => hy j.succ)
    have hp0 : ∀ y' : Fin (N + 1) → Y, (fun _ : Fin 1 => (v440608 F (N + 1)).p y' 0) = F.p (y' 0) :=
      fun y' => w850036 F (y' 0)
    have w167635 : ∀ y' : Fin (N + 1) → Y, Fin.tail ((v440608 F (N + 1)).p y') =
      (v440608 F N).p (Fin.tail y') := fun _ => rfl
    refine ⟨_, _, w689600 h₀ h, ⟨by rw [hp0]; exact w474133, by rw [w167635]; exact hO⟩, ?_, ?_⟩
    · simp only [hp0, w167635, hτ, hσ, Fin.cons_self_tail]
    · have t0 : Tendsto (fun y' : Fin (N + 1) → Y => y' 0) (𝓝[(v440608 F (N + 1)).Ω] y)
          (𝓝[F.Ω] (y 0)) :=
        (continuous_apply 0).continuousWithinAt.tendsto_nhdsWithin fun y' hy' => hy' 0
      have tt : Tendsto (fun y' : Fin (N + 1) → Y => Fin.tail y') (𝓝[(v440608 F (N + 1)).Ω] y)
          (𝓝[(v440608 F N).Ω] (Fin.tail y)) :=
        (continuous_pi fun j => continuous_apply j.succ).continuousWithinAt.tendsto_nhdsWithin
          fun y' hy' j => hy' j.succ
      filter_upwards [t0.eventually w933932, tt.eventually w000881] with y' h1 h2
      simp only [hp0, w167635, h1, h2, Fin.cons_self_tail]

theorem w791759 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) {N : ℕ}
    {G : (Fin N → Y) → ℂ} (hG : (v440608 F N).w750543 G) : ContinuousOn G (v440608 F N).Ω := by
  intro y hy
  obtain ⟨O, σ, hs, hO, hσ, w000881⟩ := w634692 l hF N y hy
  have hc : ContinuousAt (G ∘ σ) ((v440608 F N).p y) :=
    (hG O σ hs).continuousOn.continuousAt (hs.1.mem_nhds hO)
  have := hc.comp_continuousWithinAt (w070034 l hF N y hy)
  refine this.congr_of_eventuallyEq (w000881.mono fun y' h => ?_) ?_
  · simp [h]
  · simp [hσ]

theorem w854739 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {ι : Type}
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i, U.w750543 (f i)) : U.w750543 fun x => ∑ i ∈ s, f i x :=
  fun O σ h => by
    have : (fun x => ∑ i ∈ s, f i x) ∘ σ = fun ξ => ∑ i ∈ s, (f i ∘ σ) ξ := rfl
    rw [this]; exact DifferentiableOn.fun_sum fun i _ => hf i O σ h

theorem w772980 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {f g : X → ℂ}
    (hf : U.w750543 f) (hg : U.w750543 g) : U.w750543 fun x => f x * g x :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

theorem w244508 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} (c : ℂ) :
    U.w750543 fun _ => c := fun _ _ _ => differentiableOn_const c

theorem w340370 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {f g : X → ℂ}
    (hf : U.w750543 f) (hg : U.w750543 g) : U.w750543 fun x => f x - g x :=
  fun O σ h => (hf O σ h).sub (hg O σ h)

theorem w719809 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (v440608 F (N + 1)).w750543 G) {y' : Fin N → Y}
    (hy' : y' ∈ (v440608 F N).Ω) : F.w750543 fun w253539 => G (Fin.cons w253539 y') := by
  intro w848696 τ h₀
  obtain ⟨O, σ, h, hO, hσ, -⟩ := w634692 l hF N y' hy'
  have hd := hG _ _ (w689600 h₀ h)
  let L : v506607 1 → v506607 (N + 1) := fun ξ => Fin.cons (ξ 0) ((v440608 F N).p y')
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 1 => ℂ) 0
    · simp [L]
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, w439178]
    exact ⟨hξ, hO⟩
  · simp [L, w439178, hσ]

theorem w619300 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (v440608 F (N + 1)).w750543 G) {z : Y} (hz : z ∈ F.Ω) :
    (v440608 F N).w750543 fun y' => G (Fin.cons z y') := by
  intro O σ h
  obtain ⟨w848696, τ, h₀, w474133, hτ, -⟩ := w288992 l hF hz
  have hd := hG _ _ (w689600 h₀ h)
  let L : v506607 N → v506607 (N + 1) := fun ξ => Fin.cons (F.p z 0) ξ
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simp [L]
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin N => ℂ) k
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, w850036]
    exact ⟨w474133, hξ⟩
  · simp [L, w850036, hτ]


theorem w859582 {F : w166840 Y 1} (hF : F.w169128) (N : ℕ) (ξ : v506607 N) :
    ((v440608 F N).v288850 ξ).Finite := by
  refine (Set.Finite.pi (t := fun j => F.v288850 (fun _ => ξ j)) fun j => hF.2.2.2 _).subset ?_
  intro y hy
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  intro j
  exact w558658.2 (w934644.1 hy j)

theorem w720225 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) {f : Y → ℝ≥0∞}
    (hf : ContinuousOn f F.Ω) : Measurable fun ξ : v506607 1 => ∑' x : F.v288850 ξ, f x := by
  obtain ⟨⟨-, -, -, hμ⟩, -⟩ := l.mass 1 Y F hF
  let _ : MeasurableSpace F.Ω := borel F.Ω
  have _ : BorelSpace F.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := hμ
  exact (h f hf.domRestrict.measurable).1

theorem w859221 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) (N : ℕ)
    {g : (Fin N → Y) → ℝ≥0∞} (hg : ContinuousOn g (v440608 F N).Ω) :
    Measurable fun ξ : v506607 N => ∑' y : (v440608 F N).v288850 ξ, g y := by
  classical
  obtain ⟨-, -, hconv, -⟩ := l.w793227 1 Y F hF
  set V : Set (v506607 N) := {ξ | ∀ j, MvPolynomial.eval (fun _ => ξ j) F.Δ ≠ 0} with w885043
  have hD : IsOpen {η : v506607 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval F.Δ) continuous_const
  have hcj : ∀ j : Fin N, Continuous fun ξ : v506607 N => (fun _ : Fin 1 => ξ j) :=
    fun j => continuous_pi fun _ => continuous_apply j
  have hV : IsOpen V := by
    have : V = ⋂ j, (fun ξ : v506607 N => (fun _ : Fin 1 => ξ j)) ⁻¹'
        {η : v506607 1 | MvPolynomial.eval η F.Δ ≠ 0} := by
      ext ξ; simp [w885043]
    rw [this]; exact isOpen_iInter_of_finite fun j => hD.preimage (hcj j)
  set Φ := fun ξ : v506607 N => ∑' y : (v440608 F N).v288850 ξ, g y
  have hoff : ∀ ξ ∉ V, Φ ξ = 0 := by
    intro ξ hξ
    simp only [w885043, Set.mem_ofPred_eq, not_forall, not_not] at hξ
    obtain ⟨j, hj⟩ := hξ
    refine ENNReal.tsum_eq_zero.2 fun y => absurd hj ?_
    have := w934644.1 y.2 j
    rw [← this.2, w850036]
    exact hF.2.1 _ this.1
  have hon : ContinuousOn Φ V := by
    refine continuousOn_of_locally_continuousOn fun ξ hξ => ?_
    have hr : ∀ j, ∃ r > 0, ball (fun _ : Fin 1 => ξ j) r ⊆
        {η : v506607 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
      fun j => Metric.isOpen_iff.1 hD _ (hξ j)
    choose r hr0 w288570 using hr
    have hs : ∀ j, ∃ σ : Fin F.v957260 → v506607 1 → Y,
        (∀ i, F.w166675 (ball (fun _ => ξ j) (r j)) (σ i)) ∧
        ∀ η ∈ ball (fun _ : Fin 1 => ξ j) (r j), BijOn (fun i => σ i η) univ (F.v288850 η) :=
      fun j => hconv _ isOpen_ball (convex_ball _ _) fun η hη => w288570 j hη
    choose σ hσ hbij using hs
    set t : Set (v506607 N) := {η | ∀ j, (fun _ : Fin 1 => η j) ∈ ball (fun _ : Fin 1 => ξ j) (r j)}
      with w709570
    have ht : IsOpen t := by
      have : t = ⋂ j, (fun η : v506607 N => (fun _ : Fin 1 => η j)) ⁻¹'
          ball (fun _ : Fin 1 => ξ j) (r j) := by
        ext η; simp [w709570]
      rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_ball.preimage (hcj j)
    have w532001 : ξ ∈ t := fun j => mem_ball_self (hr0 j)
    refine ⟨t, ht, w532001, ?_⟩
    have heq : ∀ η ∈ t, Φ η = ∑ K : Fin N → Fin F.v957260,
        g (fun j => σ j (K j) (fun _ => η j)) := by
      intro η hη
      have hmem : ∀ K : Fin N → Fin F.v957260,
          (fun j => σ j (K j) (fun _ => η j)) ∈ (v440608 F N).v288850 η := by
        intro K
        refine w934644.2 fun j => ?_
        exact w558658.1 ((hbij j _ (hη j)).mapsTo (Set.mem_univ (K j)))
      let e : (Fin N → Fin F.v957260) → (v440608 F N).v288850 η := fun K => ⟨_, hmem K⟩
      have he : Function.Bijective e := by
        constructor
        · intro K K' hK
          funext j
          exact (hbij j _ (hη j)).injOn (Set.mem_univ _) (Set.mem_univ _)
            (congrFun (congrArg Subtype.val hK) j)
        · intro y
          have : ∀ j, ∃ k, σ j k (fun _ => η j) = y.1 j := by
            intro j
            obtain ⟨k, -, hk⟩ := (hbij j _ (hη j)).surjOn (w558658.2 (w934644.1 y.2 j))
            exact ⟨k, hk⟩
          choose K hK using this
          exact ⟨K, Subtype.ext (funext hK)⟩
      show ∑' y : (v440608 F N).v288850 η, g y = _
      rw [← (Equiv.ofBijective e he).tsum_eq, tsum_fintype]
      rfl
    refine ContinuousOn.congr ?_ fun η hη => heq η hη.2
    refine (continuousOn_finsetSum _ fun K _ => ?_).mono Set.inter_subset_right
    refine hg.comp (continuousOn_pi.2 fun j => ?_) ?_
    · exact (hσ j (K j)).2.1.comp (hcj j).continuousOn (s := t) fun η hη => hη j
    · intro η hη j
      exact ((hσ j (K j)).2.2 _ (hη j)).1
  have : Φ = V.piecewise Φ 0 := by
    funext ξ
    by_cases h : ξ ∈ V
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h, hoff ξ h]
  show Measurable Φ
  rw [this]
  exact hon.measurable_piecewise continuousOn_const hV.measurableSet


theorem w519785 (F : w166840 Y 1) (N : ℕ) (t : ℂ) (ξ : v506607 N)
    (g : (Fin (N + 1) → Y) → ℝ≥0∞) :
    ∑' y : (v440608 F (N + 1)).v288850 (Fin.cons t ξ), g y =
      ∑' y' : (v440608 F N).v288850 ξ, ∑' w253539 : F.v288850 (fun _ => t), g (Fin.cons w253539 y') := by
  let e : F.v288850 (fun _ => t) × (v440608 F N).v288850 ξ ≃ (v440608 F (N + 1)).v288850 (Fin.cons t ξ) :=
    { toFun := fun p => ⟨Fin.cons p.1.1 p.2.1, w934644.2 fun j => Fin.cases
        (by simpa using w558658.1 p.1.2) (fun k => by simpa using w934644.1 p.2.2 k) j⟩
      invFun := fun y => (⟨y.1 0, w558658.2 (by simpa using w934644.1 y.2 0)⟩,
        ⟨Fin.tail y.1, w934644.2 fun k => by simpa [Fin.tail] using w934644.1 y.2 k.succ⟩)
      left_inv := fun p => by ext <;> simp
      right_inv := fun y => by ext1; simp }
  rw [← e.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  rfl

theorem w189011 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) (N : ℕ)
    {g : (Fin (N + 1) → Y) → ℝ≥0∞} (hg : ContinuousOn g (v440608 F (N + 1)).Ω) :
    Measurable (fun ξ : v506607 N => ∑' y' : (v440608 F N).v288850 ξ,
      F.v296260 fun w253539 => g (Fin.cons w253539 y')) ∧
    (v440608 F (N + 1)).v296260 g =
      ∫⁻ ξ, ∑' y' : (v440608 F N).v288850 ξ, F.v296260 fun w253539 => g (Fin.cons w253539 y') := by
  have hΦ := w859221 l hF (N + 1) hg
  set Φ := fun ξ : v506607 (N + 1) => ∑' y : (v440608 F (N + 1)).v288850 ξ, g y with w149044
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have hmp : MeasurePreserving e.symm ((volume : Measure ℂ).prod (volume : Measure (v506607 N)))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0).symm
  have he : ∀ t w005195, e.symm (t, w005195) = Fin.cons t w005195 := fun t w005195 => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hfu := volume_preserving_funUnique (Fin 1) ℂ
  have w660186 : ∀ w005195, ∫⁻ t, Φ (e.symm (t, w005195)) =
      ∑' y' : (v440608 F N).v288850 w005195, F.v296260 fun w253539 => g (Fin.cons w253539 y') := by
    intro w005195
    have : Countable ((v440608 F N).v288850 w005195) := (w859582 hF N w005195).countable.to_subtype
    simp_rw [he, w149044, w519785]
    have hmeas : ∀ y' : (v440608 F N).v288850 w005195,
        Measurable fun ξ : v506607 1 => ∑' w253539 : F.v288850 ξ, g (Fin.cons w253539 y'.1) := by
      intro y'
      have hcons : Continuous fun w253539 : Y => (Fin.cons w253539 y'.1 : Fin (N + 1) → Y) :=
        continuous_pi fun j =>
          Fin.cases (by simpa using continuous_id') (fun k => by simpa using continuous_const) j
      exact w720225 l hF (f := fun w253539 => g (Fin.cons w253539 y'.1)) (hg.comp hcons.continuousOn
        fun w253539 hy0 => show ∀ j, _ ∈ F.Ω from fun j =>
          Fin.cases (by simpa using hy0) (fun k => by simpa using (w934644.1 y'.2 k).1) j)
    have hc : Measurable fun t : ℂ => (fun _ : Fin 1 => t) :=
      (continuous_pi fun _ => continuous_id).measurable
    rw [lintegral_tsum (f := fun (y' : (v440608 F N).v288850 w005195) (t : ℂ) =>
      ∑' w253539 : F.v288850 (fun _ => t), g (Fin.cons w253539 y'.1))
      fun y' => ((hmeas y').comp hc).aemeasurable]
    congr 1; funext y'
    unfold w166840.v296260
    rw [← hfu.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding]
    congr 1; funext ξ
    rw [show (fun _ : Fin 1 => (MeasurableEquiv.funUnique (Fin 1) ℂ) ξ) = ξ from w439178 ξ]
  refine ⟨?_, ?_⟩
  · have := (hΦ.comp e.symm.measurable).lintegral_prod_left' (μ := (volume : Measure ℂ))
    simpa only [Function.comp_def, w660186] using this
  · have h1 : (v440608 F (N + 1)).v296260 g = ∫⁻ ξ, Φ ξ := rfl
    rw [h1, ← hmp.lintegral_comp_emb e.symm.measurableEmbedding Φ,
      lintegral_prod_symm' (fun z => Φ (e.symm z)) (hΦ.comp e.symm.measurable)]
    congr 1; funext w005195
    exact w660186 w005195


theorem w143276 (F : w166840 Y 1) (f : (Fin 0 → Y) → ℝ≥0∞) :
    (v440608 F 0).v296260 f = f default := by
  have hs : ∀ ξ : v506607 0, (v440608 F 0).v288850 ξ = univ := fun ξ => by
    ext y; simp [w934644]
  unfold w166840.v296260
  simp only [tsum_subtype, hs, Set.indicator_univ, tsum_fintype, Fintype.sum_unique]
  rw [lintegral_const]
  simp [volume_pi]

theorem w922756 {X : Type} {n : ℕ} {U : w166840 X n} {f f' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = f' x) : U.v296260 f = U.v296260 f' := by
  unfold w166840.v296260
  congr 1; funext ξ; congr 1; funext x; exact h x.1 x.2.1

theorem w411787 {ι : Type} [Fintype ι] (c : ι → ℂ) :
    ENNReal.ofReal (w142498 c) = ∑ i, ‖c i‖ₑ ^ 2 := by
  unfold w142498
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  congr 1; funext i
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem w438809 (c : Fin g → ℂ) :
    (star c ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℂ).mulVec c).re = w142498 c := by
  rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, w142498]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem w825620 {F : w166840 Y 1} {h : Fin g → Y → ℂ} (hb : w153010 F h 1) (c : Fin g → ℂ) :
    F.v296260 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (w142498 c) := by
  rw [hb.2.2.2 c, w438809]

theorem w605774 {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => ‖f x‖ₑ ^ 2) s :=
  (ENNReal.continuous_pow 2).comp_continuousOn hf.enorm

theorem w936163 {F : w166840 Y 1} {h : Fin g → Y → ℂ} (hh : ∀ i, ContinuousOn (h i) F.Ω)
    (N : ℕ) (d : (Fin N → Fin g) → ℂ) :
    ContinuousOn (fun y : Fin N → Y => ∑ I, d I * ∏ j, h (I j) (y j)) (v440608 F N).Ω :=
  continuousOn_finsetSum _ fun I _ => continuousOn_const.mul (continuousOn_finsetProd _ fun j _ =>
    (hh (I j)).comp (continuous_apply j).continuousOn fun _ hy => hy j)

theorem v609140 {M : Type} [AddCommMonoid M] {N : ℕ} (f : (Fin (N + 1) → Fin g) → M) :
    ∑ I, f I = ∑ i, ∑ I' : Fin N → Fin g, f (Fin.cons i I') := by
  rw [← (Fin.consEquiv fun _ => Fin g).sum_comp, Fintype.sum_prod_type]; rfl

theorem v891008 {N : ℕ} (h : Fin g → Y → ℂ) (d : (Fin (N + 1) → Fin g) → ℂ) (w253539 : Y)
    (y' : Fin N → Y) :
    ∑ I, d I * ∏ j, h (I j) ((Fin.cons w253539 y' : Fin (N + 1) → Y) j) =
      ∑ i, (∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j)) * h i w253539 := by
  rw [v609140]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

theorem w638391 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) {h : Fin g → Y → ℂ}
    (hb : w153010 F h 1) : ∀ (N : ℕ) (d : (Fin N → Fin g) → ℂ),
    (v440608 F N).v296260 (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) = ENNReal.ofReal (w142498 d)
  | 0, d => by
    rw [w143276, w411787]
    simp
  | N + 1, d => by
    have hh : ∀ i, ContinuousOn (h i) F.Ω := fun i =>
      (l.w793227 1 Y F hF).2.2.2.2.2.1 (h i) (hb.2.1 i)
    rw [(w189011 l hF N (w605774 (w936163 hh (N + 1) d))).2]
    set c : Fin g → (Fin N → Y) → ℂ := fun i y' =>
      ∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j) with w839225
    have w660186 : ∀ y' : Fin N → Y,
        F.v296260 (fun w253539 => ‖∑ I, d I * ∏ j, h (I j) ((Fin.cons w253539 y' : Fin (N + 1) → Y) j)‖ₑ ^ 2)
          = ∑ i, ‖c i y'‖ₑ ^ 2 := by
      intro y'
      simp only [v891008]
      rw [← w411787, ← w825620 hb]
    simp only [w660186]
    have hswap : ∀ ξ : v506607 N, ∑' y' : (v440608 F N).v288850 ξ, ∑ i, ‖c i y'‖ₑ ^ 2 =
        ∑ i, ∑' y' : (v440608 F N).v288850 ξ, ‖c i y'‖ₑ ^ 2 := fun ξ =>
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    simp only [hswap]
    rw [lintegral_finsetSum _ fun i _ =>
      w859221 l hF N (w605774 (w936163 hh N fun I' => d (Fin.cons i I')))]
    have hi : ∀ i, ∫⁻ ξ, ∑' y' : (v440608 F N).v288850 ξ, ‖c i y'‖ₑ ^ 2 =
        ENNReal.ofReal (w142498 fun I' => d (Fin.cons i I')) := fun i =>
      w638391 l hF hb N fun I' => d (Fin.cons i I')
    refine (Finset.sum_congr rfl fun i _ => hi i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i => w142498 fun I' => d (Fin.cons i I'))
      fun i _ => by unfold w142498; positivity]
    congr 1
    unfold w142498
    rw [v609140]


theorem v255836 {F : w166840 Y 1} {h : Fin g → Y → ℂ} (hb : w153010 F h 1) (c : Fin g → ℂ)
    (hc : ∀ y ∈ F.Ω, ∑ i, c i * h i y = 0) : c = 0 := by
  have h0 : F.v296260 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = 0 := by
    rw [w922756 (f' := fun _ => 0) fun y hy => by simp [hc y hy]]
    simp [w166840.v296260]
  rw [w825620 hb, ENNReal.ofReal_eq_zero] at h0
  unfold w142498 at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖c i‖)).1
    (le_antisymm h0 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  funext i
  simpa using h1 i (Finset.mem_univ i)

theorem v566686 {F : w166840 Y 1} {h : Fin g → Y → ℂ} (hb : w153010 F h 1) :
    ∃ (k : ℕ) (z : Fin k → Y), (∀ m, z m ∈ F.Ω) ∧
      ∀ c : Fin g → ℂ, (∀ m, ∑ i, c i * h i (z m) = 0) → c = 0 := by
  classical
  let φ : F.Ω → (Fin g → ℂ) := fun y i => h i y
  obtain ⟨b, w418262, w477261, hli⟩ := exists_linearIndependent ℂ (Set.range φ)
  have : Finite b := hli.finite
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  have hy : ∀ m : Fin k, ∃ y : F.Ω, φ y = (e.symm m).1 := fun m => w418262 (e.symm m).2
  choose y hy using hy
  refine ⟨k, fun m => (y m).1, fun m => (y m).2, fun c hc => v255836 hb c fun x hx => ?_⟩
  have w055743 : ∀ v ∈ b, c ⬝ᵥ v = 0 := by
    intro v w573381
    have h1 := hc (e ⟨v, w573381⟩)
    have h2 := hy (e ⟨v, w573381⟩)
    rw [Equiv.symm_apply_apply] at h2
    have h2' : φ (y (e ⟨v, w573381⟩)) = v := h2
    rw [← h2']
    exact h1
  have w217862 : ∀ v ∈ Submodule.span ℂ b, c ⬝ᵥ v = 0 := by
    intro v w573381
    induction w573381 using Submodule.span_induction with
    | mem x hx => exact w055743 x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have hφ : φ ⟨x, hx⟩ ∈ Submodule.span ℂ b := by
    rw [w477261]; exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  exact w217862 _ hφ

theorem w181138 (l : v602443) {F : w166840 Y 1} (hF : F.w169128) {h : Fin g → Y → ℂ}
    (hb : w153010 F h 1) : ∀ (N : ℕ) (G : (Fin N → Y) → ℂ), (v440608 F N).w750543 G →
    (v440608 F N).v296260 (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
    ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (v440608 F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)
  | 0, G, _, _ => ⟨fun _ => G default, fun y _ => by simp [Subsingleton.elim y default]⟩
  | N + 1, G, hG, hm => by
    classical
    obtain ⟨k, z, hz, hzi⟩ := v566686 hb
    let E : (Fin g → ℂ) →ₗ[ℂ] (Fin k → ℂ) := Matrix.mulVecLin (Matrix.of fun m i => h i (z m))
    have w960514 : ∀ c m, E c m = ∑ i, c i * h i (z m) := fun c m => by
      simp [E, Matrix.mulVec, dotProduct, mul_comm]
    have hE : LinearMap.ker E = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      exact hzi c fun m => by rw [← w960514, hc]; rfl
    obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective hE
    let A : Fin g → Fin k → ℂ := fun i m => L (fun j => if m = j then 1 else 0) i
    have w569935 : ∀ w i, L w i = ∑ m, A i m * w m := by
      intro w i
      rw [LinearMap.pi_apply_eq_sum_univ L w]
      simp [A, Finset.sum_apply, mul_comm]
    let c : Fin g → (Fin N → Y) → ℂ := fun i y' => ∑ m, A i m * G (Fin.cons (z m) y')
    have w916902 : ∀ y', (fun i => c i y') = L (fun m => G (Fin.cons (z m) y')) :=
      fun y' => funext fun i => (w569935 _ i).symm
    have w592781 : ∀ i, (v440608 F N).w750543 (c i) := fun i =>
      w854739 _ fun m => w772980 (w244508 _) (w619300 l hF hG (hz m))
    have w568790 : ContinuousOn (fun y => ‖G y‖ₑ ^ 2) (v440608 F (N + 1)).Ω :=
      w605774 (w791759 l hF hG)
    obtain ⟨hmeas, w687821⟩ := w189011 l hF N w568790
    rw [w687821] at hm
    have hae := ae_lt_top' hmeas.aemeasurable hm.ne
    have w926297 : ∀ y' : Fin N → Y, y' ∈ (v440608 F N).Ω →
        F.v296260 (fun w253539 => ‖G (Fin.cons w253539 y')‖ₑ ^ 2) < ⊤ →
        ∀ w253539 ∈ F.Ω, G (Fin.cons w253539 y') = ∑ i, c i y' * h i w253539 := by
      intro y' hy' hfin
      let f : Y → ℂ := fun w253539 => if w253539 ∈ F.Ω then G (Fin.cons w253539 y') else 0
      have hf : f ∈ F.v179057 0 := by
        refine ⟨fun O τ hτ => ?_, fun w253539 hy0 => by simp [f, hy0], ?_⟩
        · refine (w719809 l hF hG hy' O τ hτ).congr fun ξ hξ => ?_
          simp [f, (hτ.2.2 ξ hξ).1]
        · simp only [Pi.zero_apply, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
          refine lt_of_le_of_lt (le_of_eq ?_) hfin
          exact w922756 fun x hx => by simp [f, hx]
      obtain ⟨c', hc'⟩ := hb.2.2.1 f hf
      have w107972 : (fun m => G (Fin.cons (z m) y')) = E c' := by
        funext m
        have := hc' (z m) (hz m)
        simp only [f, hz m, ite_true] at this
        rw [this, w960514]
      have hcc : (fun i => c i y') = c' := by
        rw [w916902, w107972, ← LinearMap.comp_apply, hL, LinearMap.id_apply]
      intro w253539 hy0
      have := hc' w253539 hy0
      simp only [f, hy0, ite_true] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [← congrFun hcc i]
    have w264725 : ∀ y' ∈ (v440608 F N).Ω, ∀ w253539 ∈ F.Ω, G (Fin.cons w253539 y') = ∑ i, c i y' * h i w253539 := by
      intro y' hy' w253539 hy0
      let D : (Fin N → Y) → ℂ := fun y' => G (Fin.cons w253539 y') - ∑ i, c i y' * h i w253539
      have hD : (v440608 F N).w750543 D :=
        w340370 (w619300 l hF hG hy0) (w854739 _ fun i => w772980 (w592781 i) (w244508 _))
      obtain ⟨O, σ, hs, hO, hσ, -⟩ := w634692 l hF N y' hy'
      have hcont : ContinuousOn (D ∘ σ) O := (hD O σ hs).continuousOn
      set S := {ξ : v506607 N | ∑' y' : (v440608 F N).v288850 ξ,
        F.v296260 (fun w253539 => ‖G (Fin.cons w253539 y')‖ₑ ^ 2) < ⊤} with w677583
      have w579418 : ∀ ξ ∈ O ∩ S, (D ∘ σ) ξ = 0 := by
        rintro ξ ⟨w509855, hξ⟩
        have hmem : σ ξ ∈ (v440608 F N).v288850 ξ := ⟨(hs.2.2 ξ w509855).1, (hs.2.2 ξ w509855).2⟩
        have hfin : F.v296260 (fun w253539 => ‖G (Fin.cons w253539 (σ ξ))‖ₑ ^ 2) < ⊤ :=
          lt_of_le_of_lt (ENNReal.le_tsum (f := fun y' : (v440608 F N).v288850 ξ =>
            F.v296260 fun w253539 => ‖G (Fin.cons w253539 y'.1)‖ₑ ^ 2) ⟨σ ξ, hmem⟩) hξ
        simp [D, w926297 (σ ξ) (hs.2.2 ξ w509855).1 hfin w253539 hy0]
      have w692779 : Dense S := Measure.dense_of_ae hae
      have w005232 : (v440608 F N).p y' ∈ closure (O ∩ S) := w692779.open_subset_closure_inter hs.1 hO
      have h1 := ((hcont _ hO).mono Set.inter_subset_left).mem_closure_image w005232
      have h2 : (D ∘ σ) '' (O ∩ S) ⊆ {0} := by
        rintro _ ⟨ξ, hξ, rfl⟩; exact w579418 ξ hξ
      have h3 := closure_mono h2 h1
      rw [closure_singleton, Set.mem_singleton_iff, Function.comp_apply, hσ] at h3
      exact sub_eq_zero.1 h3
    have w672386 : ∀ i, (v440608 F N).v296260 (fun y' => ‖c i y'‖ₑ ^ 2) < ⊤ := by
      intro i
      refine lt_of_le_of_lt ?_ hm
      show ∫⁻ ξ, ∑' y' : (v440608 F N).v288850 ξ, ‖c i y'‖ₑ ^ 2 ≤ _
      refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun y' => ?_
      have hy' : y'.1 ∈ (v440608 F N).Ω := fun j => (w934644.1 y'.2 j).1
      rw [w922756 (f' := fun w253539 => ‖∑ i, c i y'.1 * h i w253539‖ₑ ^ 2)
        fun w253539 hy0 => by rw [w264725 _ hy' _ hy0], w825620 hb, w411787]
      exact Finset.single_le_sum (f := fun i => ‖c i y'.1‖ₑ ^ 2) (fun _ _ => bot_le)
        (Finset.mem_univ i)
    choose w396367 w223204 using fun i => w181138 l hF hb N (c i) (w592781 i) (w672386 i)
    refine ⟨fun I => w396367 (I 0) (Fin.tail I), fun y hy => ?_⟩
    have hy' : Fin.tail y ∈ (v440608 F N).Ω := fun j => hy j.succ
    rw [← Fin.cons_self_tail y, w264725 _ hy' _ (hy 0), v891008]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w223204 i _ hy']
    simp

end w143813

theorem w143813 : w764208 := by
  intro l g N Y _ F h hF hb
  exact ⟨w143813.w638391 l hF hb N,
    fun G hG hm => w143813.w181138 l hF hb N G hG hm⟩

end w439130.w705092.w303889
