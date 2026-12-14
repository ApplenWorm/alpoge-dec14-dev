import P.M17190
import P.M64955

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)
open w328691

private theorem w758794 {n : ℕ} {X : Type} (U : w166840 X n) {f g : X → ℂ} {ξ : v506607 n} {N : ℕ}
    (hf : U.w138053 f ξ N) (B : v506607 n → ℝ) (hB : ContinuousAt B ξ) (hg : ∀ y ∈ U.Ω, ‖g y‖ ≤ B (U.p y)) :
    U.w138053 (fun y => f y * g y) ξ N := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C * (|B ξ| + 1), ?_⟩
  have hB' : ∀ᶠ ζ in 𝓝 ξ, B ζ < |B ξ| + 1 :=
    hB.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))
  filter_upwards [hC, hB'] with ζ hζ w415921 y hy
  have h1 := hζ y hy
  have h2 : ‖g y‖ ≤ |B ξ| + 1 := by
    have := hg y hy.1
    rw [show U.p y = ζ from hy.2] at this
    linarith
  rw [norm_mul]
  calc ‖f y‖ * ‖g y‖ ≤ ‖f y‖ * (|B ξ| + 1) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ C * ‖ζ - ξ‖ ^ N * (|B ξ| + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C * (|B ξ| + 1) * ‖ζ - ξ‖ ^ N := by ring

private theorem w795623 {n : ℕ} {X : Type} (U : w166840 X n) {κ : Type} (t : Finset κ) (f : κ → X → ℂ)
    {ξ : v506607 n} {N : ℕ} (hf : ∀ i ∈ t, U.w138053 (f i) ξ N) :
    U.w138053 (fun y => ∑ i ∈ t, f i y) ξ N := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun ζ y _ => by simp⟩
  | insert a t ha ih =>
    obtain ⟨C, hC⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨D, hD⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with ζ hζ hζ' y hy
    rw [Finset.sum_insert ha]
    calc ‖f a y + ∑ i ∈ t, f i y‖ ≤ ‖f a y‖ + ‖∑ i ∈ t, f i y‖ := norm_add_le _ _
      _ ≤ C * ‖ζ - ξ‖ ^ N + D * ‖ζ - ξ‖ ^ N := add_le_add (hζ y hy) (hζ' y hy)
      _ = (C + D) * ‖ζ - ξ‖ ^ N := by ring

private theorem w720697 {n : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X n) {ι : Type} [Fintype ι]
    [DecidableEq ι] (O : Set (v506607 n)) (σ : ι → v506607 n → X) (hσ : ∀ b, U.w166675 O (σ b)) (ξ : v506607 n)
    (hξ : ξ ∈ O) (N : ℕ) (s : X → ℂ) (hs : U.w750543 s) (hs0 : ∀ b, s (σ b ξ) ≠ 0) (e : ι → X → ℂ)
    (he : ∀ a, U.w750543 (e a)) (he0 : ∀ a b, e a (σ b ξ) = if a = b then 1 else 0) (g : ι → w858932 n N → ℂ)
    (w573381 : U.w138053 (fun y => s y * ∑ a, e a y * ∑ α, g a α * w126989 α.1 (U.p y - ξ)) ξ N) :
    ∀ a α, g a α = 0 := by
  intro a α
  classical
  let c : ι → (Fin n →₀ ℕ) → ℂ := fun a β => if h : β ∈ w858932 n N then g a ⟨β, h⟩ else 0
  have hsum : ∀ a z, ∑ β ∈ w858932 n N, c a β * w126989 β z = ∑ β, g a β * w126989 β.1 z := by
    intro a z
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [c, β.2]
  suffices h : ∀ a, ∀ β ∈ w858932 n N, c a β = 0 by
    have := h a α.1 α.2
    simpa [c, α.2] using this
  intro a
  refine w982396 (c a) fun v => ?_
  rw [hsum]
  obtain ⟨C, hC⟩ := w573381
  let ℓ : ℂ → v506607 n := fun t => ξ + t • v
  have w033673 : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have w122429 : ℓ 0 = ξ := by simp [ℓ]
  have w890528 : Tendsto ℓ (𝓝 0) (𝓝 ξ) := w122429 ▸ w033673.tendsto 0
  have hO : ∀ᶠ t in 𝓝 (0 : ℂ), ℓ t ∈ O := w890528 (((hσ a).1).mem_nhds hξ)
  let q : ι → Polynomial ℂ := fun a =>
    ∑ β, Polynomial.C (g a β * w126989 β.1 v) * Polynomial.X ^ (∑ i, β.1 i)
  have w221290 : ∀ a t, (q a).eval t = ∑ β, g a β * w126989 β.1 (t • v) := by
    intro a t
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, w998527]
    exact Finset.sum_congr rfl fun β _ => by ring
  have hcont : ∀ (f : X → ℂ), U.w750543 f → ∀ b, ContinuousAt (fun t => f (σ b (ℓ t))) 0 := by
    intro f hf b
    have h1 : ContinuousAt (f ∘ σ b) ξ :=
      ((hf O (σ b) (hσ b)).continuousOn).continuousAt (((hσ b).1).mem_nhds hξ)
    exact h1.comp_of_eq w033673.continuousAt w122429
  have key := w244672 N q ?_ (fun b t => s (σ b (ℓ t))) (fun a b t => e a (σ b (ℓ t)))
    (fun b => hcont s hs b) (fun b => by simpa [w122429] using hs0 b) (fun a b => hcont (e a) (he a) b)
    (fun a b => by simpa [w122429] using he0 a b) ?_ a
  · have := congrArg (Polynomial.eval 1) key
    rw [w221290] at this
    simpa using this
  · intro a d hd
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun β _ => ?_
    have := (w214652 β.1).1 β.2
    simp [show d ≠ ∑ i, (β : Fin n →₀ ℕ) i by omega]
  · intro b
    refine ⟨C * ‖v‖ ^ N, ?_⟩
    filter_upwards [w890528.eventually hC, hO] with t ht w686547
    have hmem : σ b (ℓ t) ∈ U.v288850 (ℓ t) := ⟨((hσ b).2.2 _ w686547).1, ((hσ b).2.2 _ w686547).2⟩
    have hp : U.p (σ b (ℓ t)) - ξ = t • v := by
      rw [((hσ b).2.2 _ w686547).2]; simp [ℓ]
    have := ht _ hmem
    simp only [hp] at this
    have hlt : ℓ t - ξ = t • v := by simp [ℓ]
    rw [hlt, norm_smul, mul_pow] at this
    simp only [w221290]
    linarith

private theorem w276173 {n : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X n) {r : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] (N : ℕ) (ξ : Fin r → v506607 n) (O : Fin r → Set (v506607 n))
    (σ : Fin r → ι → v506607 n → X) (hσ : ∀ j b, U.w166675 (O j) (σ j b)) (hξ : ∀ j, ξ j ∈ O j)
    (s : Fin r → X → ℂ) (hs : ∀ j, U.w750543 (s j)) (hs0 : ∀ j b, s j (σ j b (ξ j)) ≠ 0)
    (w401429 : ∀ i j, i < j → U.w138053 (s j) (ξ i) N) (e : Fin r → ι → X → ℂ) (he : ∀ j a, U.w750543 (e j a))
    (he0 : ∀ j a b, e j a (σ j b (ξ j)) = if a = b then 1 else 0) (B : Fin r → ι → v506607 n → ℝ)
    (hB : ∀ j a, Continuous (B j a)) (heB : ∀ j a, ∀ y ∈ U.Ω, ‖e j a y‖ ≤ B j a (U.p y)) :
    LinearIndependent ℂ (fun x : Fin r × ι × w858932 n N =>
      fun y => s x.1 y * e x.1 x.2.1 y * w126989 x.2.2.1 (U.p y - ξ x.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set F : Fin r × ι × w858932 n N → X → ℂ :=
    fun x y => s x.1 y * e x.1 x.2.1 y * w126989 x.2.2.1 (U.p y - ξ x.1) with hF
  have hg' : ∀ y, ∑ x, g x * F x y = 0 := by
    intro y
    have := congrFun hg y
    simpa [Finset.sum_apply] using this
  suffices h : ∀ j : Fin r, ∀ a α, g (j, a, α) = 0 by
    intro x; exact h x.1 x.2.1 x.2.2
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  have hsplit : ∀ y, (∑ x, if x.1 = j then g x * F x y else 0) =
      -∑ x, if j < x.1 then g x * F x y else 0 := by
    intro y
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (hg' y)
    rcases lt_trichotomy x.1 j with h | h | h
    · have : g x = 0 := ih x.1 h x.2.1 x.2.2
      simp [this]
    · simp [h]
    · simp [h, h.ne']
  have hH : U.w138053 (fun y => ∑ x, if j < x.1 then g x * F x y else 0) (ξ j) N := by
    refine w795623 U _ _ fun x _ => ?_
    by_cases h : j < x.1
    · simp only [h, ↓reduceIte]
      have h1 := w758794 U (w401429 j x.1 h)
        (fun ζ => ‖g x‖ * B x.1 x.2.1 ζ * ‖w126989 x.2.2.1 (ζ - ξ x.1)‖) (by
          refine Continuous.continuousAt ?_
          refine (continuous_const.mul (hB _ _)).mul (continuous_norm.comp ?_)
          unfold w126989
          fun_prop)
        (g := fun y => g x * e x.1 x.2.1 y * w126989 x.2.2.1 (U.p y - ξ x.1)) (by
          intro y hy
          rw [norm_mul, norm_mul]
          gcongr
          exact heB _ _ y hy)
      refine (congrArg (fun f => U.w138053 f (ξ j) N) ?_).mp h1
      funext y; simp only [hF]; ring
    · simp only [h, ↓reduceIte]
      exact ⟨0, Filter.Eventually.of_forall fun ζ y _ => by simp⟩
  have hG : U.w138053 (fun y => s j y * ∑ a, e j a y * ∑ α, g (j, a, α) * w126989 α.1 (U.p y - ξ j))
      (ξ j) N := by
    obtain ⟨C, hC⟩ := hH
    refine ⟨C, ?_⟩
    filter_upwards [hC] with ζ hζ y hy
    have h1 := hζ y hy
    rw [← norm_neg, ← hsplit y] at h1
    convert h1 using 2
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp only [↓reduceIte, Fintype.sum_prod_type, hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => by ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  exact w720697 U (O j) (σ j) (hσ j) (ξ j) (hξ j) N (s j) (hs j) (hs0 j) (e j) (he j) (he0 j)
    (fun a α => g (j, a, α)) hG

private theorem w944152 {n : ℕ} {X : Type} (U : w166840 X n) (x : X) : 0 ≤ U.α x := by
  unfold w166840.α
  apply Real.log_nonneg
  have : 0 ≤ w142498 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private theorem w520190 {n : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X n) {ψ₁ ψ₂ : X → ℝ}
    (h : ∀ x ∈ U.Ω, ψ₁ x ≤ ψ₂ x) : U.v179057 ψ₁ ⊆ U.v179057 ψ₂ := by
  intro f hf
  obtain ⟨hf, hz, hm⟩ := hf
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold w166840.v296260
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  simp only []
  gcongr
  exact h x.1 x.2.1

private theorem w798977 {n : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X (n + 1)) (hl : v602443)
    (hU : U.w169128) (φ : X → ℝ) (hφ : U.w021741 φ) (c : ℝ) (k b : ℕ) (hk : 0 < k)
    (hdim : ∀ m : ℕ, 0 < m → c * ((m * k : ℕ) : ℝ) ^ (n + 1) ≤
      (n + 1).factorial * dim (U.v832321 (((m * k : ℕ) : ℝ) • φ + (b : ℝ) • U.α))) :
    c ≤ U.w907786 φ := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.w998366 (n + 1) X U hU
  have hfd := (hl.w329465 (n + 1) X U hU).2
  have w382978 : U.w021741 U.α := Submodule.subset_span hα
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold w166840.w907786
  refine le_ciInf fun ε => ?_
  have hε : (0 : ℝ) < ε := ε.2
  have hψ : U.w021741 (φ + (ε : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ w382978)
  obtain ⟨-, -, -, -, C, hC⟩ := hfd _ hψ
  apply Filter.le_limsup_of_frequently_le
  · rw [Filter.frequently_atTop]
    intro a
    set m : ℕ := ⌈max a ((b + n + 2) / (ε : ℝ))⌉₊ + 1 with w358442
    have hm0 : 0 < m := by omega
    have hmax : max a ((b + n + 2) / (ε : ℝ)) ≤ m := by
      rw [w358442]; push_cast
      linarith [Nat.le_ceil (max a ((b + n + 2) / (ε : ℝ)))]
    set s : ℝ := ((m * k : ℕ) : ℝ) with w039754
    have hms : (m : ℝ) ≤ s := by
      rw [w039754]; push_cast
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hs0 : 0 < s := lt_of_lt_of_le (by exact_mod_cast hm0) hms
    have w211589 : (b + n + 2 : ℝ) ≤ s * ε := by
      have h1 : (b + n + 2) / (ε : ℝ) ≤ s := le_trans (le_trans (le_max_right _ _) hmax) hms
      rwa [div_le_iff₀ hε] at h1
    refine ⟨s, le_trans (le_trans (le_max_left _ _) hmax) hms, ?_⟩
    have w774950 : U.w021741 (s • φ + (b : ℝ) • U.α) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ w382978)
    have hsub := (hfd _ w774950).2.2.2.1
    have hincl : U.v832321 (s • φ + (b : ℝ) • U.α) ⊆ U.v179057 (s • (φ + (ε : ℝ) • U.α)) := by
      refine hsub.trans (w520190 U fun x _ => ?_)
      have := w944152 U x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      nlinarith
    have hfin := (hfd _ (Submodule.smul_mem _ s hψ)).1
    have w484462 : dim (U.v832321 (s • φ + (b : ℝ) • U.α)) ≤ dim (U.v179057 (s • (φ + (ε : ℝ) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono hincl)
    have h1 := hdim m hm0
    rw [le_div_iff₀ (pow_pos hs0 _)]
    calc c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.v832321 (s • φ + (b : ℝ) • U.α)) := h1
      _ ≤ _ := by
        gcongr
  · refine Filter.isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s ^ (n + 1) := pow_pos (by linarith) _
    rw [div_le_iff₀ hs0]
    have := hC s hs
    have hf : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc ((n + 1).factorial : ℝ) * dim (U.v179057 (s • (φ + (ε : ℝ) • U.α)))
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hf
      _ = _ := by ring

private theorem w451469 {n : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X n) (hl : v602443) (hU : U.w169128)
    {ψ : X → ℝ} (hψ : U.w021741 ψ) {κ : Type} [Fintype κ] (F : κ → X → ℂ) (hF : LinearIndependent ℂ F)
    (hmem : ∀ x, F x ∈ U.v832321 ψ) : Fintype.card κ ≤ dim (U.v832321 ψ) := by
  have := ((hl.w329465 n X U hU).2 ψ hψ).2.1
  let G : κ → Submodule.span ℂ (U.v832321 ψ) := fun x => ⟨F x, Submodule.subset_span (hmem x)⟩
  have hG : LinearIndependent ℂ G := LinearIndependent.of_comp (Submodule.span ℂ (U.v832321 ψ)).subtype hF
  exact hG.fintype_card_le_finrank

private theorem w659267 {d : ℕ} (z : v506607 d) : 0 ≤ w142498 z := by
  unfold w142498; positivity

private theorem w418351 {d N : ℕ} (α : Fin d →₀ ℕ) (hα : ∑ i, α i ≤ N) (z ξ : v506607 d) :
    ‖w126989 α (z - ξ)‖ ^ 2 ≤ (2 * (1 + w142498 ξ)) ^ N * (1 + w142498 z) ^ N := by
  have hw : ∀ w : v506607 d, ‖w126989 α w‖ ^ 2 ≤ (1 + w142498 w) ^ (∑ i, α i) := by
    intro w
    rw [w126989, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : ‖w i‖ ^ 2 ≤ w142498 w := by
      unfold w142498
      exact Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    linarith
  have h2 : 1 + w142498 (z - ξ) ≤ 2 * (1 + w142498 ξ) * (1 + w142498 z) := by
    have h3 : w142498 (z - ξ) ≤ 2 * w142498 z + 2 * w142498 ξ := by
      unfold w142498
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := norm_sub_le (z i) (ξ i)
      have h0 : 0 ≤ ‖(z - ξ) i‖ := norm_nonneg _
      simp only [Pi.sub_apply] at h0 ⊢
      nlinarith [norm_nonneg (z i), norm_nonneg (ξ i), sq_nonneg (‖z i‖ - ‖ξ i‖)]
    nlinarith [w659267 z, w659267 ξ, mul_nonneg (w659267 z) (w659267 ξ)]
  calc ‖w126989 α (z - ξ)‖ ^ 2 ≤ (1 + w142498 (z - ξ)) ^ (∑ i, α i) := hw _
    _ ≤ (1 + w142498 (z - ξ)) ^ N := pow_le_pow_right₀ (by linarith [w659267 (z - ξ)]) hα
    _ ≤ (2 * (1 + w142498 ξ) * (1 + w142498 z)) ^ N := pow_le_pow_left₀ (by linarith [w659267 (z - ξ)]) h2 _
    _ = (2 * (1 + w142498 ξ)) ^ N * (1 + w142498 z) ^ N := mul_pow _ _ _

private theorem w481089 {n : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X n) {f g : X → ℂ} {φ ψ : X → ℝ}
    (hf : f ∈ U.v832321 φ) (hg : U.w750543 g) (hgb : ∃ C : ℝ, ∀ y ∈ U.Ω, ‖g y‖ ^ 2 ≤ C * Real.exp (ψ y)) :
    (fun y => f y * g y) ∈ U.v832321 (φ + ψ) := by
  obtain ⟨hfh, w029106, C₁, hC₁⟩ := hf
  obtain ⟨C₂, hC₂⟩ := hgb
  refine ⟨fun O τ hτ => (hfh O τ hτ).mul (hg O τ hτ), fun y hy => by simp [w029106 y hy], C₁ * C₂, fun y hy => ?_⟩
  have h1 := hC₁ y hy
  have h2 := hC₂ y hy
  rw [norm_mul, mul_pow, Pi.add_apply, Real.exp_add]
  calc ‖f y‖ ^ 2 * ‖g y‖ ^ 2 ≤ (C₁ * Real.exp (φ y)) * (C₂ * Real.exp (ψ y)) :=
        mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    _ = C₁ * C₂ * (Real.exp (φ y) * Real.exp (ψ y)) := by ring

private theorem w502353 {n : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X n) {f : X → ℂ} {φ : X → ℝ}
    (hf : f ∈ U.v832321 φ) (p : ℕ) (hp : 0 < p) : (fun y => f y ^ p) ∈ U.v832321 ((p : ℝ) • φ) := by
  obtain ⟨hfh, w029106, C, hC⟩ := hf
  refine ⟨fun O τ hτ => (hfh O τ hτ).pow p, fun y hy => by simp [w029106 y hy, hp.ne'], C ^ p, fun y hy => ?_⟩
  rw [norm_pow, ← pow_mul, pow_mul', Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hC y hy) _

private theorem w603748 {n : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X n) {f : X → ℂ} (c : ℕ)
    (hf : f ∈ U.v832321 ((c : ℝ) • U.α)) :
    ∃ B : v506607 n → ℝ, Continuous B ∧ ∀ y ∈ U.Ω, ‖f y‖ ≤ B (U.p y) := by
  obtain ⟨-, -, C, hC⟩ := hf
  refine ⟨fun ζ => 1 + C * (1 + w142498 ζ) ^ c, by unfold w142498; fun_prop, fun y hy => ?_⟩
  have h1 := hC y hy
  have h2 : Real.exp (((c : ℝ) • U.α) y) = (1 + w142498 (U.p y)) ^ c := by
    rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, w166840.α, Real.exp_log (by linarith [w659267 (U.p y)])]
  rw [h2] at h1
  nlinarith [sq_nonneg (‖f y‖ - 1)]

private theorem w450228 {n : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X n) (hl : v602443) (hU : U.w169128)
    {N : ℕ} (α : Fin n →₀ ℕ) (hα : ∑ i, α i ≤ N) (ξ : v506607 n) :
    U.w750543 (fun y => w126989 α (U.p y - ξ)) ∧
      ∃ C : ℝ, ∀ y ∈ U.Ω, ‖w126989 α (U.p y - ξ)‖ ^ 2 ≤ C * Real.exp (((N : ℝ) • U.α) y) := by
  refine ⟨?_, (2 * (1 + w142498 ξ)) ^ N, fun y _ => ?_⟩
  · have h := ((hl.w998366 n X U hU).1 (∏ i, (MvPolynomial.X i - MvPolynomial.C (ξ i)) ^ (α i))).1
    have heq : (fun y => MvPolynomial.eval (U.p y) (∏ i, (MvPolynomial.X i - MvPolynomial.C (ξ i)) ^ (α i))) =
        fun y => w126989 α (U.p y - ξ) := by
      funext y; simp [w126989]
    rwa [heq] at h
  · rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, w166840.α, Real.exp_log (by linarith [w659267 (U.p y)])]
    exact w418351 α hα _ _

theorem w603219 : w275284 := by
  intro hl hc _ n μ r X _ U Λ ξ hU hΛ hξ
  classical
  have hS : U.w169128 := hU.1
  have hαt : U.w021741 U.α := Submodule.subset_span (hl.w998366 (n + 1) X U hS).2.2.2.2.2.2.1
  choose hΔ k hk σ' w871123 w709426 w881806 using hξ
  set K₀ := ∏ i, k i with hK₀
  have w192770 : 0 < K₀ := Finset.prod_pos fun i _ => hk i
  have hex : ∀ i, k i * (K₀ / k i) = K₀ := fun i => Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have w737697 : ∀ i, 0 < K₀ / k i := fun i => by
    rcases Nat.eq_zero_or_pos (K₀ / k i) with h | h
    · have := hex i; rw [h, mul_zero] at this; omega
    · exact h
  have hball : ∀ i, ∃ ρ > 0, ∀ ζ ∈ ball (ξ i) ρ, MvPolynomial.eval ζ U.Δ ≠ 0 := fun i =>
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) (ξ i) (hΔ i)
  choose ρ hρ w095738 using hball
  have w800729 := (hl.w793227 (n + 1) X U hS).2.2.1
  choose σ hσ hbij using fun i => w800729 (ball (ξ i) (ρ i)) isOpen_ball (convex_ball _ _) (w095738 i)
  have w167635 : ∀ i b, σ i b (ξ i) ∈ U.v288850 (ξ i) := fun i b =>
    ⟨((hσ i b).2.2 (ξ i) (mem_ball_self (hρ i))).1, ((hσ i b).2.2 (ξ i) (mem_ball_self (hρ i))).2⟩
  obtain ⟨c, hsep⟩ := hc.separation (n + 1) X U hS
  choose e w497870 he1 he0 using fun i b => hsep (σ i b (ξ i)) (w167635 i b).1
  have w533272 : ∀ i a b, e i a (σ i b (ξ i)) = if a = b then 1 else 0 := by
    intro i a b
    by_cases hab : a = b
    · subst hab; simp [he1]
    · simp only [hab, ↓reduceIte]
      refine he0 i a _ ⟨(w167635 i b).1, ?_⟩ fun h => hab ?_
      · rw [(w167635 i a).2]; exact (w167635 i b).2
      · exact ((hbij i (ξ i) (mem_ball_self (hρ i))).injOn (Set.mem_univ b) (Set.mem_univ a) h).symm
  choose B hBc w896707 using fun i a => w603748 U c (w497870 i a)
  have hφ : U.w021741 (Λ + (μ : ℝ) • U.α) := Submodule.add_mem _ hΛ (Submodule.smul_mem _ _ hαt)
  refine w798977 U hl hS _ hφ _ K₀ c w192770 fun m hm => ?_
  set N := m * K₀ * μ with hN
  let s : Fin r → X → ℂ := fun i y => σ' i y ^ (m * (K₀ / k i))
  have w866345 : ∀ i, s i ∈ U.v832321 (((m * K₀ : ℕ) : ℝ) • Λ) := by
    intro i
    have h := w502353 U (w871123 i) (m * (K₀ / k i)) (Nat.mul_pos hm (w737697 i))
    have hw : ((m * (K₀ / k i) : ℕ) : ℝ) • ((k i : ℝ) • Λ) = ((m * K₀ : ℕ) : ℝ) • Λ := by
      have w062960 : m * (K₀ / k i) * k i = m * K₀ := by rw [mul_assoc, mul_comm (K₀ / k i), hex i]
      rw [smul_smul, ← Nat.cast_mul, w062960]
    rwa [hw] at h
  have hs0 : ∀ i b, s i (σ i b (ξ i)) ≠ 0 := fun i b => pow_ne_zero _ (w709426 i _ (w167635 i b))
  have w401429 : ∀ i j, i < j → U.w138053 (s j) (ξ i) N := by
    intro i j hij
    obtain ⟨C, hC⟩ := w881806 j i hij
    refine ⟨C ^ (m * (K₀ / k j)), ?_⟩
    filter_upwards [hC] with ζ hζ y hy
    have h1 := hζ y hy
    simp only [s, norm_pow]
    calc ‖σ' j y‖ ^ (m * (K₀ / k j)) ≤ (C * ‖ζ - ξ i‖ ^ (k j * μ)) ^ (m * (K₀ / k j)) :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = C ^ (m * (K₀ / k j)) * ‖ζ - ξ i‖ ^ N := by
          rw [mul_pow, ← pow_mul, hN]
          congr 2
          conv_rhs => rw [← hex j]
          ring
  have hli := w276173 U N ξ (fun i => ball (ξ i) (ρ i)) σ hσ (fun i => mem_ball_self (hρ i))
    s (fun i => (w866345 i).1) hs0 w401429 e (fun i a => (w497870 i a).1) w533272 B hBc w896707
  set ψ : X → ℝ := ((m * K₀ : ℕ) : ℝ) • (Λ + (μ : ℝ) • U.α) + (c : ℝ) • U.α with hψ
  have w032352 : U.w021741 ψ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hαt)
  have hmem : ∀ x : Fin r × Fin U.v957260 × w858932 (n + 1) N,
      (fun y => s x.1 y * e x.1 x.2.1 y * w126989 x.2.2.1 (U.p y - ξ x.1)) ∈ U.v832321 ψ := by
    intro x
    have w795580 : ∑ i, x.2.2.1 i ≤ N := ((w214652 _).1 x.2.2.2).le
    obtain ⟨w371883, hmb⟩ := w450228 U hl hS x.2.2.1 w795580 (ξ x.1)
    obtain ⟨-, -, w823596, hCe⟩ := w497870 x.1 x.2.1
    have h := w481089 U (w481089 U (w866345 x.1) (w497870 x.1 x.2.1).1 ⟨w823596, hCe⟩) w371883 hmb
    have hw : ((m * K₀ : ℕ) : ℝ) • Λ + (c : ℝ) • U.α + (N : ℝ) • U.α = ψ := by
      funext y; simp only [hψ, hN, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rwa [hw] at h
  have hcard := w451469 U hl hS w032352 _ hli hmem
  have w725415 := w614370 (n + 1) N (Nat.succ_pos n)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
  have w083233 : r * U.v957260 * μ ^ (n + 1) * (m * K₀) ^ (n + 1) ≤ (n + 1).factorial * dim (U.v832321 ψ) := by
    calc r * U.v957260 * μ ^ (n + 1) * (m * K₀) ^ (n + 1) = r * U.v957260 * N ^ (n + 1) := by rw [hN]; ring
      _ ≤ r * U.v957260 * ((n + 1).factorial * (w858932 (n + 1) N).card) := Nat.mul_le_mul_left _ w725415
      _ = (n + 1).factorial * (r * (U.v957260 * (w858932 (n + 1) N).card)) := by ring
      _ ≤ (n + 1).factorial * dim (U.v832321 ψ) := Nat.mul_le_mul_left _ hcard
  exact_mod_cast w083233

end w439130.w705092.v262492
