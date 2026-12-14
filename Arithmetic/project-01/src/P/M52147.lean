import Mathlib
import P.M64212
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

section
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma w483991 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (M : Matrix n n ℂ) (p q : n) : L M p q = ∑ i, ∑ j, M i j * L (single i j 1) p q := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : single i j (M i j) = M i j • single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma w752546 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    {F : ℂ → Matrix n n ℂ} {t₀ : ℂ} (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) t₀) (p q : n) :
    AnalyticAt ℂ (fun t => L (F t) p q) t₀ := by
  rw [show (fun t => L (F t) p q) = fun t => ∑ i, ∑ j, F t i j * L (single i j 1) p q from
    funext fun t => w483991 L (F t) p q]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hF i j).mul analyticAt_const

private lemma w734497 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {F : ℂ → Matrix n n ℂ}
    {t : ℂ} (hF : ∀ i j, DifferentiableAt ℂ (fun s => F s i j) t) (p q : n) :
    deriv (fun s => L (F s) p q) t = L (w069117 ℂ F t 1) p q := by
  rw [show (fun s => L (F s) p q) = fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q from
    funext fun s => w483991 L (F s) p q,
    w483991 L (w069117 ℂ F t 1) p q]
  have h : HasDerivAt (fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q)
      (∑ i, ∑ j, deriv (fun s => F s i j) t * L (single i j 1) p q) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hF i j).hasDerivAt.mul_const _
  rw [h.deriv]
  rfl

private lemma w641796 (w721042 : w383021) (w315701 : w851666) (hB0 : w858269)
    {𝔥 V : Submodule ℂ (Matrix n n ℂ)} {b : Matrix n n ℂ}
    (hV : ∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) (hb : ∀ a ∈ 𝔥, a * b - b * a ∈ V)
    {C Ω : ℂ → Matrix n n ℂ} {T : Set ℂ} (w132871 : IsOpen T) (w236722 : IsPreconnected T)
    (h0 : (0 : ℂ) ∈ T) (w819175 : C 0 = 1) (hC : w906474 ℂ C T) (w557112 : ∀ t ∈ T, (C t).det ≠ 0)
    (w976298 : ∀ t ∈ T, Ω t ∈ 𝔥) (w477277 : ∀ i j, AnalyticAt ℂ (fun t => Ω t i j) 0)
    (hd : ∀ t ∈ T, w069117 ℂ C t 1 = Ω t * C t) :
    ∀ t ∈ T, C t * b * (C t)⁻¹ - b ∈ V := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  obtain ⟨π, hπ⟩ : ∃ π : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, π = W.projection V hW.symm := ⟨_, rfl⟩
  have w452736 : ∀ x, π x = 0 ↔ x ∈ V := fun x => by
    rw [hπ]; exact Submodule.projection_apply_eq_zero_iff _
  have w925751 : ∀ x, x - π x ∈ V := fun x => by
    rw [hπ]; exact Submodule.sub_projection_mem _ x
  have w728137 := (w721042 ℂ ℂ T).1
  have w690237 : w906474 ℂ (fun t => (C t)⁻¹) T := ((w721042 ℂ ℂ T).2.2 n C hC).2.2 w557112
  have hbc : w906474 ℂ (fun _ : ℂ => b) T := fun _ _ _ _ => analyticAt_const
  have w155199 : w906474 ℂ (fun t => C t * b) T := (w728137 n n n C (fun _ => b) hC hbc).1
  have hP : w906474 ℂ (fun t => C t * b * (C t)⁻¹) T :=
    (w728137 n n n (fun t => C t * b) (fun t => (C t)⁻¹) w155199 w690237).1
  have hz : ∀ i j, AnalyticOnNhd ℂ (fun t => (C t * b * (C t)⁻¹ - b) i j) T :=
    fun i j => (hP i j).sub analyticOnNhd_const
  have w441784 : ∀ t ∈ T, w069117 ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 =
      Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t := by
    intro t ht
    have w039145 : w906474 ℂ C {t} := fun i j => (hC i j).mono (Set.singleton_subset_iff.2 ht)
    have hinv := (w315701 ℂ ℂ n C t 1 w039145 (w557112 t ht)).1
    have w491196 : C t * (C t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (w557112 t ht))
    have e1 : w069117 ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 = w069117 ℂ (fun s => C s * b * (C s)⁻¹) t 1 := by
      ext i j; simp [w069117]
    have hconst : w069117 ℂ (fun _ : ℂ => b) t 1 = 0 := by ext i j; simp [w069117]
    rw [e1, (w728137 n n n _ _ w155199 w690237).2 t ht 1, (w728137 n n n C (fun _ => b) hC hbc).2 t ht 1,
      hconst, hinv, hd t ht]
    calc _ = Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t * (C t * (C t)⁻¹) := by
          noncomm_ring
      _ = _ := by rw [w491196, mul_one]
  have w908484 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k : n × n,
      deriv (fun s => π (C s * b * (C s)⁻¹ - b) k.1 k.2) t =
        ∑ l : n × n, π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2 *
          π (C t * b * (C t)⁻¹ - b) l.1 l.2 := by
    filter_upwards [w132871.mem_nhds h0] with t ht k
    rw [w734497 π (fun i j => (hz i j t ht).differentiableAt) k.1 k.2, w441784 t ht]
    obtain ⟨Y, hY⟩ : ∃ Y, π (C t * b * (C t)⁻¹ - b) = Y := ⟨_, rfl⟩
    rw [hY]
    have hdiff : π (Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t) =
        π (Ω t * Y - Y * Ω t) := by
      rw [← sub_eq_zero, ← map_sub, w452736]
      have e : Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t - (Ω t * Y - Y * Ω t) =
          (Ω t * b - b * Ω t) + (Ω t * (C t * b * (C t)⁻¹ - b - Y) -
            (C t * b * (C t)⁻¹ - b - Y) * Ω t) := by
        noncomm_ring
      rw [e]
      exact V.add_mem (hb _ (w976298 t ht)) (hV _ (w976298 t ht) _ (hY ▸ w925751 _))
    rw [hdiff]
    have hL := w483991
      (π ∘ₗ (LinearMap.mulLeft ℂ (Ω t) - LinearMap.mulRight ℂ (Ω t))) Y k.1 k.2
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hL
    rw [hL, Fintype.sum_prod_type' (fun i j => π (Ω t * single i j 1 - single i j 1 * Ω t) k.1 k.2 * Y i j)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have w233166 : ∀ k l : n × n, AnalyticAt ℂ
      (fun t => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0 := by
    intro k l
    have h := w752546
      (π ∘ₗ (LinearMap.mulRight ℂ (single l.1 l.2 (1 : ℂ)) - LinearMap.mulLeft ℂ (single l.1 l.2 1)))
      w477277 k.1 k.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using h
  have w332889 : (fun k : n × n => π (C 0 * b * (C 0)⁻¹ - b) k.1 k.2) = 0 := by
    funext k; simp [w819175]
  have w000881 := hB0 (n × n) (fun t k => π (C t * b * (C t)⁻¹ - b) k.1 k.2)
    (fun t k l => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0
    (fun k => w752546 π (fun i j => hz i j 0 h0) k.1 k.2) w233166 w908484 w332889
  intro t ht
  rw [← w452736]
  ext p q
  have hk := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun s => π (C s * b * (C s)⁻¹ - b) p q)
    (fun s hs => w752546 π (fun i j => hz i j s hs) p q) w236722 h0
    (w000881.mono fun s hs => congrFun hs (p, q)) ht
  exact hk

end

theorem w438443 : w787202 := by
  intro w721042 w315701 hB0 w987393 d n _ _ _ _ c D 𝔥 w767005 w058356 hc w557112 hom hw1 w hw
  obtain ⟨w247127, w265210, hc1⟩ := hw1
  refine ⟨w557112 w hw, fun V b hV hb => ?_⟩
  show c w * b * (c w)⁻¹ - b ∈ V
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → d → ℂ, ℓ = fun t => w247127 + t • (w - w247127) := ⟨_, rfl⟩
  have w048614 : ∀ t i, ℓ t i = w247127 i + t * (w i - w247127 i) := fun t i => by simp [hℓ]
  have w696696 : ∀ t, AnalyticAt ℂ ℓ t := by
    intro t; rw [hℓ]; fun_prop
  have w033673 : Continuous ℓ := by rw [hℓ]; fun_prop
  have w122429 : ℓ 0 = w247127 := by simp [hℓ]
  have w848464 : ℓ 1 = w := by simp [hℓ]
  have w197245 : ∀ t i, deriv (fun s => ℓ s i) t = w i - w247127 i := by
    intro t i
    have h := ((hasDerivAt_id t).mul_const (w i - w247127 i)).const_add (w247127 i)
    simp only [id, one_mul] at h
    rw [show (fun s => ℓ s i) = fun s => w247127 i + s * (w i - w247127 i) from funext fun s => w048614 s i]
    exact h.deriv
  have w404670 : (0 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, w122429]; exact w265210
  have w857782 : (1 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, w848464]; exact hw
  have w236722 : Convex ℝ (ℓ ⁻¹' D) := by
    intro x hx y hy a e ha he hae
    have hmem := w058356 hx hy ha he hae
    have w047237 : (a : ℂ) + e = 1 := by exact_mod_cast hae
    show ℓ (a • x + e • y) ∈ D
    convert hmem using 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, w048614, Complex.real_smul]
    linear_combination (-(w247127 i)) * w047237
  have hC : w906474 ℂ (fun t => c (ℓ t)) (ℓ ⁻¹' D) := fun i j t ht => (hc i j (ℓ t) ht).comp (w696696 t)
  obtain ⟨w494529, -, hchain⟩ := w987393 d n c D w767005 hc w557112
  have w976298 : ∀ t ∈ ℓ ⁻¹' D, ∑ i, (w i - w247127 i) • v407895 c i (ℓ t) ∈ 𝔥 := fun t ht =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hom _ ht i)
  have w477277 : ∀ p q, AnalyticAt ℂ (fun t => (∑ i, (w i - w247127 i) • v407895 c i (ℓ t)) p q) 0 := by
    intro p q
    rw [show (fun t => (∑ i, (w i - w247127 i) • v407895 c i (ℓ t)) p q) =
        fun t => ∑ i, (w i - w247127 i) * v407895 c i (ℓ t) p q from
      funext fun t => by simp [Matrix.sum_apply]]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul ((w494529 i p q (ℓ 0) w404670).comp (w696696 0))
  have hd : ∀ t ∈ ℓ ⁻¹' D, w069117 ℂ (fun t => c (ℓ t)) t 1 =
      (∑ i, (w i - w247127 i) • v407895 c i (ℓ t)) * c (ℓ t) := by
    intro t ht
    rw [hchain ℓ t (w696696 t) ht]
    simp only [w197245]
  have key := w641796 w721042 w315701 hB0 hV hb (w767005.preimage w033673)
    w236722.isPreconnected w404670 (by rw [w122429]; exact hc1) hC (fun t ht => w557112 _ ht) w976298 w477277 hd 1 w857782
  rwa [w848464] at key

end w810138.w468798
