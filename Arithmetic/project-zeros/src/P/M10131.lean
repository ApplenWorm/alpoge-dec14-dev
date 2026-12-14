module

public import P.M85615
import P.M76324

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace w357961.v174784.w038478
variable {K K' : Set v297605} {p : v297605}

theorem w659338 (h : K' ⊆ K) (w713276 : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : v928440 K' θ < v928440 K θ) : w772680 K' < w772680 K := by
  obtain ⟨y, hy, w382508⟩ :=
    ((w826420.w073624 K).sub (w826420.w073624 K')).exists_mem_Ico₀
      Real.two_pi_pos θ
  simp only [Pi.sub_apply] at w382508
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos (w107125 (hK.subset h)).continuousOn (w107125 hK).continuousOn
    (fun x _ => w826420.w655406 h w713276 hK x) ⟨y, Set.Ico_subset_Icc_self hy, by linarith⟩
  unfold w772680; linarith

def w564828 (K : Set v297605) (p : v297605) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧
    ∀ q ∈ K, ρ * w295566 θ q + η * dist q p ^ 2 ≤ ρ * w295566 θ p

theorem w564828.w193255 (hp : w564828 K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (w713276 : (K \ Metric.ball p r).Nonempty) : w772680 (K \ Metric.ball p r) < w772680 K := by
  obtain ⟨w859421, ρ, θ, η, hρ, hη, hq⟩ := hp
  obtain ⟨q₀, hq₀⟩ := w713276
  have hd : ∀ q ∈ K \ Metric.ball p r, ρ * w295566 θ q + η * r ^ 2 ≤ ρ * w295566 θ p :=
    fun q w469301 => by
      have h1 : r ≤ dist q p := not_lt.1 w469301.2
      nlinarith [hq q w469301.1, mul_le_mul_of_nonneg_left (mul_self_le_mul_self hr.le h1) hη.le]
  have w694965 : 0 < ρ := hρ.lt_of_ne fun h0 => by
    subst h0; linarith [hd q₀ hq₀, mul_pos hη (pow_pos hr 2)]
  refine w659338 Set.sdiff_subset ⟨q₀, hq₀⟩ hK (θ := θ) ?_
  calc v928440 (K \ Metric.ball p r) θ ≤ w295566 θ p - η * r ^ 2 / ρ :=
        w826420.w202537 ⟨q₀, hq₀⟩ fun q w469301 => by
          refine le_of_mul_le_mul_left ?_ w694965
          rw [mul_sub, mul_div_cancel₀ _ w694965.ne']
          linarith [hd q w469301]
    _ < w295566 θ p := by linarith [div_pos (by positivity : 0 < η * r ^ 2) w694965]
    _ ≤ v928440 K θ := w826420.w004513 hK w859421 θ

private theorem w552085 (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, w295566 θ q + η * ‖q‖ ^ 2 ≤ w295566 θ p + η * ‖p‖ ^ 2) : w564828 K p := by
  obtain ⟨ρ, φ, hρ, ha, hb⟩ : ∃ ρ φ : ℝ, 0 ≤ ρ ∧ ρ * Real.cos φ = Real.cos θ + 2 * η * p 0 ∧
      ρ * Real.sin φ = Real.sin θ + 2 * η * p 1 :=
    ⟨_, _, norm_nonneg _, Complex.norm_mul_cos_arg ⟨_, _⟩, Complex.norm_mul_sin_arg ⟨_, _⟩⟩
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have h1 := h q hq
  simp only [w295566, PiLp.sub_apply, dist_eq_norm, w826420.v811210] at h1 ⊢
  linear_combination h1 + (q 0 - p 0) * ha + (q 1 - p 1) * hb

theorem w780249 (hK : IsCompact K) (w713276 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset v297605, P.Nonempty ∧ (∀ p ∈ P, w564828 K p) ∧ w772680 K - ε ≤ w772680 P := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, w079366⟩ : ∃ δ, 0 < δ ∧ Real.pi * δ = ε / 2 :=
    ⟨ε / 2 / Real.pi, by positivity, mul_div_cancel₀ _ Real.pi_ne_zero⟩
  have hη : 0 < δ / R ^ 2 := by positivity
  have w623668 : IsBounded {p | w564828 K p} := hK.isBounded.subset fun p hp => hp.1
  have key : ∀ θ, ∃ p ∈ {p | w564828 K p}, v928440 K θ ≤ w295566 θ p + δ := fun θ => by
    have hc : Continuous fun q : v297605 => w295566 θ q + δ / R ^ 2 * ‖q‖ ^ 2 := by
      unfold w295566; fun_prop
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn w713276 hc.continuousOn
    have hm := isMaxOn_iff.1 hmax
    refine ⟨p, w552085 hp hη hm, w826420.w202537 w713276 fun q hq => ?_⟩
    have h2 : ‖p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hRK p hp, norm_nonneg p]
    nlinarith [hm q hq, mul_nonneg hη.le (sq_nonneg ‖q‖), mul_le_mul_of_nonneg_left h2 hη.le,
      div_mul_cancel₀ δ (pow_pos hR 2).ne']
  have w361248 := w826420.w350755 hK.isBounded w623668 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := key θ
    rw [w826420.w525639, add_zero]
    linarith [w826420.w004513 w623668 hp θ]
  obtain ⟨S, w901280, w283128, hS⟩ := w940279 w623668 (let ⟨p, hp, _⟩ := key 0; ⟨p, hp⟩)
    (half_pos hε)
  exact ⟨S, w901280, fun p hp => w283128 hp, by linarith⟩

variable {B : Type} [Fintype B]

structure w891917 (K : B → Set v297605) (ε : ℝ) (P : B → Finset v297605) (r γ₀ : ℝ) : Prop where
  r_pos : 0 < r
  w104467 : 0 < γ₀
  mem : ∀ b, (P b : Set v297605) ⊆ K b
  point : ∀ b, (K b).Subsingleton → P b = ∅
  full : ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ w772680 (K b) - ε ≤ w772680 (P b)
  w560302 : ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q
  out : ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  w938749 : ∀ b, ∀ p ∈ P b, 2 * γ₀ ≤ w772680 (K b) - w772680 (K b \ Metric.ball p r)
  small : (∑ b, ((P b).card : ℝ)) * (Real.pi * r) ≤ ε

private theorem w365335 (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have h : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝 (c * 0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  exact h.eventually (eventually_le_nhds (by rwa [mul_zero]))

theorem w067868 (K : B → Set v297605) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P r γ₀, w891917 K ε P r γ₀ := by
  classical
  have hS : ∀ b, ∃ P : Finset v297605, ((K b).Subsingleton → P = ∅) ∧
      (¬(K b).Subsingleton → P.Nonempty ∧ w772680 (K b) - ε ≤ w772680 P) ∧
      ∀ p ∈ P, w564828 (K b) p ∧ (K b).Nontrivial := fun b => by
    by_cases h : (K b).Subsingleton
    · exact ⟨∅, fun _ => rfl, fun h' => (h' h).elim, by simp⟩
    · obtain ⟨P, w713276, hs, hV⟩ := w780249 (hK b).2 (hK b).1 hε
      exact ⟨P, fun h' => (h h').elim, fun _ => ⟨w713276, hV⟩,
        fun p hp => ⟨hs p hp, Set.not_subsingleton_iff.1 h⟩⟩
  choose P w974956 w916242 hPs using hS
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p _ =>
      (eventually_all_finset _).2 fun q _ =>
        eventually_imp_distrib_left.2 fun hpq => w365335 2 (dist_pos.2 hpq)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => by
      obtain ⟨q, hq, hqp⟩ := (hPs b p hp).2.exists_ne p
      exact (w365335 1 (dist_pos.2 hqp)).mono fun r h =>
        ⟨q, hq, fun hb => by linarith [Metric.mem_ball.1 hb]⟩
  obtain ⟨r, ⟨happ, hout, w387345⟩, hr0⟩ := ((h1.and (h2.and
    (w365335 ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have hg : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b,
      2 * γ ≤ w772680 (K b) - w772680 (K b \ Metric.ball p r) :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => w365335 2
      (sub_pos.2 ((hPs b p hp).1.w193255 (hK b).2.isBounded hr0 (hout b p hp)))
  obtain ⟨γ₀, w328243, hγ⟩ := (hg.and self_mem_nhdsWithin).exists
  exact ⟨P, r, γ₀, ⟨hr0, hγ, fun b p hp => (hPs b p hp).1.1, w974956, w916242, happ, hout, w328243,
    by rw [← mul_assoc]; exact w387345⟩⟩

theorem w891917.w663919 {K : B → Set v297605} {ε r γ₀ : ℝ} {P : B → Finset v297605}
    (h : w891917 K ε P r γ₀) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset v297605)
    (hS : ∀ b, (S b : Set v297605) ⊆ K b) (b : B) :
    ∃ V : Finset v297605, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set v297605) ⊆ K b ∧ w772680 (K b) - γ₀ ≤ w772680 V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  choose o ho using h.out b
  obtain ⟨N, w052339, w076243, w788802⟩ := w940279 (hK b).2.isBounded (hK b).1 h.w104467
  refine ⟨N ∪ S b ∪ P b ∪ (P b).attach.image fun p => o p.1 p.2, w052339.mono fun x hx => by simp [hx],
    fun x hx => by simp [hx], fun x hx => by simp [hx], ?_,
    w788802.trans (w217900 (fun x hx => by simp [hx]) (Finset.finite_toSet _).isBounded),
    fun p hp => ⟨o p hp, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _
      ⟨p, hp⟩)), (ho p hp).2⟩⟩
  simp only [Finset.coe_union, Finset.coe_image]
  exact Set.union_subset (Set.union_subset (Set.union_subset w076243 (hS b)) (h.mem b))
    (Set.image_subset_iff.2 fun p _ => (ho p.1 p.2).1)

end w357961.v174784.w038478
