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
  have hper : Function.Periodic (fun θ => v928440 K θ - v928440 K' θ) (2 * Real.pi) :=
    (w826420.w073624 K).sub (w826420.w073624 K')
  obtain ⟨φ, hφ, heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
    (w107125 (hK.subset h)).continuousOn (w107125 hK).continuousOn
    (fun θ _ => w826420.w655406 h w713276 hK θ) ⟨φ, Set.Ico_subset_Icc_self hφ, by linarith⟩
  unfold w772680
  linarith

def w564828 (K : Set v297605) (p : v297605) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧ ∀ q ∈ K, ρ * w295566 θ q + η * dist q p ^ 2 ≤ ρ * w295566 θ p

theorem w564828.w193255 (hp : w564828 K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (w713276 : (K \ Metric.ball p r).Nonempty) : w772680 (K \ Metric.ball p r) < w772680 K := by
  obtain ⟨w859421, ρ, θ, η, hρ, hη, hmax⟩ := hp
  have w965006 : ∀ q ∈ K \ Metric.ball p r, ρ * w295566 θ q + η * r ^ 2 ≤ ρ * w295566 θ p := fun q hq => by
    have hd : r ≤ dist q p := not_lt.1 hq.2
    have : η * r ^ 2 ≤ η * dist q p ^ 2 := by gcongr
    linarith [hmax q hq.1]
  have w328243 : 0 < η * r ^ 2 := by positivity
  have w694965 : 0 < ρ := by
    refine hρ.lt_of_ne ?_
    rintro rfl
    obtain ⟨q, hq⟩ := w713276
    linarith [w965006 q hq]
  refine w659338 Set.sdiff_subset w713276 hK (θ := θ) ?_
  have hle : v928440 (K \ Metric.ball p r) θ ≤ w295566 θ p - η * r ^ 2 / ρ := w826420.w202537 w713276 fun q hq => by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ w694965]
    linarith [w965006 q hq]
  linarith [w826420.w004513 hK w859421 θ, div_pos w328243 w694965]

private theorem w297650 (a b : ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ∀ q : v297605, ρ * w295566 θ q = a * q 0 + b * q 1 := by
  let z : ℂ := ⟨a, b⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun q => ?_⟩
  have h1 : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [w295566]
  linear_combination q 0 * h1 + q 1 * h2

private theorem w552085 (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, w295566 θ q + η * ‖q‖ ^ 2 ≤ w295566 θ p + η * ‖p‖ ^ 2) : w564828 K p := by
  obtain ⟨ρ, φ, hρ, hφ⟩ := w297650 (Real.cos θ + 2 * η * p 0) (Real.sin θ + 2 * η * p 1)
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have hq' := h q hq
  rw [w826420.v811210, w826420.v811210, w295566, w295566] at hq'
  rw [hφ, hφ, dist_eq_norm, w826420.v811210, PiLp.sub_apply, PiLp.sub_apply]
  linarith

theorem w780249 (hK : IsCompact K) (w713276 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset v297605, P.Nonempty ∧ (∀ p ∈ P, w564828 K p) ∧ w772680 K - ε ≤ w772680 P := by
  obtain ⟨R, w221876, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hπ := Real.pi_pos
  set δ := ε / 2 / Real.pi with hδ
  have w522544 : 0 < δ := by positivity
  have hη : 0 < δ / R ^ 2 := by positivity
  have hmax : ∀ θ, ∃ p, w564828 K p ∧ v928440 K θ ≤ w295566 θ p + δ := fun θ => by
    have hc : Continuous fun q : v297605 => w295566 θ q + δ / R ^ 2 * ‖q‖ ^ 2 :=
      (w826420.w013047 θ).fun_add (by fun_prop)
    obtain ⟨p, hp, w271331⟩ := hK.exists_isMaxOn w713276 hc.continuousOn
    refine ⟨p, w552085 hp hη w271331, w826420.w202537 w713276 fun q hq => ?_⟩
    have h1 : w295566 θ q + δ / R ^ 2 * ‖q‖ ^ 2 ≤ w295566 θ p + δ / R ^ 2 * ‖p‖ ^ 2 := w271331 hq
    have h2 : δ / R ^ 2 * ‖p‖ ^ 2 ≤ δ / R ^ 2 * R ^ 2 := by gcongr; exact hR p hp
    have h3 : 0 ≤ δ / R ^ 2 * ‖q‖ ^ 2 := by positivity
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  have hE : IsBounded {p | w564828 K p} := hK.isBounded.subset fun p hp => hp.1
  have w361248 : w772680 K ≤ w772680 {p | w564828 K p} + Real.pi * δ := w826420.w350755 hK.isBounded hE 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := hmax θ
    rw [w826420.w525639]
    linarith [w826420.w004513 hE hp θ]
  obtain ⟨P, w407867, hP, w724685⟩ := w940279 hE ⟨_, (hmax 0).choose_spec.1⟩ (half_pos hε)
  rw [hδ, mul_div_cancel₀ _ hπ.ne'] at w361248
  exact ⟨P, w407867, fun p hp => hP hp, by linarith⟩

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

private theorem w365335 (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have hc : Continuous fun r : ℝ => c * r := by fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually_le_const (by simpa using hd))

theorem w067868 (K : B → Set v297605) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P r γ₀, w891917 K ε P r γ₀ := by
  classical
  choose P₀ w713276 w770440 w361248 using fun b => w780249 (hK b).2 (hK b).1 hε
  let P : B → Finset v297605 := fun b => if (K b).Subsingleton then ∅ else P₀ b
  have hP : ∀ b, ∀ p ∈ P b, ¬(K b).Subsingleton ∧ w564828 (K b) p := fun b p hp => by
    by_cases hb : (K b).Subsingleton
    · simp [P, hb] at hp
    · exact ⟨hb, w770440 b p (by simpa [P, hb] using hp)⟩
  have w438970 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p _ q _ hpq => w365335 2 (dist_pos.2 hpq)
  have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty := by
    simp only [eventually_all, eventually_all_finset]
    intro b p hp
    obtain ⟨q, hq, hqp⟩ := (Set.not_subsingleton_iff.1 (hP b p hp).1).exists_ne p
    filter_upwards [w365335 1 (dist_pos.2 hqp)] with r hr
    exact ⟨q, hq, by simpa using hr⟩
  obtain ⟨r, ⟨hr1, w367731, w347094⟩, hr⟩ := ((w438970.and (hout.and
    (w365335 ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have w328243 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, 2 * γ ≤ w772680 (K b) - w772680 (K b \ Metric.ball p r) := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p hp =>
      w365335 2 (sub_pos.2 ((hP b p hp).2.w193255 (hK b).2.isBounded hr (w367731 b p hp)))
  obtain ⟨γ₀, hγ, w528902⟩ := (w328243.and self_mem_nhdsWithin).exists
  refine ⟨P, r, γ₀, hr, w528902, fun b p hp => (hP b p hp).2.1, fun b hb => ite_eq_left hb, fun b hb => ?_, hr1, w367731, hγ,
    by rwa [← mul_assoc]⟩
  simp only [P, ite_eq_right hb]
  exact ⟨w713276 b, w361248 b⟩

theorem w891917.w663919 {K : B → Set v297605} {ε r γ₀ : ℝ} {P : B → Finset v297605} (h : w891917 K ε P r γ₀)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset v297605) (hS : ∀ b, (S b : Set v297605) ⊆ K b) (b : B) :
    ∃ V : Finset v297605, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set v297605) ⊆ K b ∧ w772680 (K b) - γ₀ ≤ w772680 V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  obtain ⟨N, w052339, hN, w370847⟩ := w940279 (hK b).2.isBounded (hK b).1 h.w104467
  choose! o ho using h.out b
  refine ⟨N ∪ S b ∪ P b ∪ (P b).image o, w052339.mono fun q hq => by simp [hq], fun q hq => by simp [hq],
    fun q hq => by simp [hq], ?_, w370847.trans (w217900 (fun q hq => by simp [mem_coe.1 hq])
      (Finset.finite_toSet _).isBounded), fun p hp => ⟨o p, ?_, (ho p hp).2⟩⟩
  · simp only [coe_union, coe_image, Set.union_subset_iff, Set.image_subset_iff]
    exact ⟨⟨⟨hN, hS b⟩, h.mem b⟩, fun p hp => (ho p hp).1⟩
  · exact mem_union_right _ (mem_image_of_mem o hp)

end w357961.v174784.w038478
