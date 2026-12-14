import Mathlib
import P.M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

variable {g : ℕ}

private lemma w709424 {J a : v460876 g ℝ} : a ∈ pp J ↔ a * J + J * a = 0 := by
  simp [pp]

private lemma w985104 (x p q : v460876 g ℝ) :
    x * (p * q - q * p) - (p * q - q * p) * x =
      ((x * p - p * x) * q - q * (x * p - p * x)) + (p * (x * q - q * x) - (x * q - q * x) * p) := by
  noncomm_ring

private lemma w379219 (P : Submodule ℝ (v460876 g ℝ)) (x : v460876 g ℝ)
    (h1 : ∀ p ∈ P, x * p - p * x ∈ P ⊔ w162415 (P : Set (v460876 g ℝ)))
    (h2 : ∀ p ∈ P, ∀ q ∈ P, x * (p * q - q * p) - (p * q - q * p) * x ∈ P ⊔ w162415 (P : Set (v460876 g ℝ))) :
    v645707 x (P ⊔ w162415 (P : Set (v460876 g ℝ))) := by
  intro a ha
  let D : v460876 g ℝ →ₗ[ℝ] v460876 g ℝ := LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x
  have hle : P ⊔ w162415 (P : Set (v460876 g ℝ)) ≤ (P ⊔ w162415 (P : Set (v460876 g ℝ))).comap D := by
    refine sup_le (fun p hp => by simpa [D] using h1 p hp) (Submodule.span_le.2 ?_)
    rintro _ ⟨p, hp, q, hq, rfl⟩
    simpa [D] using h2 p hp q hq
  simpa [D] using hle ha

private lemma w453982 {J c p : v460876 g ℝ} (hc : J * c - c * J = 0) (hp : p ∈ pp J) :
    c * p - p * c ∈ pp J := by
  rw [w709424] at hp ⊢
  have e : (c * p - p * c) * J + J * (c * p - p * c) =
      c * (p * J + J * p) - (p * J + J * p) * c + (J * c - c * J) * p + p * (J * c - c * J) := by
    noncomm_ring
  rw [e, hp, hc]
  simp

private lemma w118247 {J d p : v460876 g ℝ} (hd : d ∈ pp J) (hp : p ∈ pp J) :
    J * (d * p - p * d) - (d * p - p * d) * J = 0 := by
  rw [w709424] at hd hp
  have e : J * (d * p - p * d) - (d * p - p * d) * J =
      (d * J + J * d) * p - d * (p * J + J * p) - (p * J + J * p) * d + p * (d * J + J * d) := by
    noncomm_ring
  rw [e, hd, hp]
  simp

private lemma w533893 {J c : v460876 g ℝ} {L : Submodule ℝ (v460876 g ℝ)}
    (hc : J * c - c * J = 0) (w916902 : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L) :
    v645707 c ((L ⊓ pp J) ⊔ w162415 ((L ⊓ pp J : Submodule ℝ _) : Set (v460876 g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L ⊓ pp J := fun p hp =>
    ⟨w916902 p hp, w453982 hc hp.2⟩
  refine w379219 _ c (fun p hp => Submodule.mem_sup_left (hP p hp)) ?_
  intro p hp q hq
  rw [w985104]
  exact Submodule.mem_sup_right (add_mem (Submodule.subset_span ⟨_, hP p hp, q, hq, rfl⟩)
    (Submodule.subset_span ⟨p, hp, _, hP q hq, rfl⟩))

private lemma w598245 {J d : v460876 g ℝ} {L : Submodule ℝ (v460876 g ℝ)}
    (hL : ∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) (hd : d ∈ L ⊓ pp J) :
    v645707 d ((L ⊓ pp J) ⊔ w162415 ((L ⊓ pp J : Submodule ℝ _) : Set (v460876 g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, ∀ q ∈ L ⊓ pp J,
      (d * p - p * d) * q - q * (d * p - p * d) ∈ L ⊓ pp J := fun p hp q hq =>
    ⟨hL _ (hL d hd.1 p hp.1) q hq.1, w453982 (w118247 hd.2 hp.2) hq.2⟩
  refine w379219 _ d
    (fun p hp => Submodule.mem_sup_right (Submodule.subset_span ⟨d, hd, p, hp, rfl⟩)) ?_
  intro p hp q hq
  rw [w985104, ← neg_sub ((d * q - q * d) * p)]
  exact Submodule.mem_sup_left (sub_mem (hP p hp q hq) (hP q hq p hp))

theorem w948246 : w771673 := by
  intro g J L w513829 hL hN
  constructor
  · exact w533893 (sub_self _) (fun p hp => hN p hp.1)
  · intro b hb
    have h1 : J * (J * b) = -b := by rw [← mul_assoc, w513829, neg_one_mul]
    have h2 : b * J * J = -b := by rw [mul_assoc, w513829, mul_neg_one]
    have h3 : J * b * J * J = -(J * b) := by rw [mul_assoc, w513829, mul_neg_one]
    have h4 : J * (J * b * J) = -(b * J) := by
      rw [← mul_assoc, ← mul_assoc, w513829, neg_one_mul, neg_mul]
    have w842380 : b + J * b * J ∈ L := by
      have e : b + J * b * J = (-2⁻¹ : ℝ) • (J * (J * b - b * J) - (J * b - b * J) * J) := by
        rw [mul_sub, sub_mul, h1, h2, ← mul_assoc]
        module
      rw [e]
      exact L.smul_mem _ (hN _ (hN b hb))
    have w971338 : b + J * b * J ∈ L ⊓ pp J := by
      refine ⟨w842380, w709424.2 ?_⟩
      rw [add_mul, mul_add, h3, h4]
      abel
    have w916902 : b - J * b * J ∈ L := by
      have e : b - J * b * J = b + b - (b + J * b * J) := by abel
      rw [e]
      exact sub_mem (add_mem hb hb) w842380
    have w277847 : J * (b - J * b * J) - (b - J * b * J) * J = 0 := by
      rw [mul_sub, sub_mul, h3, h4]
      abel
    have hc := w533893 w277847 (fun p hp => hL _ w916902 p hp.1)
    have he := w598245 hL w971338
    intro a ha
    have e : b * a - a * b = (2⁻¹ : ℝ) • (((b - J * b * J) * a - a * (b - J * b * J)) +
        ((b + J * b * J) * a - a * (b + J * b * J))) := by
      simp only [sub_mul, add_mul, mul_sub, mul_add]
      module
    rw [e]
    exact Submodule.smul_mem _ _ (add_mem (hc a ha) (he a ha))

end w810138.w468798
