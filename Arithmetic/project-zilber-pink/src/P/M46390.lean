import P.M54950
import P.M49599
import P.M04225
import P.M21861

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779)

section w739280
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def w788263 (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def w072395 (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem w965837 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (z : Fin k → M.F)
    (s : ℤ) : w512847 p c z s = w926984 p (w788263 K c) (w072395 c z) ((s : K) : OnePoint K) := rfl

private theorem w494622 {z : Fin k → M.F} (hz : ∀ i, (z i).v463997 = 0) (v : OnePoint K) :
    (w072395 c z v).v463997 = 0 := by
  unfold w072395
  split_ifs
  · exact hz _
  · exact w560912.w745794

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem w562668 (z : Fin k → M.F) (i : Fin k) : w072395 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [w072395, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem w376631 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ w788263 K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem w843284 : (w788263 K c).card = k := by
  classical
  rw [w788263, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e), Finset.card_univ,
    Fintype.card_fin]
end w739280

private theorem w497072 {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b) (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem w996567 (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((v272779 (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠ ((v272779 (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, v645675.w224038 K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (w497072 (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (w497072 (by omega) (by omega))
  · refine w497072 (p := p) ?_ ?_ e.symm
    · simp only [v272779]; omega
    · simp only [v272779]; omega

theorem w108575 : w553202 := by
  intro p _ _ V n t η l ν q w654594 hν w002935
  unfold w593731 at w002935
  have t0 : 0 < t := by linarith [w654594.w641148]
  have t1 : 1 ≤ t := by linarith [w654594.w641148]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have w794563 : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [w654594.par.w079641])
  have w105799 : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [w654594.pow, pow_add t 7 13, w654594.w641148]
  have hh : (w124642 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at w002935 hl w794563
  generalize hH : w124642 t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [w654594.par.lp]
    exact_mod_cast this
  have w303567 : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := w996567 (AlgebraicClosure (ZMod p)) hp
  have w450000 : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := w512847 p c' z
  have hz : ∑ i, w225675 (z i) = k * ν := by simp [z, fun σ => (w002935 σ).1]
  have w783511 : ∀ σ, w225675 (g σ) = w225675 (g 0) := fun σ => by
    simp only [g, w965837]
    exact w862496 p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * w225675 (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := w002935 σ
  obtain ⟨low, w305471⟩ := hg (g σ) rfl
  have w254702 : w225675 ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * w225675 (g σ) := by rw [w889675]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, w903466.v039638]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one w450000).2 hl)
  refine ⟨by rw [w254702, w783511], hdist, fun a ha => ?_⟩
  set G := w225675 (g σ) with hG
  have w400965 : 0 ≤ G := w603083 _
  rw [← w783511 σ, ← hG]
  have key : k * ν - G ≤ w469999 η l / (ν - 1) := by
    have w214124 : 0 ≤ k * ν - G := by linarith [(w100240 p hc' z σ).trans_eq hz]
    have w040689 : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := v645675.w324380 (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, w254702, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have w823203 : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [w654594.w641148]
    have w654377 : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) w450000.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ w450000.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * w469999 η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) w214124]
    exact le_of_mul_le_mul_left this (by positivity)
  have w821279 : Disjoint (w788263 (AlgebraicClosure (ZMod p)) (v272779 (h + 2))) (w788263 _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [w788263, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := w075803.w229568 p V.mass _ _ w821279 (by rw [w843284 hc']; exact w303567) (w072395 (v272779 (h + 2)) a)
    (fun _ => 0) (w072395 c' z)
    (fun v => ⟨w494622 ha v, w560912.w745794, w494622 (fun i => (w002935 _).2.1) v⟩) (k : ℝ≥0)
    (by rw [w843284 hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ w788263 _ c', w225675 (w072395 c' z v) = k * ν := by
    rw [w376631 hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg w225675 (w562668 hc' z i)
  simp only [w360789, w087532, Finset.sum_const_zero, add_zero, w376631 hc, w562668 hc, hz',
    ← w965837] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v)) * G) - G * (k * ν - G) ≤
    w530770 (w512847 p (v272779 (h + 2)) a σ) (g σ) at test
  change _ ≤ w530770 (w512847 p (v272779 (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [w659468]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v))) - w469999 η l / (ν - 1))
      ≤ w530770 (w512847 p (v272779 (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key w400965]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end w439130.E.w969710
