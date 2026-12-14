import P.M54950
import P.M49599
import P.M04225
import P.M21861

section

open scoped NNReal
noncomputable section
namespace w439130.E.w969710
open w357961 w903466

namespace w753329

variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w372533 (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * w225675 x ^ 2 - w225675 y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [v758105, w889675, w126598, hc, w530770]
  ring

theorem w768133 (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ w225675 x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ w225675 x - w225675 y / 2 + e ^ 2 / c := by
  have h4 := w372533 x y
  have hr : w225675 y ≤ w225675 x + dist y x := by
    have := dist_triangle y x 0
    unfold w225675
    linarith
  have w579870 : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have w190203 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * w225675 x - w225675 y := by linarith
  have w223204 : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ w579870 hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (w225675 x - w225675 y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * w225675 x - w225675 y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA w190203]
    nlinarith [sq_nonneg (w225675 x - w225675 y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end w753329

theorem w775235 : w753329 := fun x y e c hd hc hx => by
  have := w753329.w768133 x y e c hd hc hx
  linarith

end w439130.E.w969710

end

end

section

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

private theorem w965837 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (z : Fin k → M.F)
    (s : ℤ) : w512847 p c z s = w926984 p (w788263 K c) (w072395 c z) ((s : K) : OnePoint K) := rfl

private theorem w494622 {z : Fin k → M.F} (hz : ∀ i, (z i).v463997 = 0) (v : OnePoint K) :
    (w072395 c z v).v463997 = 0 := by
  unfold w072395
  split_ifs
  · exact hz _
  · exact w560912.w745794

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem w562668 (z : Fin k → M.F) (i : Fin k) :
    w072395 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [w072395, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem w376631 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ w788263 K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem w843284 : (w788263 K c).card = k := by
  classical
  rw [w788263, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e),
      Finset.card_univ,
    Fintype.card_fin]
end w739280

private theorem w497072 {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b)
    (hp : b - a < p) :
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
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠
          ((v272779 (h + 2) v : ℤ) : K) := by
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
  have test := w075803.w229568 p V.mass _ _ w821279 (by rw [w843284 hc']; exact w303567)
      (w072395 (v272779 (h + 2)) a)
    (fun _ => 0) (w072395 c' z)
    (fun v => ⟨w494622 ha v, w560912.w745794, w494622 (fun i => (w002935 _).2.1) v⟩)
        (k : ℝ≥0)
    (by rw [w843284 hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ w788263 _ c', w225675 (w072395 c' z v) = k * ν := by
    rw [w376631 hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg w225675 (w562668 hc' z i)
  simp only [w360789, w087532, Finset.sum_const_zero, add_zero, w376631 hc,
      w562668 hc, hz',
    ← w965837] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v)) * G) - G *
      (k * ν - G) ≤
    w530770 (w512847 p (v272779 (h + 2)) a σ) (g σ) at test
  change _ ≤ w530770 (w512847 p (v272779 (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [w659468]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v))) - w469999
      η l / (ν - 1))
      ≤ w530770 (w512847 p (v272779 (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key w400965]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end w439130.E.w969710

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779)

namespace w252970

variable {X : Type*} [MetricSpace X] [w903466 X]

theorem w572884 (x y : X) : w225675 x ≤ w225675 y + dist x y := by
  unfold w225675
  linarith [dist_triangle x y 0]

theorem w415601 (x y : X) : w530770 x y ≤ w225675 x * w225675 y := by
  have h₁ := w572884 x y
  have h₂ := w572884 y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (w225675 x - w225675 y)) * (dist x y + (w225675 x - w225675 y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold w530770
  nlinarith

end w252970

open w252970 in
theorem w144272 : w252970 := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he w573381
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have w217079 : (0 : ℝ) < t := by linarith [hR.w641148]
  have w482674 : 3 / t ≤ 1 := by rw [div_le_one w217079]; linarith [hR.w641148]
  have w568896 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := w572884 (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have w714569 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (v272779 _ v))) - w469999 η l / (ν - 1) ≤
      w225675 (w512847 p (v272779 _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (w573381 v).2.2.1).trans (w415601 _ _)
    rw [(hγ σ).1, mul_comm (w225675 _)] at h
    exact le_of_mul_le_mul_left h w714569
  have w925635 : ∀ v, w225675 (a v) - μ + dist (a v) (γ (v272779 _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, w415551, -, ha⟩ := w573381 v
    obtain ⟨w104049, w104840, -⟩ := hγ (v272779 _ v)
    have w516914 := (hq (v272779 _ v)).1
    have w187941 : dist (y v) (γ (v272779 _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (v272779 _ v)) (γ (v272779 _ v)),
          dist_comm (q (v272779 _ v)) (γ (v272779 _ v))]
    have hay := w572884 (a v) (v467792 v • y v)
    have w626393 := dist_triangle (a v) (v467792 v • y v) (γ (v272779 _ v))
    unfold v467792 at hay w626393 ha
    split_ifs at hay w626393 ha ⊢ with w291978
    · rw [one_smul] at hay w626393 ha
      have hr := w572884 (y v) (q (v272779 _ v))
      rw [hy, w516914] at hr
      rw [hy] at hay
      linarith
    · have w117673 := hH (γ (v272779 _ v)) (y v) e ν (by linarith) (by linarith) (by rw [w104049]; linarith)
      rw [w903466.w889675, hy] at hay
      rw [hy] at w117673
      push_cast at hay w117673
      linarith
  have hsum : ∑ v : Fin (w124642 t + 2), (w225675 (a v) - μ + dist (a v) (γ (v272779 _ v))) ≤
      2 * (2 * e + 2 * r₀) + w124642 t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => w925635 v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, w225675 (a v) - ∑ v, (μ - dist (a v) (γ (v272779 _ v))) =
      ∑ v, (w225675 (a v) - μ + dist (a v) (γ (v272779 _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have w351366 : w053433 t η l ν e (2 * r₀) =
      w469999 η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + w124642 t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold w053433
    ring
  rw [w351366]
  linarith

end w439130.E.w969710

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779)

namespace w895311

section Field
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem w324775 {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    w512847 p c z s = z 0 ⊞₂ z 1 := by
  classical
  have w501155 : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) =
      ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold w512847
  rw [w144377 (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (w501155 0) (w501155 1))
    convert w357515 p _ _ ne
  · intro v w573381
    rcases Finset.mem_insert.1 w573381 with rfl | w573381
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 w573381]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v w573381 hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 w573381
    rw [w501155]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end w895311

open w895311 in
theorem w164158 : w895311 := by
  intro p _ _ V k z r σ hk hz
  have hc := v645675.w224038 (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : w512847 p (v272779 _) z' σ = z 0 ⊞₂ z 1 := by
    rw [w324775 p hc z' (fun v w573381 => ite_eq_left_iff.2 fun h => absurd w573381 h) σ]
    simp [z']
  rw [← two]
  refine (w511303 p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have w278090 : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w278090 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self,
                                                                    zero_add]
  exact sum

end w439130.E.w969710

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466

namespace w809233

theorem w887932 (k : ℕ) : ∑ v : Fin (k + 2), (v467792 v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [v467792, Fin.val_succ]
  ring

end w809233

theorem w761960 : w809233 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj w731726 w027689
  have ok := hs.ok
  obtain ⟨C', rfl, w046396⟩ := w439130.w181769.w508889 (C₀ := 10) hA le_rfl 1
      (w439130.w181769.v836415 (by intro _ _; omega))
  have w046396 := w439130.w181769.w412563.1 w046396 s ok
  have hw := w439130.w181769.w412563.1 w439130.w181769.w889128 s ok
  have w376869 := w439130.w181769.w412563.1 (w439130.w181769.w861565 8 1 (w439130.w181769.w056155 (by norm_num))
    (w439130.w181769.v836415 (by intro _ _; omega))) s ok
  obtain ⟨ht, w326185, w308795⟩ := w439130.w181769.w412563.1 w439130.w181769.w580555 s ok
  rw [pow_one] at w376869
  have hlo : 0 ≤ lo (w439130.w181769.v066965 s) s.lam := by linarith [hw.w406919]
  have e : (w170394 (w439130.w181769.v066965 s) s.lam : ℝ) = lo (w439130.w181769.v066965 s) s.lam :=
      Real.coe_toNNReal _ hlo
  have w513829 : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, w418967⟩ := w046396 U.y₁ U.y₂ _ _ _ _ U.w211068 U.w402857 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := w170394 (w439130.w181769.v066965 s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (w439130.w181769.v594492 s + 1 + (w439130.w181769.v594492 s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (w124642 (w439130.w181769.v594492 s) + 2), ∃ u, A.w152852 u ∧ w322661 u 1 R ∧
      d.D u ≤ v467792 v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (v467792 v • c • w) ≤
          2 ∧ |u.v463997| ≤ 2 := by
    intro v
    have w573381 : (v467792 v : ℝ) ≤ 1 := by unfold v467792; split_ifs <;> norm_num
    obtain ⟨u, fin, w484530, hD, w305471, mean⟩ := (hz.smul hA (v467792 v)).v189190 hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (w439130.w181769.v594492 s + 1 + (w439130.w181769.v594492 s + 1) + 1) := by positivity
        nlinarith [(v467792 v).2])
    exact ⟨u, fin, w484530, hD, by simpa using w305471, by simpa using mean⟩
  choose u fin w484530 hD w305471 mean using round
  have w850081 : ∀ v, (v467792 v • U.g v • c • w).v463997 = 0 := fun v => by
    rw [w560912.w064075, (w099116 _ _).2, hz.mean, mul_zero]
  have w752278 : ∀ v, dist (U.g v • u v) (v467792 v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (v467792 v), _root_.dist_smul]
    exact w305471 v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, w225675 (c • w), ?_, fun v => ⟨(fin v).v481252 _,
    w438137.1 ((w840213 (U.g v)).2 (w484530 v)), by
      rw [(w099116 _ _).2]; exact mean v, by
        rw [w225675, w225675, ← _root_.dist_smul (U.g v) (c • w) 0, w834850], w752278 v,
    (w473092 (w280452 A) _ (w850081 v)).1.trans (w752278 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.w316874 _ (fin v)
      _ ≤ ∑ v, (v467792 v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) :=
          Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, w809233.w887932, e, v333875]
        push_cast
        ring
  · have hti : lo (w439130.w181769.v066965 s) s.lam * s.w109547 1 ≤ 1 := by
      rw [Sc.w109547, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.w135209.v873474 U.lift₂).v873474 w418967).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [w484024]
    refine v645675.w012465 (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.w015129 U.w442218 (fun E E' hE w745764 => ?_) _
        (U.hat p v).1
      (U.hat p v).2
    rw [v645675.w501155, w379801.w460046, w379801.w046540, v746865.w817772, w903466.v039638, e]
    have h₄ := (dist_triangle _ _ _).trans
        (add_le_add h₃ (w933315 _ _ ((𝒮 p).v133105 ((𝒮 p).T.w950745 j 1 E))
      ((𝒮 p).v133105 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' w745764]

end w439130.E.w969710

end

end
