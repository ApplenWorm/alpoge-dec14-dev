module
public import P.M93831
import P.M11466

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

namespace w396235

theorem w198627 {A : v746865} (y x : A.M.F) {ρ : ℝ≥0} (hρ : 0 < (ρ : ℝ)) :
    w225675 (y ⊞₂ ρ • x) * w225675 x - ρ * w225675 x ^ 2 ≤ w530770 y x + w225675 y ^ 2 / (2 * ρ) := by
  have hN2 : w225675 (y ⊞₂ ρ • x) ^ 2 = w225675 y ^ 2 + (ρ : ℝ) ^ 2 * w225675 x ^ 2 + 2 * ρ * w530770 y x := by
    rw [w909958, w889675, w659468]; ring
  have hq : w225675 (y ⊞₂ ρ • x) * w225675 x - ρ * w225675 x ^ 2 - w530770 y x ≤ w225675 y ^ 2 / (2 * ρ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (w225675 (y ⊞₂ ρ • x) - ρ * w225675 x)]
  linarith

end w396235

open w396235

theorem w870027 : ∃ C : ℝ, 0 < C ∧ ∀ (w : w178017) (y x : w.A.M.F) (R D o Hx Rx w720778 T : ℝ) (ρ t : ℝ≥0)
    (Qs : Finset Nat.Primes) (γ : Nat.Primes → ℝ), y.v463997 = 0 → w.v090508 y R D o → w950391 w.A x →
    w225675 x ^ 2 ≤ Hx → w.v090508 (ρ • x) Rx w720778 (1 / (4 * T)) → 1 ≤ R → 1 ≤ Hx → 1 ≤ Rx → 0 ≤ w720778 →
    100 ≤ T → 0 ≤ o → o ≤ 1 → 1 ≤ ρ →
    (∀ P ∈ Qs, γ P ≤ w.w726261 P y (t • x)) →
      w.v090508 (y ⊞₂ ρ • x) (2 * (R + Rx + 4))
        (D - ∑ P ∈ Qs, Real.log P * γ P +
          t * (∑ P ∈ Qs, Real.log P) * (w530770 y x + w225675 y ^ 2 / (2 * ρ)) +
          C * t * (∑ P ∈ Qs, Real.log P) * (o + 1 / T) * Real.sqrt Hx + w720778 +
          2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T))
        (o + 1 / T) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w y x R D o Hx Rx w720778 T ρ t Qs γ hy0 hyA hx hxH w840784 hR hH w593010 w434634 hT w116903 w122121 hρ hγ
  obtain ⟨x₀, hx₀, hxe⟩ := hx
  have w404670 : 0 < T := by linarith
  have w653026 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have w401770 : (0 : ℝ) < ρ := by linarith
  have w846707 : (0 : ℝ) ≤ t := t.coe_nonneg
  have hx0 : x.v463997 = 0 := by rw [← hxe]; exact (w.A.tow058570.w292090 hx₀).1
  have hnx : w225675 x ≤ Real.sqrt Hx := (le_abs_self _).trans (Real.abs_le_sqrt hxH)
  have hp0 : (ρ • x).v463997 = 0 := by rw [w560912.w064075, hx0, mul_zero]
  obtain ⟨w₁, h₁, hd₁⟩ := hyA
  have w731726 : w.d.D w₁ ≤ D := h₁.ht
  let ν : v746865.v001272 w.A :=
    ⟨Qs, fun P => (w.A.pl P).v885041 (t • x), fun P => ((w.A.pl P).w453492 (t • x) (t • x)).2.1⟩
  have hδ : (0 : ℝ) < 1 / (16 * T) := by positivity
  have hδ1 : 1 / (16 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨v, w573381, w672845, hν⟩ := w848870 w h₁ hp0 w840784 hδ hδ1 hR w593010 rfl rfl
  have w275676 := hν ν
  simp only [w662189] at w275676
  have w379370 : 2 * (R + Rx + 4) / (1 / (16 * T)) = 32 * (R + Rx + 4) * T := by field_simp; ring
  rw [w379370] at w275676
  have hE : 1 / (4 * T) + 8 * (1 / (16 * T)) ≤ 1 / T := by
    have : 1 / (4 * T) + 8 * (1 / (16 * T)) = 3 / 4 * (1 / T) := by field_simp; ring
    rw [this]
    have : 0 < 1 / T := by positivity
    linarith
  have w829029 : ∀ z : w.A.M.F, z.v463997 = 0 → z.w219048 = z := fun z hz => by
    rw [w560912.w219048, hz, neg_zero, w560912.w352774]
  have w767979 : (t • x).v463997 = 0 := by rw [w560912.w064075, hx0, mul_zero]
  have w032931 : (y ⊞₂ ρ • x).v463997 = 0 := by rw [w560912.w115079, hy0, hp0, add_zero]
  set L := ∑ P ∈ Qs, Real.log (P : ℕ) with hL
  have w262360 : 0 ≤ L := Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have w082701 : w606687 ν = L * (t * w225675 x) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * dist ((w.A.pl P).v885041 (t • x)) v887503.o = L * (t * w225675 x)
    rw [hL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [(w.A.pl P).w128974, w829029 _ w767979, w889675]
  have hts' : w606687 ν ≤ L * t * Real.sqrt Hx := by
    rw [w082701, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hnx (mul_nonneg w262360 w846707)
  have w128540 : 0 ≤ w606687 ν := w874321 ν
  have hby : ∑ P ∈ Qs, Real.log (P : ℕ) * γ P ≤ w228578 ν y := by
    show _ ≤ ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b y ((w.A.pl P).v885041 (t • x))
    exact Finset.sum_le_sum fun P hP =>
      mul_le_mul_of_nonneg_left (hγ P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have w328243 : w228578 ν (y ⊞₂ ρ • x) - w228578 ν (ρ • x) ≤
      t * L * (w530770 y x + w225675 y ^ 2 / (2 * ρ)) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (y ⊞₂ ρ • x) ((w.A.pl P).v885041 (t • x)) -
        ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (ρ • x) ((w.A.pl P).v885041 (t • x)) ≤ _
    rw [← Finset.sum_sub_distrib, hL, mul_comm (t : ℝ), mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun P _ => ?_
    have w463900 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ w463900
    have w974735 := (le_abs_self _).trans ((w.A.pl P).w459121 (y ⊞₂ ρ • x) ((w.A.pl P).v885041 (t • x)))
    rw [(w.A.pl P).w128974, w829029 _ w032931, w829029 _ w767979, w889675] at w974735
    have hlo := ((w.A.pl P).w429547 (ρ • x) (t • x)).1
    rw [w829029 _ hp0, w829029 _ w767979, w335579, w206583] at hlo
    have hk' := mul_le_mul_of_nonneg_left (w198627 y x w401770) w846707
    have e1 : (t : ℝ) * (w225675 (y ⊞₂ ρ • x) * w225675 x - ρ * w225675 x ^ 2) =
        w225675 (y ⊞₂ ρ • x) * (t * w225675 x) - ρ * t * w225675 x ^ 2 := by ring
    linarith
  have hw₁ := (abs_le.mp (w799140 ν w₁ y)).1
  have w066880 : dist w₁ y * w606687 ν ≤ o * w606687 ν := mul_le_mul_of_nonneg_right hd₁ w128540
  have hdist : dist v (y ⊞₂ ρ • x) ≤ o + 1 / T := by
    have h1 := dist_triangle v (w₁ ⊞₂ ρ • x) (y ⊞₂ ρ • x)
    have h2 := w933315 w₁ (ρ • x) y (ρ • x)
    rw [dist_self] at h2
    linarith
  have w920957 := (abs_le.mp (w799140 ν v (y ⊞₂ ρ • x))).2
  have hvv' : dist v (y ⊞₂ ρ • x) * w606687 ν ≤ (o + 1 / T) * w606687 ν :=
    mul_le_mul_of_nonneg_right hdist w128540
  have w904047 := mul_le_mul_of_nonneg_right hE w128540
  have w032394 : (2 * o + 2 * (1 / T)) * w606687 ν ≤ 100 * t * L * (o + 1 / T) * Real.sqrt Hx := by
    have h1 : (2 * o + 2 * (1 / T)) * w606687 ν ≤ (2 * (o + 1 / T)) * (L * t * Real.sqrt Hx) :=
      mul_le_mul (by linarith) hts' w128540 (by positivity)
    have h2 : 0 ≤ (o + 1 / T) * (L * t * Real.sqrt Hx) := by positivity
    have w694113 : 100 * (t : ℝ) * L * (o + 1 / T) * Real.sqrt Hx = 100 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by
      ring
    have w033666 : 2 * (o + 1 / T) * (L * t * Real.sqrt Hx) = 2 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by ring
    linarith
  have e2 : (2 * o + 2 * (1 / T)) * w606687 ν =
      o * w606687 ν + (o + 1 / T) * w606687 ν + 1 / T * w606687 ν := by ring
  refine ⟨v, ⟨w573381.fin, w573381.mean, w573381.range, ?_⟩, hdist⟩
  linarith only [w275676, w731726, hw₁, w066880, w920957, hvv', w904047, hby, w328243, w032394, e2]

end w920300
