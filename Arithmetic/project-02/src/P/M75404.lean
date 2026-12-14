module
public import P.M48077

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.v631890
open w439130.V.v801307 NumberField Module w351061
open w439130.v896959 (w168457 w627752)

namespace w531749

theorem w119883 (w727006 : w291650) {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (y : ι → 𝓞 F)
    {B : ℝ} (hB : 0 ≤ B) (hy : ∀ i ∈ s, w168457 (y i) ≤ B) : w168457 (∑ i ∈ s, y i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((w727006 F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, v023688, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have w081924 := ((w727006 F).2 (y a) (∑ i ∈ s, y i)).2.1
    have hya := hy a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have hcard : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have hmax : max (w168457 (y a)) (w168457 (∑ i ∈ s, y i)) ≤ B + s.card := max_le_iff.2 ⟨by linarith, hs⟩
    push_cast
    linarith

theorem w236424 {R φ : Type} [CommRing R] [Fintype φ] {L₀ x : R} {L : φ → R}
    (hx : x ∈ Ideal.span (insert L₀ (Set.range L))) : ∃ (a : φ → R) (b : R), x = ∑ f, a f * L f + b * L₀ := by
  obtain ⟨b, z, hz, rfl⟩ := Ideal.mem_span_insert.1 hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  exact ⟨a, b, add_comm _ _⟩

theorem v113756 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) x
  rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at h

end w531749

open w531749 in
theorem w344208 : w531749 := by
  intro w727006 residue d φ _
  obtain ⟨C, hC⟩ := residue d
  refine ⟨2 * (d : ℝ) + max C 0 + Fintype.card φ + 3, ?_⟩
  intro F _ _ hd L₀ L x H w706792 w795290 w457471 w226872 hxH hx
  have hD1 : 1 ≤ w627752 F := (w727006 F).1
  have hH : 1 ≤ H := hD1.trans w795290
  obtain ⟨a, b, hab⟩ := w236424 hx
  have hm : Algebra.norm ℤ L₀ ≠ 0 := Algebra.norm_ne_zero_iff.2 w706792
  obtain ⟨c, hc⟩ := v113756 L₀
  choose r hr using fun f => hC F hd (a f) (Algebra.norm ℤ L₀) hm
  choose h hh using fun f => (hr f).1
  have ha : ∀ f, a f = r f + L₀ * c * h f := fun f => by
    rw [← hc, ← hh f]
    ring
  have hsum : ∑ f, L₀ * c * h f * L f = c * (∑ f, h f * L f) * L₀ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have heq : x = ∑ f, r f * L f + (b + c * ∑ f, h f * L f) * L₀ := by
    rw [hab]
    simp only [ha, add_mul, Finset.sum_add_distrib]
    rw [hsum]
    ring
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w819175 : 0 ≤ max C 0 := le_max_right _ _
  have hcard : (0 : ℝ) ≤ Fintype.card φ := Nat.cast_nonneg _
  have w159769 : v023688 (Algebra.norm ℤ L₀) ≤ d * H := by
    have := ((w727006 F).2 L₀ 0).2.2.2.2.2.2.1
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left w457471 w579870)
  have hCD : C * w627752 F ≤ max C 0 * H :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith)).trans (mul_le_mul_of_nonneg_left w795290 w819175)
  have hr' : ∀ f, w168457 (r f) ≤ (d + max C 0) * H := fun f => by
    have := (hr f).2
    nlinarith
  have hK : (d + max C 0) * H ≤ (2 * (d : ℝ) + max C 0 + Fintype.card φ + 3) * H := by
    nlinarith
  refine ⟨r, b + c * ∑ f, h f * L f, heq, fun f => (hr' f).trans hK, ?_⟩
  set μ := b + c * ∑ f, h f * L f
  have hμ : μ * L₀ = x + -∑ f, r f * L f := by
    rw [heq]
    ring
  have w220495 : ∀ f ∈ Finset.univ, w168457 (r f * L f) ≤ (d + max C 0 + 1) * H := fun f _ => by
    have := ((w727006 F).2 (r f) (L f)).1
    have := hr' f
    have := w226872 f
    nlinarith
  have hS := w119883 w727006 Finset.univ (fun f => r f * L f) (by nlinarith) w220495
  rw [Finset.card_univ] at hS
  have hneg := ((w727006 F).2 (∑ f, r f * L f) 0).2.2.1
  have w081924 := ((w727006 F).2 x (-∑ f, r f * L f)).2.1
  have w157548 := ((w727006 F).2 μ L₀).2.2.2.2.1 w706792
  have w440636 := ((w727006 F).2 L₀ 0).2.2.2.1
  rw [hd] at w157548
  rw [hμ] at w157548
  have hmax : max (w168457 x) (w168457 (-∑ f, r f * L f)) ≤ (d + max C 0 + 1) * H + Fintype.card φ :=
    max_le_iff.2 ⟨by nlinarith, by linarith⟩
  have w718289 : ((d : ℝ) - 1) * w168457 L₀ ≤ d * H := by nlinarith
  nlinarith

end w439130.v262029.w487073.v631890
