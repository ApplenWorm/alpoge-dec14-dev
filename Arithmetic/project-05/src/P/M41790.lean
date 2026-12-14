module
public import P.M48077

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.v631890
open w439130.V.v801307 NumberField Module w351061
open w439130.v896959 (w168457 w627752)

namespace w465182

theorem w940089 (F : Type) [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem w074333 (F : Type) [Field F] [NumberField F] (c : ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, w940089]

theorem w819878 {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ Fintype.card ζ * H := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => ht (z i)) H (fun i _ => hz i)
  simpa [nsmul_eq_mul] using h

end w465182

open w465182 in
theorem w158675 : w465182 := by
  intro w727006 w392772 ideal w683469 d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ + 2 * d + 2 * (d : ℝ) ^ 2, ?_⟩
  intro F _ _ hd z H hH hz
  obtain ⟨w970660, w947525⟩ := w727006 F
  obtain ⟨I, hI, hden, hnorm, hunit⟩ := ideal F ζ z
  have w152520 : 0 ≤ H := by linarith
  have w372449 : (0 : ℝ) < d := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  have w595136 : 0 ≤ Real.log (Ideal.absNorm I) := Real.log_natCast_nonneg _
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm I) / d with w467053
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * t v = Real.log (Ideal.absNorm I) := by
    rw [w467053, w074333, hd]; field_simp
  obtain ⟨n, hnI, w143865, hsize⟩ := w392772 F I hI t hsum.ge
  rw [hd] at hsize
  refine ⟨n, w143865, hden n hnI, ?_, ?_⟩
  ·
    have w280082 : Real.log (Ideal.absNorm I) ≤ (d : ℝ) ^ 2 * (Fintype.card ζ * H) := by
      have := w819878 z H hz
      rw [hd] at hnorm
      calc _ ≤ _ := hnorm
        _ ≤ _ := by gcongr
    have htv : Real.log (Ideal.absNorm I) / d ≤ Real.log (Ideal.absNorm I) := by
      rw [div_le_iff₀ w372449]
      have : (1 : ℝ) ≤ d := by
        rw [← hd]; exact_mod_cast Module.finrank_pos
      nlinarith
    set L := (d : ℝ) ^ 2 * Fintype.card ζ * H + 2 * d * H with hL
    have w262360 : 0 ≤ L := by positivity
    have hle : w168457 n ≤ L := by
      rw [(w947525 n n).2.2.2.2.2.2.2.2.1 L w262360]
      intro v
      have w573381 : 0 < v (n : F) := by
        rw [InfinitePlace.pos_iff]; exact_mod_cast w143865
      have h1 := (abs_le.mp (hsize v)).2
      have h2 : Real.log (v (n : F)) ≤ L := by
        simp only [w467053] at h1
        have : 2 * (d : ℝ) * w627752 F ≤ 2 * d * H := by gcongr
        nlinarith
      calc v (n : F) = Real.exp (Real.log (v (n : F))) := (Real.exp_log w573381).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h2
    calc w168457 n ≤ L := hle
      _ ≤ _ := by
        rw [hL]
        have : 0 ≤ 2 * (d : ℝ) ^ 2 * H := by positivity
        nlinarith
  ·
    have hfin := w683469 F I n hnI w143865 {w | ∀ i, w (z i) ≤ 1} (fun w hw => hunit w hw)
    have w159769 : v023688 (Algebra.norm ℤ n) =
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F)) := (w947525 n n).2.2.2.2.2.2.2.1 w143865
    have w261224 : v023688 (Algebra.norm ℤ n) ≤ Real.log (Ideal.absNorm I) + 2 * (d : ℝ) ^ 2 * w627752 F := by
      rw [w159769]
      calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F))
          ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (t v + 2 * d * w627752 F) := by
            gcongr with v
            exact (abs_le.mp (hsize v)).2 |> fun h => by linarith
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, hsum, w074333, hd]
            ring
    have w539228 : -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤
        2 * (d : ℝ) ^ 2 * w627752 F := by
      have := hfin
      simp only [Set.mem_ofPred_eq] at this
      linarith
    have hcard : 0 ≤ ((d : ℝ) ^ 2 * Fintype.card ζ + 2 * d) * w627752 F := by
      have : (0 : ℝ) ≤ w627752 F := by linarith
      positivity
    nlinarith

end w439130.v262029.w487073.v631890
