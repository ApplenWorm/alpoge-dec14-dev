import P.M55303

namespace w439130.w285463.v296206
open AlgebraicGeometry Module NumberField Height v861911

theorem w920146 {E : Type} [Field E] [NumberField E] {C : w285463 E} {Y : Set C.v294081} {n : ℕ} {H H' : ℝ}
    (h : H ≤ H') : w474908 Y n H → w474908 Y n H' := by
  rintro ⟨E', L, _, _, _, _, _, e, z, G, h1, h2, h3, h4, h5, w911673⟩
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (finrank E E'))
  exact ⟨E', L, _, ‹_›, _, _, _, e, z, G, h1, h2, h3, h4, h5.trans this, fun y hy =>
    (w911673 y hy).imp fun _ => And.imp_right (Or.imp_right (Exists.imp fun _ => And.imp_right fun t => t.trans this))⟩

theorem w070014 : w037454 := by
  intro _ hB hC g n hf hp Φ ν ν' s r k ha hm hk hs d ε hε
  obtain ⟨N₀, A, hA⟩ := hp d
  obtain ⟨c, hc⟩ := hC Φ ν ν' s r k n N₀ ha hm hs
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge ((k + 1) * c * |A| / (ε / 2))
  obtain ⟨m, hmm, M, N, hc⟩ := hc m₀
  obtain ⟨c', hc'⟩ := hB m k M N (by omega)
  obtain ⟨B, hf⟩ := hf d (ε / 2) (half_pos hε)
  refine ⟨B + ((k + 1) * c * (|A| + d) + |c'| * d), fun F E _ _ _ _ _ P σ S hd hg hS t i a b hi hz ha hb => ?_⟩
  have hP : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have key := hc' E σ.C σ.x _ ν ν' a b _ _ ha.1 hb.1 (hc E ⟨σ.C, t, i, hi⟩ σ.x σ.y (finrank F E * bound S |A| |A| |A|)
    σ.injective (fun h => P.off (σ.point ▸ hz.le h)) (fun j => hz.ge (σ.divisor.ge ⟨j, rfl⟩)) (by
      rw [bound]
      positivity) (w920146 (by
      have := le_abs_self A
      rw [bound, bound]
      gcongr) (hA F E P σ S hd hg hS)) a b ha hb) (by
    have := hf F E P σ S hd hg hS m (by omega)
    rwa [← hz] at this)
  have w125541 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (finrank_mul_finrank ℚ F E).symm
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : (k + 1) * c * |A| ≤ m * k * (ε / 2) := by
    rw [div_le_iff₀ (half_pos hε)] at hm₀
    have : (m₀ : ℝ) ≤ m * k := by exact_mod_cast hmm.le.trans (Nat.le_mul_of_pos_right m hk)
    exact hm₀.trans (by gcongr)
  have h5 : (k + 1) * c * (|A| + finrank ℚ F) + c' * finrank ℚ F ≤ m * k * ((k + 1) * c * (|A| + d) + |c'| * d) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 h2))
    have := le_abs_self c'
    gcongr
  refine le_of_mul_le_mul_left (key.trans ?_) (zero_lt_one.trans_le h1)
  have w911673 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h4 (add_nonneg hP hD)) h5)
    (Nat.cast_nonneg (finrank F E))
  rw [w125541, bound, bound, bound]
  linarith

end w439130.w285463.v296206
