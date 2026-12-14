module
public import P.M09210

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Matrix UpperHalfPlane

namespace w998792

private lemma w522597 {v : Fin 3 → ℤ} (w573381 : v ⬝ᵥ v ≤ 38) (i : Fin 3) : |v i| ≤ 6 := by
  simp only [dotProduct, Fin.sum_univ_three] at w573381
  have h0 := mul_self_nonneg (v 0)
  have h1 := mul_self_nonneg (v 1)
  have h2 := mul_self_nonneg (v 2)
  have hi : v i * v i ≤ 38 := by fin_cases i <;> simp <;> nlinarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma w124355 {p : ℕ} (hp : 20 ≤ p) {v w : Fin 3 → ℤ} (w573381 : v ⬝ᵥ v ≤ 38)
    (hw : w ⬝ᵥ w ≤ 38) (h : (fun i => (v i : ZMod p)) = fun i => (w i : ZMod p)) : v = w := by
  funext i
  have hd : (p : ℤ) ∣ w i - v i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h i)
  have w731994 := w522597 w573381 i
  have hwi := w522597 hw i
  have hlt : |w i - v i| < p := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast hp
    rw [abs_lt] at *; rw [abs_le] at w731994 hwi; constructor <;> linarith
  linarith [Int.eq_zero_of_abs_lt_dvd hd hlt]

private lemma v257294 (h : w871788) {p n : ℕ} [Fact p.Prime]
    {κ : (Fin 3 → ℤ) → ℤ} (hp : 20 ≤ p) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19)
    (hκ : w787283 n κ) (v₀ : Fin 3 → ℤ) (w573381 : v₀ ⬝ᵥ v₀ = 2 * n) (w911673 : (6 : ℤ) ∣ ∑ i, v₀ i) :
    ∃ (x : Fin 3 → ZMod p) (τ : ℍ), w453003 κ τ x ≠ 0 := by
  have w959454 : (2 * n : ℤ) ≤ 38 := by rcases hn with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨b, hb, w055743⟩ := h p n κ hp hn hκ (fun i => (v₀ i : ZMod p))
  have w021028 : b 0 = κ v₀ := by
    rw [w055743, finsum_eq_single _ v₀]
    · rw [finsum_eq_if, ite_eq_left ⟨w573381, rfl⟩]
    · intro w hw
      rw [finsum_eq_if, ite_eq_right]
      rintro ⟨w503105, hwx⟩
      exact hw (w124355 hp (w503105 ▸ w959454) (w573381 ▸ w959454) hwx)
  have w336326 : κ v₀ ≠ 0 := by
    intro h0
    have := hκ.1 v₀
    rw [ite_eq_left ⟨w911673, by rw [w573381]⟩, h0] at this
    norm_num at this
  refine ⟨fun i => (v₀ i : ZMod p), ?_⟩
  by_contra w264725
  push Not at w264725
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsum : ∀ τ : ℍ, HasSum (fun m => (b m : ℂ) • Function.Periodic.qParam p τ ^ m)
      ((fun _ : ℍ => (0 : ℂ)) τ) := by
    intro τ
    simpa [smul_eq_mul, w264725 τ] using (hb τ).2
  have ht := tendsto_atImInfty_of_hasSum_qExpansion hpos hsum
  have w783849 : ((b 0 : ℤ) : ℂ) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  exact w336326 (by rw [← w021028]; exact_mod_cast w783849)

end w998792

open w998792 in
theorem w785294 (h : w871788) : w343133 := by
  intro p n _ κ hp hn hκ
  rcases hn with rfl | rfl | rfl | rfl
  · exact v257294 h hp (by norm_num) hκ ![1, -1, 0] (by decide) (by decide)
  · exact v257294 h hp (by norm_num) hκ ![3, 2, 1] (by decide) (by decide)
  · exact v257294 h hp (by norm_num) hκ ![4, -3, -1] (by decide) (by decide)
  · exact v257294 h hp (by norm_num) hκ ![6, 1, -1] (by decide) (by decide)

end w439130.v262029.v131027
