module
public import P.M04600
public import P.M35764

@[expose] public section

namespace w439130.w409989.w451509

namespace w254267

theorem w811497 (hper : w932438) (w096069 : w561676)
    (hdiff : w133404) {g j z N : ℕ} (hg : 1 ≤ g) (hz : z = 8 * (g + 1) * (j + 1) + 1)
    (hMN : 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N) (w419551 : 8 * (j + 1) * z.factorial ^ 2 ≤ N) :
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ w653881 m = g}.ncard : ℝ) / N -
        ({m : ℕ | m < z.factorial ^ 2 ∧ w543644 z g m}.ncard : ℝ) / (z.factorial ^ 2 : ℕ)| ≤
      1 / (2 * ((j : ℝ) + 1)) := by
  have w190203 : 0 < z.factorial ^ 2 := by positivity
  have w128625 : (0 : ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (by positivity) w419551
    exact_mod_cast this
  have w318476 : 8 * ((j : ℝ) + 1) * ((z.factorial ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast w419551
  have w484762 : (z : ℝ) = 8 * ((g : ℝ) + 1) * ((j : ℝ) + 1) + 1 := by rw [hz]; push_cast; ring
  have hcb := w694841.w158559 (g := g) (z := z) (M := 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1)
    (N := N) (η := 1 / (4 * ((j : ℝ) + 1))) (by positivity)
    (by rw [w484762]; field_simp; nlinarith)
    (by push_cast; field_simp; nlinarith) hMN
  have w361782 := hdiff z g N (by omega) hg
  have hpc := hper (w543644 z g) _ w190203 (fun m => w096069 z g m) N
  have w255358 : (0 : ℝ) < ((z.factorial ^ 2 : ℕ) : ℝ) := by exact_mod_cast w190203
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ w653881 m = g}.ncard : ℝ) = a at *
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ w543644 z g m}.ncard : ℝ) = b at *
  generalize ({m : ℕ | m < z.factorial ^ 2 ∧ w543644 z g m}.ncard : ℝ) = c at *
  generalize ((z.factorial ^ 2 : ℕ) : ℝ) = q at *
  have w969836 : 2 * q ≤ 1 / (4 * ((j : ℝ) + 1)) * N := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; nlinarith
  have w446516 : |a - c / q * N| ≤ 1 / (2 * ((j : ℝ) + 1)) * N := by
    calc |a - c / q * N| ≤ |a - b| + |b - c / q * N| := abs_sub_le a b _
      _ ≤ 1 / (4 * ((j : ℝ) + 1)) * N + 1 / (4 * ((j : ℝ) + 1)) * N := by linarith
      _ = 1 / (2 * ((j : ℝ) + 1)) * N := by field_simp; ring
  have e : a / N - c / q = (a - c / q * N) / N := by field_simp
  rw [e, abs_div, abs_of_pos w128625, div_le_iff₀ w128625]
  exact w446516

end w254267

open w254267 in
theorem w076536 : w254267 := by
  intro hper w096069 hdiff g hg j N N' hN hN'
  have hM : ∀ {N}, w480848 g j ≤ N → 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N :=
    fun h => by unfold w480848 at h; omega
  have hq : ∀ {N}, w480848 g j ≤ N → 8 * (j + 1) * (8 * (g + 1) * (j + 1) + 1).factorial ^ 2 ≤ N :=
    fun h => by unfold w480848 at h; omega
  have h1 := w811497 hper w096069 hdiff hg rfl (hM hN) (hq hN)
  have h2 := w811497 hper w096069 hdiff hg rfl (hM hN') (hq hN')
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) := by
        rw [abs_sub_comm] at h2; exact add_le_add h1 h2
    _ = 1 / ((j : ℝ) + 1) := by field_simp; ring

end w439130.w409989.w451509
