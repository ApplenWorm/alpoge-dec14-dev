module
public import P.M42375
import P.M54371

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w439130.v875870
  w439130.w056610 w439130.w534333
open w439130.w056610.w637777 (w064691 w968506 w557432 v939105 w958761 w576334
  w441119)

namespace w637777

theorem w582297 {g s : ℕ} {G : ℕ → ℕ} (hG : w733139 (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    G^[(g + 1) * G g] g ≤ s ∧ G (G g) ≤ s := by
  have h1 := hG.v707039 g
  have h2 := hG.v707039 (G g)
  refine ⟨(hG.w496146 (Nat.mul_le_mul_right _ (by omega)) le_rfl).trans hs, ?_⟩
  have h3 : G^[2] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.w496146 ((show 2 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  exact h3.trans hs

end w637777

theorem w496187 : w777336.w637777 := by
  intro hS s N e err hC w032394 w282145 g P T m k r f p q hB hF _ hq F _ _ y hy
  obtain ⟨G, hG, w572634, hHG, -, hs⟩ := hC g
  obtain ⟨hsj, hss⟩ := w637777.w582297 hG hs
  have w575453 : m ≤ g := by have := hB.2.1; omega
  have w262360 := w441119 F
  have w076856 := w032394 g (finrank ℚ F) _ w262360
  have w595136 : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have w463900 : (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by have : (m : ℝ) ≤ g := (by exact_mod_cast w575453); linarith) w595136
  have w681542 : (0 : ℝ) ≤ m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) w076856) (Nat.cast_nonneg _)
  by_cases hf : f = 0
  · right
    have w579418 : (fun i => aeval y (p i)) = 0 := funext fun i => hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [w579418, logHeight_zero, zero_div]
    have h1 := w010690.w337037 P y
    have h2 : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg _))
    have h3 : (0 : ℝ) ≤ m * P.w372658 y := mul_nonneg (Nat.cast_nonneg _) h1
    have h4 : (0 : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) w595136
    beta_reduce
    linarith
  rcases Dual.w284972 hS w282145 hB hF F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.w372658 (z.val ∘ P.x) +
      (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
    hHG g g (s g) (N g) _ (w064691 P b) T m k r _ hT hB' hD hF' hf' hsj F z hz
  have hA := (w572634 g (w064691 P b) T m k r _ hT hB' hD).1
  have hgs : g ≤ s g := le_trans (hG.w016201 2 g) hss
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz.w630204 _ (w968506 hgs (hB.1.2.2.1 c))
  have hmem : ∀ i, f i / δ ^ m ∈ z.A :=
    fun i => hz.w630204 _ (w968506 ((hG.w016201 1 _).trans hss) (hA i))
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := hG.v422543 hB.1.2.1 hss hz.w630204 (hA i₀) hf₀
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact zero_ne_one h1
  have hp : logHeight (fun i => aeval (z.val ∘ P.x) (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine w576334 hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := w958761 z P.x hxA (p i)
    have hj := w958761 z P.x hxA (p j)
    simp only [Function.comp_apply]
    rw [show (fun c => z.val (P.x c)) = z.val ∘ P.x from rfl] at hi hj
    rw [← hi.2, ← hj.2, ← v939105 z hi.1 (hmem j), ← v939105 z hj.1 (hmem i), hK]
  have hp' := div_le_div_of_nonneg_right hp (Nat.cast_nonneg (finrank ℚ F))
  beta_reduce
  linarith

end w439130.w777336
