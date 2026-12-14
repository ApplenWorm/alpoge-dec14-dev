import P.M37473
import P.M92858
import P.M74619
import P.M13212
import P.M50171
import P.M49742
import P.M88361
import P.M88908

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.w181769.v080436]
open w903466 w181844
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.w439130.w181769.w426592 (c : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] (w297025 : 4 * c + 5 ≤ w439130.w181769.v080436.be) :
        ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (x x' : (w131897 → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : w131897 → ℤ) (Q : ℤ)
    (E' : w131897 → ZMod ((p.1 : ℕ) ^ n)),
    w762319 x → w762319 x' → Le x (w851296 W) → Le x' (w851296 W) → Loc X → Loc Y →
            w323743 s n C₀ (fun ω => X ω + Q * Y ω) →
    w369767 E' → Indep E' (fun ω => X ω + Q * Y ω) → v780494 (fun ω => E' ω ≠ w398963 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, w369767 (v908891 E₁ E₂) ∧ v780494 (fun ω => E₁ ω ≠ w398963 _ X ω ∨ E₂ ω ≠ w398963 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, w648824 s E (fun ω => X ω + Q * Y ω) →
        dist (w831599 (fun ω => X ω + Q * Y ω) (x (v642264 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.w109547 c := by
  filter_upwards [w439130.w181769.w807532 n h₀,
    w439130.w181769.w289787 (c + 1) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w665127 8 0 c (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w194841 1 (w439130.w181769.w056155 (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ w104601 w143549 hi w671070
  clear w297025
  obtain ⟨L₀, w931784, w080451⟩ := w104601.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := w439130.w181769.w573522 (num p) hx hx' le w931784 w080451 w143549 hi w671070
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (w263417 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end w357961.w080701
