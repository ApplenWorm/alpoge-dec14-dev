import P.M42829
import P.M60430
import P.M97268
import P.M04683
import P.M56266
import P.M18682
import P.M64289
import P.M98444
import P.M35156

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex w581521 w581521.L w175273.S MvPolynomial
open w175273 hiding w529675
open w810138 (w300491 w529675 w613553 w499241 w814753 w816164 w102747)
open w228282 (co w982834 w833695 v918804 w247873 w570889)
open w299695 (E Le w524132 v791119 w938564 w718892)
open w399838.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (w529675 g M))}

theorem w030417 (l : w816164 g M 𝒯) {U} (hU : U ∈ 𝒯) (m : ℕ) : ∃ K : ℝ, ∀ τ ∈ w499241 g,
    (‖∏ c ∈ U, w814753 M τ c‖ * ‖w814753 M τ‖ ^ m) ^ 4 * (τ.map im).det ^ (4 ^ g + m) ≤ K := by
  choose K h using fun i => w897563 l hU (isHomogeneous_X_pow (R := ℂ) i m)
  refine ⟨∑ i, |K i|, fun τ t => ?_⟩
  have : Nonempty (w529675 g M) := ⟨fun _ => ⟨0, l.1⟩⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖w814753 M τ i‖
  rw [le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) (norm_le_pi_norm _ i)]
  simpa only [map_mul, map_prod, map_pow, eval_X, norm_mul, norm_pow] using (h i τ t).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
theorem w208379 (h : g ≤ R) (m : M ≤ R) : Le 20 R (8 * M ^ 2 * (Fintype.card (w529675 g M)).factorial) := by
  rw [show Fintype.card (w529675 g M) = M ^ (g + g) by simp]
  exact .mul (.mul .v952775 (.pow (.v570375 m) .v952775)) (.v576702 (.pow (.v570375 m) (.add (.v570375 h) (.v570375 h))))
theorem w010011 {b : ℕ} (h : g ≤ R) (m : b ≤ R) : w228282.w139439.w320304 g b ≠ 0 ∧ Le 30 R (w228282.w139439.w320304 g b) :=
  have c : ∀ {j}, Le j R b := .v570375 m
  have f : Le 10 R ((1 + 2 * (b + 4 ^ g * b)) * b) := .mul (.add .v952775 (.mul .v952775 (.add c (.mul (.pow .v952775 (.v570375 h)) c)))) c
  ⟨by unfold w228282.w139439.w320304; positivity,
    .add f.mono (.mul .v952775 (.add (.add (.add .v952775 (.mul .v952775 (.add c c))) (.add .v952775 (.mul .v952775 c))) (.mul c (.add .v952775 f.mono))))⟩
theorem w247518 {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => h i

end w837530.v821721
