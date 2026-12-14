import P.M31693
import P.M75216

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w296983
open MvPolynomial Complex Metric Filter Topology Function Set
variable {a R : ℕ} {f : V a → ℂ} {x : ℂ} {B ρ : ℝ} {y : V a} {j : Fin a}

theorem w215508 (m : y ∈ w544874 ρ a) (j : Fin a) (h : x ≠ 0 ∧ ‖x‖ < ρ) : update y j x ∈ w544874 ρ a :=
  (forall_update_iff y fun _ t => t ≠ 0 ∧ ‖t‖ < ρ).2 ⟨h, fun i _ => m i⟩
theorem w367446 (d : DifferentiableOn ℂ f (w544874 ρ a)) (m : y ∈ w544874 ρ a) (j : Fin a) {s : Set ℂ} (h : s ⊆ ball 0 ρ) :
    DifferentiableOn ℂ (fun t => f (update y j t)) (s \ {0}) :=
  d.comp (fun t _ => (hasFDerivAt_update y t).differentiableAt.differentiableWithinAt) fun _ i => w215508 m j ⟨i.2, mem_ball_zero_iff.1 (h i.1)⟩
theorem w994276 : w770704 := fun a f B d h x m y m' => by
  have s : ∀ S : Finset (Fin a), S.piecewise x y ∈ w544874 3 a := fun S i => by
    by_cases c : i ∈ S <;> simp [c, (m i).1, (m' i).1] <;> linarith [(m i).2, (m' i).2]
  suffices ∀ S : Finset (Fin a), ‖f (S.piecewise x y) - f y‖ ≤ S.card * B * ‖x - y‖ by simpa using this Finset.univ
  refine Finset.induction (by simp) fun j S n ih => ?_
  have := w988750 (w367446 d.differentiableOn (s S) j subset_rfl) (fun t i => h _ (w215508 (s S) j ⟨i.2, mem_ball_zero_iff.1 i.1⟩)) (m j) (m' j)
  rw [← Finset.piecewise_insert, update_eq_self_iff.2 (S.piecewise_eq_of_notMem _ _ n).symm] at this
  rw [Finset.card_insert_of_notMem n, Nat.cast_succ, add_comm, add_mul, add_mul, one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (this.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j)
    ((norm_nonneg _).trans (h _ (s S))))) ih)

instance : PreconnectedSpace (w544874 900 a) := Subtype.preconnectedSpace (by
  convert isPreconnected_univ_pi fun _ : Fin a => (convex_halfSpace_re_lt (Real.log 900)).isPreconnected.image exp continuous_exp.continuousOn
  refine Set.ext fun y => .trans (forall_congr' fun j => ⟨fun m => ⟨log (y j), ?_, exp_log m.1⟩, fun ⟨z, m, e⟩ =>
    e ▸ ⟨exp_ne_zero z, norm_exp z ▸ (Real.lt_log_iff_exp_lt (by norm_num)).1 m⟩⟩) mem_univ_pi.symm
  exact (log_re _).trans_lt (Real.log_lt_log (norm_pos_iff.2 m.1) m.2))
theorem v504839 {M : Type} [CommMonoid M] (φ : Fin a → ℂ → M) (y : V a) (j : Fin a) (t : ℂ) :
    ∏ i, φ i (update y j t i) = φ j t * ∏ i ∈ {j}ᶜ, φ i (y i) := by
  rw [Fintype.prod_eq_mul_prod_compl j, update_self]
  exact congrArg _ (Finset.prod_congr rfl fun i c => by rw [update_of_ne (by simpa using c)])
theorem w163896 (d : DifferentiableOn ℂ f (w544874 900 a)) (m : y ∈ w544874 900 a) {k : ℤ} (b : w488775 fun t => f (update y j t) * t ^ k) (c : ℂ)
    (h : ∀ t ∈ D, ‖t‖ = 850 → ‖c * (f (update y j t) * t ^ k)‖ ≤ B) (i : x ∈ D) : ‖c * (f (update y j x) * x ^ k)‖ ≤ B :=
  w488775.w382937 (g := fun t => c * (f (update y j t) * t ^ k)) (b.v376620 c fun _ _ => rfl) (.const_mul ((w367446 d m j w582664).mul (w833574 k)) c) h i
theorem w415405 {g : ℂ → ℂ} (m : y ∈ w544874 900 a) (h : ∀ t ∈ D, ‖(∏ i ∈ {j}ᶜ, y i ^ R) * g t‖ ≤ B) : w488775 g :=
  w488775.v376620 (g := fun t => (∏ i ∈ {j}ᶜ, y i ^ R) * g t) ⟨B, h⟩ (∏ i ∈ {j}ᶜ, y i ^ R)⁻¹ fun _ _ =>
    (inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (m i).1) _).symm
theorem v233583 (h : ∀ y ∈ w544874 900 a, ‖f y‖ * ∏ j, ‖y j‖ ^ R ≤ B) (m : y ∈ w544874 900 a) (j : Fin a) (i : x ∈ D) :
    ‖(∏ i ∈ {j}ᶜ, y i ^ R) * (f (update y j x) * x ^ R)‖ ≤ B := by
  have := h _ (w215508 m j (w457948 i))
  rw [v504839 fun _ t => ‖t‖ ^ R] at this
  simp only [norm_mul, norm_prod, norm_pow]
  exact ((mul_comm _ _).trans (mul_assoc _ _ _)).trans_le this
end w399838.v999912.w296983
