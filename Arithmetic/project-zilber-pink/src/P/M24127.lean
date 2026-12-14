import P.M79204
import P.M38972
import P.M78918
import P.M39928
import P.M26085

set_option autoImplicit false
noncomputable section
namespace w581521.w873567.w465394
open Matrix Complex Asymptotics w581521.Z.v080436 w581521.w612598 w581521.w612598.Q
open w692049 (w793557 w277309 v155653)
open W (w039537 v413262 v441415 v200799 w289150)
open E (w870640)
variable {D : w063846} {κ : Type} [Fintype κ] {B B' : ℝ} {p E N : ℕ}
theorem w339806 {A κ : Type} [Fintype κ] {X : Set A} {B B' k a a'} {b : A → κ → ℂ} (h : v441415 X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : v441415 X B' k a' b := h.imp fun _ q => ⟨q.1, q.2.1, fun y m => e y m ▸ q.2.2.1 y m, fun σ x t z =>
  (q.2.2.2 σ x t z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (by positivity))⟩
theorem w306998 {z : κ → ℂ} (h : v413262 B z) (l : B ≤ B') : v413262 B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.w249835.mono (a.2 i) l⟩)
theorem w848586 {r M w Δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (h : v200799 D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.w030417 x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem w961937 {z : w295602 D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : w289150 D z Ξ B s 𝔇) (l : B ≤ B') : w289150 D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.w249835.mono a.2.1 l,
    fun i => w339806 (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.w249835.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem w058720 {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem w528135 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : w295602 c ℝ) :
    w039537 (α * β) y = w039537 α (w039537 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem w341227 (γ : w473129 D.n) (y : w295602 D.n ℝ) : w039537 (w277309 γ.1) y = v089970 γ y := w442933 γ y
theorem w418333 {n : ℕ} (γ δ : w473129 n) : w277309 (γ * δ).1 = w277309 γ.1 * w277309 δ.1 := map_mul (w622489 n) _ _
theorem w745033 {n : ℕ} (γ : w473129 n) : w277309 γ⁻¹.1 * w277309 γ.1 = 1 := mul_eq_one_comm.1 (w658983 γ)
theorem w970450 {C : D.v410370} {v : w793557 p} {x y} (h : v155653 C v E N x y) : 0 < E :=
  let ⟨_, j, _, l, _⟩ := h 0 0 0 ⟨(w964983.P.w902096 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  (pow_pos v.hp.1.pos j).trans_le l
theorem w869917 {C : D.v410370} {k : w870640} {y η} (m : y ∈ D.X) (h : C.v489348 k y η) : v413262 η (C.θ 3 y) :=
  ⟨(w462446 C).model.ne y m, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩
open MvPolynomial in
theorem w917843 {r : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} {Ξ B s 𝔇} (h : w289150 D z Ξ B s 𝔇) : (∀ i, v441415 D.X (B + 2 * r) 1 (s · i) z) ∧
    ∀ y ∈ D.X, ∀ η, v413262 η (z y) → v413262 (B + 2 * r + η) (s y) := by
  obtain ⟨⟨A, a, e⟩, ⟨d, d0, -, b⟩, -⟩ := h
  have k : ∀ i, v441415 D.X (B + 2 * r) 1 (s · i) z := fun i => W.w941637.w029216 _ _ (r * Real.exp B) 1 1 _ _ {()} (fun _ => 0)
    (fun _ => -∑ j, C (A i j : ℂ) * X j) (fun _ _ => one_pos) (fun _ _ => ⟨(IsHomogeneous.sum _ _ _ fun _ _ =>
      isHomogeneous_C_mul_X _ _).neg, neg_mem (sum_mem fun j _ => mul_mem (W.w941637.w651025 (isIntegral_intCast _)) (W.w941637.w719141 j))⟩)
    (fun y _ => by simp [e y, mulVec, dotProduct]) (by positivity) (fun σ x _ _ => by
      simp only [map_neg, norm_neg, map_sum, map_mul, map_intCast, eval₂Hom_X', Nat.sub_zero, pow_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp B * ‖x‖) fun j _ => ?_).trans_eq (by
        rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]))
      rw [norm_mul, norm_intCast]
      exact mul_le_mul (a i j) (norm_le_pi_norm x j) (norm_nonneg _) (Real.exp_pos _).le) (by
      rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, ← mul_assoc, Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  refine ⟨k, fun y m η ⟨n, t, t0, q⟩ => ⟨fun o => n (_root_.funext fun i => ?_), t, t0, fun i => by
    simpa only [pow_one, Nat.cast_one, one_mul] using w046543 (w954638 (k i) m) q⟩⟩
  have := (w954638 (b i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : Fin (w293545 D.L D.y₀ + 1) → ℂ) = 0 from rfl, norm_zero, pow_one, mul_zero] at this
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 this)).resolve_left d0

end w581521.w873567.w465394
