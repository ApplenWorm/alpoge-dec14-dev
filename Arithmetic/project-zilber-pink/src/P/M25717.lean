import P.M14075
import P.M06671

set_option autoImplicit false
noncomputable section
namespace w399838.H.G
open w581521 w581521.H w581521.w399875 Matrix w399838.K
open w810138.w527224 (w488775)
variable {s : Sc} {i j n : ℕ} {D : w063846}
theorem w353001 (z : Z s D) (y : w295602 D.n ℝ) (B : ℝ) (b : 2 ≤ B) (q : ‖y‖ ≤ B) :
    w488775 (B ^ s.v836415 7) (D.w569409 y) ∧ (y ∈ D.X → w488775 (B ^ s.v836415 7) (D.w569409 y)⁻¹) := by
  have := z.o153732
  have a : w622715 s (fun (y : w295602 D.n ℝ) B => ‖y‖ ≤ B) 1 3 fun y => ad D.L ℝ y := .v179057 z fun _ _ _ => Or.inr
  have t : w622715 s (fun (y : w295602 D.n ℝ) B => ‖y‖ ≤ B) 1 6 fun y => L.w178655 D.L y := by
    simp only [L.w178655, pow_two]
    exact w622715.v122109.add ((a.v153197 a).smul 2)
  have h := ((w622715.const z.w595371.1).v153197 t).v480196 y B b q
  have h' := (t.v153197 (.const z.w595371.2)).v480196 y B b q
  rw [Pi.one_apply, abs_one, mul_one] at h h'
  exact ⟨h, fun m => Ab.w401940 m ▸ h'⟩
theorem w722376 {M : w427199 n ℝ} (h : M.PosDef) (x : w295602 n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
end w399838.H.G

namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric w399838.H w399838.H.G
open w399838.K (Sc w219439 o097893)
open w810138.w527224 (w488775 w175802 v968609 w575020 w879376 w225690)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w581521.N (v298013)
open w581521.L (w656176)
variable {s : Sc} {D : w063846}
theorem w870356 (z : Z s D) : w213904 s 15 (w195308 D) := by
  have := z.o153732
  have lo : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ∀ x i, x i ^ 2 ≤ B ^ s.v836415 7 * (x ⬝ᵥ D.w569409 y *ᵥ x) := fun y m B b q x i =>
    (w722376 (v592540 m) x i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((w353001 z y B b q).2 m i i)) (w374192 m x))
  have en : ∀ a, v298013 D a → ∀ y, a *ᵥ y ∈ D.X → ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ‖a *ᵥ y‖ ≤ B → ∀ i j, |a i j| ≤ B ^ s.v836415 7 :=
    fun a h y m B b q q' i j => by
      have := lo _ m B b q' (a *ᵥ Pi.single j 1) i
      rw [w366369 h, (v392018 h _).1, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
      exact abs_le_of_sq_le_sq (this.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((w353001 z y B b q).1 j j))
        (by positivity)).trans_eq (sq _).symm)) (by positivity)
  have w450000 := w374192 (D := D) v783488.w851393.w347119 D.y₀
  have w253539 := fun i => (norm_le_pi_norm D.y₀ i).trans z.w253539
  obtain ⟨c, _, hc⟩ := w153357 s (D.y₀ ⬝ᵥ D.w569409 D.y₀ *ᵥ D.y₀) (D.n * (s.v836415 0 * (D.n * (s.v836415 0 ^ s.v836415 7 * s.v836415 0)))) (s.v836415 7 + 1)
    (by push_cast; exact (le_abs_self _).trans (w547074 w253539 fun i => w547074
      ((w353001 z _ _ (by exact_mod_cast o097893 s 2 0) z.w253539).1 i) w253539))
  refine ⟨(c + 1) * s.v836415 7, ⟨o097893 s _ _⟩, fun y m => ⟨v592540 m, fun y' m' => ⟨v473848 m m', fun κ e => ⟨fun γ h => w829259 ⟨γ, h⟩ e,
    fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have w747348 : 1 ≤ B := one_le_two.trans h1
  have w583709 := one_le_pow₀ w747348 (n := c + 1)
  have w462446 : B ≤ B ^ (c + 1) := le_self_pow₀ w747348 c.succ_ne_zero
  have n1 : ‖y'‖ ≤ B ^ (c + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    obtain ⟨b, hb, rfl⟩ := v159054 m'
    have := (e (b *ᵥ D.y₀)).2
    rw [w366369 hb.1, (v392018 hb.1 _).1] at this
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := lo y m B h1 h3 _ i
      _ ≤ B ^ s.v836415 7 * (B * (D.y₀ ⬝ᵥ D.w569409 D.y₀ *ᵥ D.y₀)) :=
        mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right h2 w450000)) (by positivity)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ B ^ (c + 1) := pow_le_pow_right₀ w747348 c.le_succ
      _ ≤ _ := le_self_pow₀ w583709 two_ne_zero
  rw [pow_mul]
  refine ⟨n1.trans (le_self_pow₀ w583709 (Nat.one_le_iff_ne_zero.1 (o097893 s 1 7))), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · subst e'
    exact en _ (w938819 h).1 y m' _ (h1.trans w462446) (h3.trans w462446) n1 i j
  · have r : w656176 ℝ γ⁻¹ *ᵥ y' = y := e' ▸ w303234 γ y
    exact en _ (w938819 (inv_mem h)).1 y' (r.symm ▸ m) _ (h1.trans w462446) n1 (r.symm ▸ h3.trans w462446) i j
end w581521.w399875.w497977

namespace w581521.w399875.Ab
open Matrix w581521.L w581521.w063846 w581521.w234091.w006108 Filter w399838.H.G
open w399838.K (Sc w219439 o097893)
open w581521.v286093 (w680328)
open w810138 (w163463)
open w810138.w527224 (w488775 w385141)
open w810138.w527224.G (w006661 w267958 w129098 w418729 w292773 w001993 w021302 w953059 w777029 w379283 w811561 w283160 w402807 w899084
  w307545)
variable {s : Sc} {D : w063846}
theorem w714008 (lv : F.w249175) (z : Z s D) : w213904 s 15 (w146363 D) := by
  have := z.o153732
  obtain ⟨k, _, hk⟩ := w153357 s (Fintype.card (Fin D.n)) _ (s.v836415 7 * 2) le_rfl
  refine ⟨k, ⟨o097893 s _ _⟩, fun U y N v o p => ⟨fun B b q => ?_, w136136 p o, fun γ m => v345141 (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine w006661 (w001993.1 ((w402807 (v286093.w716345 o.1) (v918797 p) (w182631 p o) (w837989 p o)).2 _ (w353001 z y B b q).1
    ((w353001 z y B b q).2 o.1))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (v918797 p).le))
  ring
end w581521.w399875.Ab
