import P.M38972
import P.M22109
set_option autoImplicit false
noncomputable section

namespace w581521.w612598.Q
open Matrix Complex w581521.Z.v080436
open w692049 (w962158)
open W (w039537 w748115 v699051 v441415 w134706 v413262 Le v033979 v200799 w381933 w289150 v426578)
open w926680 (v782114)
open W.w703024 (w255593)
open w209888 (w271790 w169845)
variable {D₀ D : w063846} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

theorem w028082 {A : Type} {X : Set A} {w w₀ k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {c : A → κ' → ℂ} {d ρ : ℂ} (h : v441415 X B w a b)
    (h' : ∀ i, v441415 X B' w₀ (fun x => d * (ρ • b x) i ^ k) c) (w450000 : 0 < k) (w579066 : 0 < w₀) :
    v441415 X (k * B + w * B') (w * w₀) (fun x => d ^ w * (ρ ^ w * a x) ^ k) c :=
  (w255593 _ _ _ _ _ B' _ _ _ _ c w579066 ((w255593 _ _ κ _ _ 0 _ _ _ _ 0 w450000 (w255593 _ _ κ _ _ 0 _ _ _ _ 0 w450000
    ((w255593 _ _ κ _ _ 0 _ _ _ _ 0 w450000 h).2.2.2.2 fun _ => ρ)).2.1).2.2.2.2 fun _ => d)).1 h'
theorem w306998 {z : κ → ℂ} (h : v413262 B z) (l : B ≤ B') : v413262 B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.w249835.mono (a.2 i) l⟩)
theorem w848586 {r M w Δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (h : v200799 D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.w030417 x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem w470739 {r M w Δ Δ' : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (h : v200799 D M w z Δ) (l : Δ ≤ Δ') : v200799 D M w z Δ' :=
  ⟨⟨h.pos.1, h.pos.2.1, h.pos.2.2.1, h.pos.2.2.2.1, h.pos.2.2.2.2.trans l⟩, h.w357546, h.sep, h.w729444, h.int, fun M' k n f a b c =>
    (h.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), h.w749805, h.w030417, h.w978679⟩
theorem w961937 {z : w295602 D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : w289150 D z Ξ B s 𝔇) (l : B ≤ B') : w289150 D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.w249835.mono a.2.1 l,
    fun i => w339806 (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.w249835.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem w651009 {α : w271790 D₀ D} {N N' X X' : ℕ} (h : w748115 D₀ D α N X) (l : N ≤ N') (l' : X ≤ X') : w748115 D₀ D α N' X' :=
  ⟨h.1.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 l'), h.2.2.2.2.2⟩
theorem w189003 {α : w427199 D.n ℚ} {N : ℕ} (h : D.v463352 D α) (p : 0 < N) (d : ∀ i j, (α i j).den ∣ N) :
    w748115 D D α N ((w825663 D.L ℤ).det.natAbs + 3) := ⟨⟨N, p, le_rfl, d⟩, h.1, h.2.2.1, h.2.2.2, by push_cast; omega, fun v _ =>
  Submodule.subset_span ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by
    rw [one_mulVec, mulVec_mulVec, mul_nonsing_inv _ (w823828 h), one_mulVec]⟩⟩
theorem w610298 : w748115 D D 1 ((w825663 D.L ℤ).det.natAbs + 3) ((w825663 D.L ℤ).det.natAbs + 3) :=
  w189003 w597340 (by omega) (w377220 (by omega) (nsmul_mem (one_mem _) _))
theorem w058720 {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem w596892 {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : (b + 1) * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  rw [pow_add, pow_mul]
  refine mul_le_mul (w058720 h b) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right (w058720 h a) (show 0 ≤ t by linarith), le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t by linarith)]

end w581521.w612598.Q
