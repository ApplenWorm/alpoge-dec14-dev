import P.M94997

set_option autoImplicit false
noncomputable section
namespace w299695.P
open w810138 Matrix Complex
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
variable {g M : ℕ} {w w' : w541248 g → ℝ} {f f' : w541248 g → ℂ} {n n' a b c : ℤ} {F F' : w541248 g → w300491 g} {v : w541248 g}

namespace v297605

def w892880 (n a b : ℤ) (F : w541248 g → w300491 g) : Prop :=
  ∀ i j, w193074 (fun v => (o153732 g : ℝ) ^ n * ((w580876 v i i ^ 2) ^ a * (w580876 v j j ^ 2) ^ b)) fun v => F v i j

theorem w892880.T (h : w892880 n a b F) : w892880 n b a fun v => (F v)ᵀ := fun i j => by
  simpa only [transpose_apply, mul_comm (_ ^ a)] using h j i

variable (tm : TM)
include tm

theorem mono (h : w193074 w f) (l : ∀ v ∈ w583508 g, w v ≤ w' v) : w193074 w' f := ((tm g w w' f f).2.2.1 h).1 l
theorem congr (h : w193074 w f) (e : ∀ v ∈ w583508 g, f v = f' v) : w193074 w f' := ((tm g w w f f').2.2.1 h).2.1 e
theorem add (h : w193074 w f) (h' : w193074 w' f') : w193074 (fun v => w v + w' v) fun v => f v + f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').1
theorem mul (h : w193074 w f) (h' : w193074 w' f') : w193074 (fun v => 2 * (w v * w' v)) fun v => f v * f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').2
theorem const (z : ℂ) : w193074 (fun _ : w541248 g => ‖z‖) fun _ => z := (tm g 0 0 0 0).1 z
omit tm in
theorem v480196 (h : w193074 w f) : w193074 w fun v => -f v := fun v w573381 =>
  ⟨(h v w573381).1.neg, (norm_neg _).trans_le (h v w573381).2.1, fun Δ => by simpa [fderiv_fun_neg] using (h v w573381).2.2 Δ⟩
theorem v078602 {ι : Type} (s : Finset ι) {G : ι → w541248 g → ℂ} (h : ∀ i, w193074 w (G i)) :
    w193074 (fun v => s.card * w v) fun v => ∑ i ∈ s, G i v := by
  induction s using Finset.cons_induction_on with
  | empty => simpa using const (g := g) tm 0
  | cons i s hi ih => exact congr tm (mono tm (add tm (h i) ih) fun v _ => by
      rw [Finset.card_cons]; push_cast; linarith) fun v _ => by rw [Finset.sum_cons]

theorem w892880.v791119 {κ : ℝ} (hκ : κ ≤ o153732 g) (h : ∀ i j, w193074 (fun v => κ * ((o153732 g : ℝ) ^ n * ((w580876 v i i ^ 2) ^ a *
    (w580876 v j j ^ 2) ^ b))) fun v => F v i j) (l : n + 1 ≤ n' := by norm_num) : w892880 n' a b F := fun i j =>
  mono tm (h i j) fun v _ => by
    have := (w458534 g).2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (zpow_le_zpow_right₀ (by linarith) l)) (by positivity)
    rw [zpow_add_one₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
theorem w892880.le (h : w892880 n a b F) (l : n + 1 ≤ n' := by norm_num) : w892880 n' a b F :=
  .v791119 tm (κ := 1) (by linarith [(w458534 g).2]) (fun i j => by simpa only [one_mul] using h i j) l
theorem w892880.add (h : w892880 n a b F) (h' : w892880 n a b F') (l : n + 1 ≤ n' := by norm_num) : w892880 n' a b fun v => F v + F' v :=
  .v791119 tm (κ := 2) (by linarith [(w458534 g).2]) (fun i j => mono tm (v297605.add tm (h i j) (h' i j)) fun _ _ =>
    (two_mul _).ge) l
theorem w892880.v121055 (h : w892880 n a b F) (h' : w892880 n a b F') (l : n + 1 ≤ n' := by norm_num) : w892880 n' a b fun v => F v - F' v := by
  simpa only [sub_eq_add_neg] using h.add tm (F' := fun v => -F' v) (fun i j => v480196 (h' i j)) l
theorem w892880.mul {b' m : ℤ} (h : w892880 n a b F) (h' : w892880 n' b' c F') (l : n + n' + 1 ≤ m := by norm_num)
    (e : b + b' = 0 := by norm_num) : w892880 m a c fun v => F v * F' v :=
  .v791119 tm (w458534 g).1 (fun i j => mono tm (v078602 tm Finset.univ fun k => mono tm (v297605.mul tm (h i k) (h' k j))
    (w' := fun v => 2 * ((o153732 g : ℝ) ^ (n + n') * ((w580876 v i i ^ 2) ^ a * (w580876 v j j ^ 2) ^ c))) fun v w573381 => by
      have := (w458534 g).2
      rw [mul_mul_mul_comm, ← zpow_add₀ (by positivity), mul_assoc, ← mul_assoc (_ ^ b),
        ← zpow_add₀ (pow_pos (w490171 w573381 k).1 2).ne', e, zpow_zero, one_mul]) fun v _ => by
      rw [Finset.card_fin, ← mul_assoc, mul_comm _ (2 : ℝ)]) l
theorem w892880.up (h : w892880 n a b F) : w892880 (n + 2) a (b + 1) F := fun i j => mono tm (h i j) fun v w573381 => by
  have := (w458534 g).2
  rw [zpow_add₀ (by positivity), zpow_add_one₀ (pow_pos (w490171 w573381 j).1 2).ne', ← mul_assoc (_ ^ a), mul_mul_mul_comm]
  exact le_mul_of_one_le_right (by positivity) (w490171 w573381 j).2
theorem w892880.up' (h : w892880 n a b F) : w892880 (n + 2) (a + 1) b F := (h.T.up tm).T

end v297605
end w299695.P
