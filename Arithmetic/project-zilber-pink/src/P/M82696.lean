import P.M06183
import P.M77392
import P.M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w624951
open Matrix MvPolynomial w581521 w581521.w063846 w693945 w399838.K
open w581521.w624951 (v083616)
variable {R R' j k n : ℕ} {a b : ℂ} {σ : Type}
theorem v604374 (h : w123946 R a) : w123946 (A j R) a := w658188 h (v381367 le_rfl)
theorem w109143 (h : w123946 (A j R) a) (e : j ≤ k := by decide) : w123946 (A k R) a := w658188 h (w743159 e)
theorem v504839 {P : MvPolynomial σ ℂ} (h : v071449 (A j R) P) (e : j ≤ k := by decide) : v071449 (A k R) P := w060607.w172116 h (w743159 e)
theorem v873229 (B : w524132 (A j R)) (i : ℕ) (h : i ≤ 9999 := by omega) : (w407511 B).v836415 i ≤ A (j + 1) R := (w102175 B i h).trans_eq w160126.symm
section
variable (B : w524132 R)
include B
theorem v104270 (p : w123946 (A j R) a) (q : w123946 (A j R) b) : w123946 (A (j + 1) R) (a * b) :=
  w658188 (w060607.w722621 p q (w220534 B (by decide))) (((w407511 (w641148 B (j := j))).v512875 0 4).trans (v873229 _ 1))
theorem w653472 (p : w123946 (A j R) a) (q : w123946 (A j R) b) : w123946 (A (j + 1) R) (a / b) := (div_eq_mul_inv a b).symm ▸ v104270 B p (w060607.w128281 q)
theorem w043480 (p : w123946 (A j R) a) (q : w123946 (A j R) b) : w123946 (A (j + 1) R) (a - b) := by
  have : w779472 ℂ (w407511 (w641148 B (j := j))) a 0 := ⟨fun _ => p⟩
  have : w779472 ℂ (w407511 (w641148 B (j := j))) b 0 := ⟨fun _ => q⟩
  exact w658188 ((w399838.K.v015092 (K := ℂ) (w407511 (w641148 B (j := j))) 30 (b := a - b) :) ()) (v873229 _ 30)
theorem v644959 (p : w123946 (A j R) a) (q : n ≤ A j R) : w123946 (A (j + 1) R) (a ^ n) := by
  have := w060607.w924825 (s := Finset.range n) ((Finset.card_range n).trans_le q) fun _ _ => p
  rw [Finset.prod_const, Finset.card_range] at this
  exact w658188 this (((w407511 (w641148 B (j := j))).v512875 0 4).trans (v873229 _ 1))
theorem v958648 {P : MvPolynomial σ ℂ} (p : w123946 (A j R) a) (q : v071449 (A j R) P) : v071449 (A (j + 1) R) (C a * P) :=
  ⟨(smul_eq_C_mul P a ▸ totalDegree_smul_le a P).trans (up q.1 j.le_succ), fun m => (coeff_C_mul m a P).symm ▸ v104270 B p (q.2 m)⟩
theorem v754230 {x : σ → ℂ} (h : w561525.w119390 R x) (i i' : σ) : w123946 (A 1 R) (x i / x i') :=
  let ⟨_, _, s, e⟩ := h; mul_div_mul_left _ _ s ▸ w653472 B (j := 0) (e i) (e i')
variable [Fintype σ] (c : Fintype.card σ ≤ A j R)
include c
theorem v751435 {P : MvPolynomial σ ℂ} {v : σ → ℂ} (p : v071449 (A j R) P) (q : ∀ i, w123946 (A j R) (v i)) : w123946 (A (j + 1) R) (eval v P) := by
  classical
  have : w219439 (w407511 (w641148 B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : w779472 ℂ (w407511 (w641148 B (j := j))) v 0 := ⟨fun i => q i.1⟩
  have := v921748.w130823 (s := w407511 (w641148 B (j := j))) p
  exact w658188 ((w399838.K.v015092 (K := ℂ) (w407511 (w641148 B (j := j))) 30 (b := eval v P) :) ()) (v873229 _ 30)
theorem w156992 [DecidableEq σ] {M : Matrix σ σ ℂ} (q : ∀ i l, w123946 (A j R) (M i l)) : w123946 (A (j + 1) R) M.det := by
  have : w219439 (w407511 (w641148 B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : w779472 ℂ (w407511 (w641148 B (j := j))) M 0 := ⟨fun i => q i.1 i.2.1⟩
  exact w658188 ((w399838.K.v015092 (K := ℂ) (w407511 (w641148 B (j := j))) 30 (b := M.det) :) ()) (v873229 _ 30)
end
variable {D : w063846} {y : w295602 D.n ℝ}
theorem w151915 (h : w224615 D R) (q : w436018 ℝ R y) (i l) : w123946 (A 2 R) (D.v132842 y i l) ∧ w123946 (A 2 R) (D.pm y i l) := by
  have : w812906 (w407511 h.1) D.L 0 := ⟨h.2.1⟩
  have : w779472 ℝ (w407511 h.1) y 0 := ⟨q⟩
  exact ⟨(v783589.w761550.2.2 _ _ (w641148 h.1 (j := 1))).2 fun x => w060607.w758391 ((w399838.K.v015092 (K := ℝ) (w407511 h.1) 30 (b := D.v132842 y) :) (i, l, x)) (w102175 _ 30),
    (v783589.w761550.2.2 _ _ (w641148 h.1 (j := 1))).2 fun x => w060607.w758391 ((w399838.K.v015092 (K := ℝ) (w407511 h.1) 30 (b := D.pm y) :) (i, l, x)) (w102175 _ 30)⟩
theorem w816966 (h : w224615 D R) (q : w436018 ℝ R y) {α : w427199 D.n ℚ} (s : w599178 R α) : w123946 (A 3 R) (1 + (v083616 α - 1) * D.pm y).det := by
  have B := w641148 h.1 (j := 2)
  have : w219439 (w407511 B) D.n 0 := ⟨v381367 h.2.1.1⟩
  have : w779472 ℂ (w407511 B) (D.pm y) 0 := ⟨fun i => (w151915 h q i.1 i.2.1).2⟩
  have : w779472 ℂ (w407511 B) (v083616 α) 0 := ⟨fun i => v604374 (P.w174985 (Rat.castHom ℂ) (s i.1 i.2.1))⟩
  exact w658188 ((w399838.K.v015092 (K := ℂ) (w407511 B) 30 (b := (1 + (v083616 α - 1) * D.pm y).det) :) ()) (v873229 _ 30)

theorem w837111 (e : R ≤ R') : w871030 R ≤ w871030 R' := IntermediateField.adjoin.mono _ _ _ fun _ h => w658188 h e
theorem w261621.up {K} (h : w261621 K R) (e : R ≤ R') : w261621 K R' := ⟨h.1, h.2.1.trans e, h.2.2.imp fun _ h => ⟨h.1.trans e, h.2⟩⟩
theorem v593690.up {K K' q} {α g : w427199 n ℚ} (h : v593690 K q α g) (e : K ≤ K') : v593690 K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem w899648 (h : w224615 D R) (e : R ≤ R') : w224615 D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => w060607.w758391 (h.2.2 i) e⟩
theorem w300657 (h : w561525.w145145 D R y) (e : R ≤ R') : w561525.w145145 D R' y := ⟨h.1, fun i => w060607.w758391 (h.2 i) e⟩

def w086616 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem w086616.const (n : ℕ) : w086616 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem w086616.v011996 : w086616 1 fun X => X := fun _ _ => (pow_one _).ge
theorem w086616.mul (h : w086616 c f) (h' : w086616 c' g) : w086616 (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem w086616.add (h : w086616 c f) (h' : w086616 c' g) : w086616 (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem w086616.pow (h : w086616 c f) (n : ℕ) : w086616 (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
end w399838.w624951
