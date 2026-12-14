import P.M22433
import P.M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace w399838.w561525.w523430
open w581521 w399838.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : w524132 Z) {P : MvPolynomial σ ℂ}
include z
theorem w770556 (l : Fintype.card σ ≤ Z) (p : v071449 Z P) {x : σ → ℂ} (s : ∀ i, w123946 Z (x i)) : w123946 (A 1 Z) (eval x P) := by
  classical
  have : w219439 (w407511 z) (Fintype.card σ) 0 := ⟨l⟩
  have : w779472 ℂ (w407511 z) x 0 := ⟨fun i => s i.1⟩
  have := v921748.w130823 (s := w407511 z) p
  exact w203318 (K.v015092 (K := ℂ) (w407511 z) 99 (b := eval x P) (by decide) ()) (w102175 z 99)
theorem w576575 (p : v071449 Z P) (o : σ) : v071449 (A 1 Z) (pderiv o P) :=
  w060607.w172116 (w419881.w501259 p (le_trans (by decide) z) o) (((w407511 z).v512875 0 4).trans (w102175 z 1))
theorem w494144 (l : n ≤ Z) (l' : w ≤ Z) {b : Fin n → ℂ} (s : ∀ i, w123946 Z (b i)) : w123946 (A 1 Z) ((∏ i, (0 - b i)) ^ w) := by
  have : w219439 (w407511 z) n 0 := ⟨l⟩
  have : w219439 (w407511 z) w 0 := ⟨l'⟩
  have : ∀ i, w779472 ℂ (w407511 z) (b i) 0 := fun i => ⟨fun _ => s i⟩
  exact w203318 (K.v015092 (K := ℂ) (w407511 z) 99 (b := (∏ i, (0 - b i)) ^ w) (by decide) ()) (w102175 z 99)
theorem w415696 (l : n ≤ Z) (l' : w ≤ Z) {a : Matrix (Fin n) (Fin n) ℂ} (s : ∀ i k, w123946 Z (a i k)) : w123946 (A 1 Z) (a.det ^ w) := by
  have : w219439 (w407511 z) n 0 := ⟨l⟩
  have : w219439 (w407511 z) w 0 := ⟨l'⟩
  have : w779472 ℂ (w407511 z) a 0 := ⟨fun i => s i.1 i.2.1⟩
  exact w203318 (K.v015092 (K := ℂ) (w407511 z) 99 (b := a.det ^ w) (by decide) ()) (w102175 z 99)
theorem w962425 (p : 0 < w) (l : w ≤ Z) {t u : ℂ} (s : w123946 Z u) (e : t ^ w = u) : w123946 (A 2 Z) t := by
  have : w219439 (w407511 z) w 0 := ⟨l⟩
  have : w779472 ℂ (w407511 z) u 0 := ⟨fun _ => s⟩
  have w613781 : w704041 ℂ ((w407511 z).v836415 99) fun p : Unit × ℂ => p.2 ^ w - u := v132842 _ 99
  have n : ∃ t : ℂ, t ^ w - u ≠ 0 := (eq_or_ne u 0).elim (fun q => ⟨1, by simp [q]⟩) fun q => ⟨0, by simp [q, p.ne']⟩
  exact w203318 (v783589.w761550.1 Unit ℂ _ ((w407511 z).w774495 99) (Nat.zero_le _) (o097893 _ _ 99) () t (·.elim) (w272860 w613781 (sub_eq_zero.2 e) n) ())
    ((w676590 1 (w102175 z 99)).trans_eq (w541192 1 1 Z))
omit [Fintype κ] in
theorem w450825 (l : w ≤ Z) {x : κ → ℂ} (h : w119390 Z x) : w119390 (A 1 Z) fun i => x i ^ w :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => eq_zero_of_pow_eq_zero (congrFun e i)), s ^ w, pow_ne_zero _ a, fun i => by
    have := w415696 z (n := 1) (le_trans (by decide) z) l (a := of fun _ _ => s * x i) fun _ _ => b i
    rwa [det_fin_one, of_apply, mul_pow] at this⟩
end w399838.w561525.w523430
