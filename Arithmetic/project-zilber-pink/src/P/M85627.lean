import P.M22433
import P.M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace w399838.w561525.w523430
open w581521 w399838.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : w524132 Z) {P : MvPolynomial σ ℂ}
theorem w050323 {D : w063846} (s : w224615 D Z) : (w825663 D.L ℤ).det.natAbs ≤ A 1 Z := by
  have : w812906 (w407511 s.1) D.L 0 := ⟨s.2.1⟩
  have := ((v783589.w085240 _ _ (w203318 (K.v015092 (K := ℂ) (w407511 s.1) 99 (b := (w825663 D.L ℂ).det) (by decide) ()) (w102175 s.1 99))).2.2.2.2.2.2 (w825663 D.L ℤ).det
    ((Int.cast_det (w825663 D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast, Int.abs_eq_natAbs] at this
  exact Int.ofNat_le.1 this
theorem v745907 {q : ℚ} (h : w123946 Z q) : q.den ∣ Z.factorial :=
  Nat.dvd_factorial q.den_pos ((v783589.w085240 _ _ (K.P.w174985 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl).1
theorem w294870 (w924829 : w581521.F.w311857) (w599009 : w581521.F.w997614) (w059456 : w581521.F.w406020) {D : w063846} {α y} (s : w224615 D Z) (a : D.v463352 D α) (q : w599178 Z α) (c : w145145 D Z y) :
    w145145 D (A 1 Z) (W.w039537 α y) := by
  obtain ⟨-, -, e, b, -⟩ := w599009 D D _ _ y a (L.w115923 (w924829 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩).2.2.2.2.1)
  exact ⟨((w059456 D).2.1 _ (a.2.2.2 y c.1.1)).2 ((congrArg (D.w457948 · _) b).trans (e.trans (((w059456 D).2.1 y c.1.1).1 c.1))),
    w337339.v481252 s.1 s.2.1.1 (fun x => K.P.w174985 (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
end w399838.w561525.w523430
