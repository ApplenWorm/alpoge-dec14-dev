import P.M34315
import P.M16469
import P.M90940
import P.M75445
import P.M75281
import P.M85813
import P.M02019
import P.M20056

set_option autoImplicit false
noncomputable section
namespace w399838.w930260.w082748
open Matrix w581521 w581521.w926680 w581521.w569026.Std
open W (w093127 w039537 v699051 w748115)

theorem v888293 {m n : ℕ} {ι : Matrix (Fin m) (Fin n) ℚ} {a b : Matrix (Fin m) (Fin m) ℚ} {a' b' : Matrix (Fin n) (Fin n) ℚ} (h : a * ι = ι * a')
    (k : b * ι = ι * b') : (1 + a + (1 + b)) * ι = ι * (1 + a' + (1 + b')) := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h, k]
theorem v182749 {m : ℕ} (a b : Matrix (Fin m) (Fin m) ℚ) : (1 + a + (1 + b)).map (Rat.cast : ℚ → ℝ) = 1 + a.map Rat.cast + (1 + b.map Rat.cast) :=
  show (Rat.castHom ℝ).mapMatrix _ = _ by simp only [map_add, map_one]; rfl
theorem v754230 {n R : ℕ} (l : n ≤ R) (r : 65536 ≤ R) : 8192 * (n + 1) ^ 2 ≤ R ^ 4 :=
  calc _ ≤ 8192 * (2 * R) ^ 2 := by gcongr; omega
    _ = 32768 * 1 * R ^ 2 := by ring
    _ ≤ R * R * R ^ 2 := by gcongr <;> omega
    _ = R ^ 4 := by ring
theorem w763651 (w595371 : w738794) (sp : w059462.w883580) (w910061 : w569026.w040726) {η : ℝ} (w512593 : 0 < η) {D₀ : w063846} {y₀ t₀} (C : w926680.v468098 D₀ y₀ t₀) {n R : ℕ} (b : w399838.w524132 R)
    (s : ((w065886 D₀ y₀ t₀).v873474 ((w943200 n).v873474 (w856118 η))).p R) (D : w063846) (ι X t) (a : v699051 D) (l : D.n ≤ n) (u : w748115 D₀ D ι X X) (v : W.w213904 D ι t₀ t) :
    w612121 (A 1 (A 1 R)) η D (w039537 ι y₀) fun i => w093127 (t i) := by
  obtain ⟨_, _, -, w910061⟩ := w910061 D₀ y₀ t₀ C n
  obtain ⟨-, ⟨hy, -⟩, w747348, w583709⟩ := w910061 D ι X t a l u v
  have r : 65536 ≤ R := b
  have r1 : R ≤ A 1 R := w693945.v381367 le_rfl
  have l' : D.n ≤ R := l.trans s.2.1
  have m := w059462.w038516.w678970 D₀ D ι X X _ (1 + t₀ 0 + (1 + t₀ 1)) (1 + t 0 + (1 + t 1)) u (v888293 (v 0).1 (v 1).1)
    (fun ω k => (v888293 ((v 0).2 ω k).symm ((v 1).2 ω k).symm).symm) (w059462.w936246 t₀ b (w428210.1 s.1.1.1).2.1.1 fun k i j =>
        ⟨(s.1.2.2 k i j).2, (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (s.1.2.2 k i j).1)⟩)
  rw [show w093127 (1 + t 0 + (1 + t 1)) = 1 + w093127 (t 0) + (1 + w093127 (t 1)) from v182749 _ _] at m
  exact sp D _ _ η _ _ (w059462.w623941.w597550 w595371 _ _ (le_trans (v754230 l' r) (show R ^ 4 ≤ A 1 R from w693945.w857491 (j := 0) b le_rfl (le_trans (by norm_num) r))))
    (fun i => let k := w721950 (w583709 i).1 (w583709 i).2.1; ⟨k.1, k.2, (w583709 i).2.2.1, hy⟩) w747348 m ((inv_mul_cancel₀ w512593.ne').ge.trans
      (mul_le_mul_of_nonneg_right (((le_abs_self _).trans s.2.2).trans (Nat.cast_le.2 r1)) w512593.le)) (w059462.w975589 (by omega))
theorem w411932 (cn : w964983.w731612) (w130284 : v783488.w832119) (tr : w975152) (w595371 : w738794) (gp : v508713) (ha : w311168) (w794211 : w879153) : w059462.w883580 :=
  w059462.w411932 cn w130284 tr w595371 gp ha w059462.w628094 w059462.w102136 (w926680.w623941.v569334 w595371 gp w794211)

end w399838.w930260.w082748
