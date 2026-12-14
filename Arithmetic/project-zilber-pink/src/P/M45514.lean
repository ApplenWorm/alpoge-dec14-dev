import P.M20066
import P.M06449

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w104513
open w581521 w581521.w063846 w581521.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : w063846} {x : w295602 D.n ℝ} {N : Fin a → w295602 D.n ℝ} {p : w427199 D.n ℝ}

theorem w012213 (N : Fin a → w295602 D.n ℚ) (k) : w729349 (∑ j ∈ Iic k, N j) = U (w729349 ∘ N) (v157470 k) := funext fun i => by
  rw [← filter_ge_eq_Iic, sum_filter]
  simp [w729349, U, v157470, apply_ite, ite_apply]
theorem v885041 (l : a ≤ X) (v : ∀ j, ‖N j‖ ≤ X) (k) : ‖U N (v157470 k)‖ ≤ (X : ℝ) ^ 2 :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (X : ℝ) fun j _ => by rw [v157470]; split_ifs <;> simp [v j]).trans
    (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, sq]; gcongr))
theorem w810407 (b : w524132 X) (s : v721114 D.L X) (v : w488775 X 1 p) (u : ‖x‖ ≤ X) : w488775 X 18 (q p x) :=
  have n := s.1
  have c := (w757149 s (v996149 u)).mul n (w757149 s (v996149 u))
  (v.v159054.mul n (k' := 14) (M' := D.w569409 x) fun i j => (abs_neg _).trans_le ((w172638 s).mul n (w488775.add (k := 8) b (fun i j => by
    have := v780494 b (Nat.zero_le 8)
    rw [one_apply]; split_ifs
    exacts [by simpa using this, by simp]) (by rw [two_smul, sq]; exact c.add b c)) i j)).mul n v
theorem v409239 (Q : w427199 n ℤ) : (w810138.w163463 Q).det = Q.det := ((Int.castRingHom ℝ).map_det Q).symm
theorem w365446 (b : w524132 X) (s : v721114 D.L X) : w488775 X (D.n + 4 * D.n) (w825663 D.L ℝ)⁻¹ :=
  w488775.v308409 (P := w825663 D.L ℤ) b s.1 (fun e => w084195 (R := ℝ) D.mem ((v409239 (w825663 D.L ℤ)).trans (by rw [e, Int.cast_zero]))) (w172638 s)
theorem w770535 {v : w295602 n ℚ} (s : ∀ i, w123946 X (v i)) : ‖w729349 v‖ ≤ X + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  show |(v i : ℝ)| ≤ _
  simpa using (K.w891315.w085240 X _ (K.w891315.w174985 (Rat.castHom ℂ) (s i))).1
theorem w069397 {e : w295602 D.n ℚ} (t : ad D.L ℚ e ^ 3 = 0) : ad D.L ℝ (w729349 e) ^ 3 = 0 := by
  rw [w691207]
  exact (map_pow (Rat.castHom ℝ).mapMatrix _ 3).symm.trans (by rw [t, map_zero])
theorem v034485 {t : Fin a → ℝ} (w464246 : Antitone t) (t0 : ∀ j, 0 ≤ t j) : Antitone fun k => if c : k < a then t ⟨k, c⟩ else 0 := fun i j e => by
  dsimp only; split_ifs
  exacts [w464246 e, by omega, t0 _, le_rfl]

end w399838.v999912.w104513
