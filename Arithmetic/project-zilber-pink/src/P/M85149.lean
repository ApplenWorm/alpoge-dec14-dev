import P.M77963
import P.M15035
import P.M43568
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w816299
open w581521 w581521.w063846 w581521.L Matrix Filter Topology
open w810138 (w163463 w654877)
variable {D : w063846} {P γ : w473129 D.n} {c c' : ℝ} {y : w295602 D.n ℝ} {n a b k : ℕ} {F : ℕ → ℕ}

theorem w009409 (a : w323984 D.L D.y₀ γ) (h : D.v035323 P c y) : D.v035323 (γ * P) c (v089970 γ y) := ⟨v286093.w688049 a h.1, h.2.imp fun χ w => by
  have i := (w619373 (R := ℝ) γ).1
  have k := (R.w883293 a.1).w825663 i
  have t := (R.w883293 a.1).w178655 (y := y) i
  convert w using 1
  change (w656176 ℝ (γ * P))ᵀ * -(w825663 D.L ℝ * w178655 D.L (w163463 _ *ᵥ y)) * w656176 ℝ (γ * P) = (w656176 ℝ _)ᵀ * -(w825663 D.L ℝ * w178655 D.L y) * w656176 ℝ _
  rw [t, w283727]
  nth_rewrite 2 [← k]
  simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, w163463]
  rw [← mul_assoc (w656176 ℝ _⁻¹), (w619373 _).2, one_mul]⟩
theorem w517979 (h : D.v035323 P c y) (l : c' ≤ c) : D.v035323 P c' y := ⟨h.1, h.2.imp fun _ w => ⟨w.1, w.2.1, fun i j =>
  (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (w.2.2.1 i j), fun m => (mul_le_mul_of_nonneg_right l
    (Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))).trans (w.2.2.2 m)⟩⟩
theorem w944629 (h : D.v035323 P c y) (c0 : 0 < c') (l : 2 * c' ≤ c) : ∀ᶠ y' in 𝓝[D.X] y, D.v035323 P c' y' := by
  obtain ⟨χ, -, p, a, b⟩ := h.2
  have w032096 : Continuous (ad D.L ℝ) := (w447472 D.L ℝ).continuous_of_finiteDimensional
  have t : Continuous fun y => (w656176 ℝ P)ᵀ * D.w569409 y * w656176 ℝ P := (continuous_const.matrix_mul (continuous_const.matrix_mul
    (continuous_const.add ((w032096.pow 2).const_smul (2 : ℝ)))).neg).matrix_mul continuous_const
  filter_upwards [self_mem_nhdsWithin,
    w305471 (fun i j => ((t.matrix_elem i j).tendsto y).mono_left nhdsWithin_le_nhds) c0 l p a b] with x m u
  have s : (D.w569409 x).IsSymm := (v286093.w716345 m).1
  exact ⟨m, χ, by rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, s.eq, Matrix.mul_assoc], p, u⟩
theorem w988733 {P : w473129 n} (h : w421579 a P) : w421579 a P⁻¹ := fun i j => (h i j).symm
theorem w096359 {P Q : w473129 n} (h : w421579 a P) (h' : w421579 b Q) (l : n * (a * b) ≤ k) : w421579 k (P * Q) := fun i j =>
  ⟨w536605 (by rwa [Fintype.card_fin]) (fun i j => (h i j).1) (fun i j => (h' i j).1) i j,
    w536605 (by rwa [Fintype.card_fin, mul_comm b]) (fun i j => (h' i j).2) (fun i j => (h i j).2) i j⟩
theorem w494813 (h : 1 ≤ a) : w421579 a (1 : w473129 n) := fun i j => by
  rw [inv_one, and_self, Units.val_one, one_apply]
  split_ifs <;> simp [h]

theorem v040221 (g : w265480 F) (w508402 : w963937 F) (w222901 : w164282 F) : w883958 (w733626 F) := fun D R s => by
  obtain ⟨e1, e2, -⟩ := w139441.at w508402 g s 0 1
  obtain ⟨-, -, w694113, w033666⟩ := w139441.at w508402 g s 2 3
  have w971503 := (w099830 g s 1).1
  have l : 2 * F^[1] R ≤ F^[2] R := (w693945.v665522 w971503 (j := 0) (w693945.w220534 w971503 (by decide)) le_rfl).trans (w283641 g R)
  have w702372 : R ≤ F^[2] R := J.w844177 g (a := 0) (by decide) R
  have w079641 : F^[2] R ≤ w733626 F R := w298627 g le_rfl
  have w285968 : A 4 (F^[3] R) ≤ w733626 F R := (w283641 (k := 4) g R).trans (w298627 g le_rfl)
  obtain ⟨B, ⟨nb, -⟩, -⟩ := w099830 g s 3
  have w222901 := w222901 D R _ s (J.w671028 g R)
  generalize F^[1] R = r at e1 e2 w971503 l
  generalize F^[2] R = r' at w694113 w033666 l w702372 w079641
  generalize F^[3] R = b at w694113 w033666 w285968 B nb
  generalize w733626 F R = x at w079641 w285968 w222901 ⊢
  have w575353 : (0 : ℝ) < r := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) w971503)
  have r1 : (2 : ℝ) * r ≤ r' := by exact_mod_cast l
  have r2 : (0 : ℝ) < r' := by linarith
  have w277002 : 0 < b := lt_of_lt_of_le (by decide) B
  have w087246 := w693945.v665522 B (j := 0) le_rfl le_rfl
  have w105579 := w693945.w857491 B w087246 (w693945.v381367 le_rfl)
  have w358612 : D.n * ((b * b) ^ (b + 1) * (b * b) ^ b) ≤ x :=
    (w693945.v665522 B (w693945.v381367 nb) (w693945.v665522 B (w693945.w857491 B w087246 (w693945.ad B (j := 0) le_rfl w277002)) w105579)).trans w285968
  have w862949 : (b * b) ^ b ≤ x := (w693945.up w105579).trans w285968
  have w109143 : ∀ {M γ}, γ ∈ D.w499190 M → w323984 D.L D.y₀ γ := fun h => (((w229411 D _).1 _).1 h).1
  have w791086 := fun y m => (e1 y m).imp fun P u => w944629 (c' := 1 / r') u (by positivity) (by
    rw [mul_one_div, div_le_div_iff₀ r2 w575353]; linarith)
  have w376330 := w517979 e2 (one_div_le_one_div_of_le w575353 (by linarith : (r : ℝ) ≤ r'))
  have key := fun M m0 m => (w033666 M m0 m).elim fun f u => v899362 (Γ := D.w499190 M) isPreconnected_connectedComponentIn (fun _ _ h => h.1)
    w791086 w376330 (fun γ h y => ⟨_, fun _ => w009409 (w109143 h)⟩) f u (Z := fun k => w421579 ((b * b) ^ k))
    (fun _ => w494813 (Nat.pow_pos (Nat.mul_pos w277002 w277002))) fun k Q P P' y w u v => w096359 w (w694113 P P' y u v)
      ((Nat.mul_le_mul_right _ nb).trans_eq (by ring))
  refine ⟨fun y m => ?_, w222901, fun M m0 m => ⟨(key M m0 (m.trans w702372)).2.trans (Subgroup.closure_mono
    fun γ ⟨h, Q, Q', u, v, w⟩ => ⟨h, w ▸ w096359 u (w988733 v) w358612⟩), fun γ h => ?_⟩⟩
  · obtain ⟨P, u⟩ := w791086 y m
    obtain ⟨γ, h, w⟩ := (key 3 three_pos ((le_trans (by decide) s.1).trans w702372)).1 P y (u.self_of_nhdsWithin m)
    exact ⟨_, inv_mem h, _, w410405 w w862949, w517979 (w009409 (w109143 (inv_mem h)) (u.self_of_nhdsWithin m))
      (one_div_le_one_div_of_le r2 (Nat.cast_le.2 w079641))⟩
  · obtain ⟨δ, d, w⟩ := (key M m0 (m.trans w702372)).1 _ _ (w009409 (w109143 (inv_mem h)) w376330)
    exact ⟨_, w410405 (w988733 w) w862949, inv_mem (mul_mem (inv_mem (Subgroup.subset_closure ⟨w109143 d, fun _ _ => one_dvd _⟩))
      (mul_mem (inv_mem h) (one_mem _))), by simpa using d⟩

end w399838.w276988.w816299
