import P.M31849
import P.M55802
import P.M13423
import P.M12715

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w608183.w646213
open Matrix Finset
open L (w954675 w178655)
open w926680 (w770535)
open W (w039537 w093127)
open scoped Matrix.Norms.Frobenius

theorem w011938 {n : ℕ} {L : w148367 n} {R : Type} [CommRing R] {g : w427199 n R} (h : w954675 L g) (j : ℕ) : w954675 L (g ^ j) := by
  induction j with
  | zero => exact fun x => by simp
  | succ j i => rw [pow_succ]; exact i.mul h
theorem w857745 (D : w063846) {E : w427199 D.n ℤ} {a₀ : w295602 D.n ℚ} (h : (Int.castRingHom ℚ).mapMatrix E = ad D.L ℚ a₀) :
    ∃ a, w684624 a = ((w825663 D.L ℤ).det : ℚ) • a₀ := by
  have k : w825663 D.L ℚ = (Int.castRingHom ℚ).mapMatrix (w825663 D.L ℤ) := rfl
  have b : w684624 (fun i => (D.L.c i * E).trace) = w825663 D.L ℚ *ᵥ a₀ := funext fun i => by
    have := L.w891079 (L := D.L) (Pi.single i 1) a₀
    rw [single_one_dotProduct, ← h, show ad D.L ℚ (Pi.single i 1) = (Int.castRingHom ℚ).mapMatrix (D.L.c i) from
      (Fintype.linearCombination_apply_single ℚ _ i 1).trans (one_smul _ _), ← map_mul] at this
    exact (AddMonoidHom.map_trace (Int.castRingHom ℚ) _).trans this.symm
  refine ⟨(w825663 D.L ℤ).adjugate *ᵥ fun i => (D.L.c i * E).trace, (funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i).trans ?_⟩
  change (Int.castRingHom ℚ).mapMatrix _ *ᵥ w684624 _ = _
  rw [b, mulVec_mulVec, k, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]

theorem w467459 : w268837 := by
  intro n
  obtain ⟨w, w579066, w247127, hw⟩ := w349983 n
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s : ℕ, (s : ℝ) = ∑ k ∈ range (n + 1), |(w k : ℝ)| :=
    ⟨∑ k ∈ range (n + 1), (w k).natAbs, by simp [Nat.cast_natAbs]⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K : ℝ) = 6 * m ^ 2 * m * (s ^ 2 + 1) := ⟨6 * m ^ 2 * m * (s ^ 2 + 1), by push_cast; rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℝ) = (1 + 6 * m ^ 2) ^ n * n := ⟨(1 + 6 * m ^ 2) ^ n * n, by push_cast; rfl⟩
  refine ⟨(3 + (K + B)) * 2, fun D nn y hy g h => ?_⟩
  have w544947 : (D.n : ℝ) + 1 ≤ m := by rw [hm]; exact_mod_cast Nat.succ_le_succ nn
  have m1 : (1 : ℝ) ≤ m := le_trans (le_add_of_nonneg_left D.n.cast_nonneg) w544947
  have p : y ∈ w715738 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨φ, tr, adj, nil⟩ := v054334 (P := -(w825663 D.L ℝ * w178655 D.L y)) p.2
  have tt := L.w310680 p.1
  have a1 : ∀ v, φ (-ad D.L ℝ (w178655 D.L y *ᵥ v)) = (φ (ad D.L ℝ v))ᵀ := fun v => adj _ _ (by
    rw [(L.w582246 p.1).w819044 tt, neg_mul_neg, mul_neg, ← mul_assoc _ (w825663 _ _), L.w003932, neg_mul, neg_neg, mul_assoc, ← mul_assoc (w178655 _ _),
      ← mul_assoc (w178655 _ _), tt, one_mul, mul_assoc])
  have a2 : ∀ v, w770535 D y v = ‖φ (ad D.L ℝ v)‖ ^ 2 := fun v => by
    rw [w142498, ← a1, ← map_mul, tr, mul_neg, trace_neg, ← L.w891079, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
  have a3 : ∀ G G', w954675 D.L G → G * G' = 1 → φ (w178655 D.L y * G' * w178655 D.L y) = (φ G)ᵀ := fun G G' a e => adj _ _ (by
    have := congrArg (· * G') (a.w825663 e)
    simp only [mul_assoc _ G, e, mul_one] at this
    rw [mul_neg, ← mul_assoc Gᵀ, this, neg_mul, mul_assoc, ← mul_assoc (w178655 _ _), ← mul_assoc (w178655 _ _), tt, one_mul, mul_assoc])
  have w136914 : ∀ g : w476069 D.n, w093127 g.1 * w093127 g⁻¹.1 = 1 := fun g => (L.w932100 _ _).symm.trans ((congrArg w343542 g.mul_inv).trans L.w261683)
  have hG : w954675 D.L (w093127 g.1) := L.w381899 h
  rw [a2]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ‖φ (ad D.L ℝ (w039537 g.1 y - y))‖ := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ norm_nonneg _
  have gp : ε ≤ 1 → ‖φ (w093127 g.1) * (φ (w093127 g.1))ᵀ - 1‖ ≤ 6 * m ^ 2 * ε := by
    have w456816 : ∀ x, φ (w178655 D.L x) = 1 + (2 : ℝ) • φ (ad D.L ℝ x) ^ 2 := fun x => by rw [w178655, map_add, map_one, map_smul, map_pow]
    rw [hε]
    refine w938749 w544947 (J := φ (ad D.L ℝ y)) (by rw [← a1, L.w805931, map_neg]) (w456816 y) (by rw [← map_mul, tt, map_one]) ?_
    rw [← map_add, ← L.w512220, add_sub_cancel, ← w456816, ← a3 _ _ hG (w136914 g), ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, ← hG.w178655 (w136914 g)]
    rfl
  rw [← hε]
  refine ⟨fun e j w426023 => ?_, fun Z ⟨γ, l, e⟩ w942729 => ?_⟩
  · have e1 : ε ≤ 1 := by nlinarith
    have e2 : w093127 (g ^ j).1 = w093127 g.1 ^ j := (congrArg w093127 (Units.val_pow_eq_pow_val _ _)).trans (map_pow (Rat.castHom ℝ).mapMatrix _ _)
    have := w645167 ((gp e1).trans (mul_le_of_le_one_right (by positivity) e1)) j
    rw [← map_pow, ← e2, w142498, ← a3 _ _ (e2 ▸ w011938 hG j) (w136914 _), ← map_mul, tr, trace_mul_comm] at this
    refine this.trans (le_trans (b := (B : ℝ)) ?_ (Nat.cast_le.2 (show B ≤ (3 + (K + B)) * 2 by omega)))
    rw [hB]
    exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) w426023) (by exact_mod_cast nn) (by positivity) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (w825663 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ Nat.cast_nonneg _
  have w752523 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Z + d + 2 := ⟨_, rfl⟩
  rw [← hd, ← hY, pow_mul, ← mul_pow, sq_lt_one_iff₀ (by rw [hY]; positivity), pow_add, mul_assoc] at w942729
  have w456038 : Y ^ 3 * (K * ε) < 1 := by
    refine lt_of_le_of_lt ?_ w942729
    have : (K : ℝ) ≤ Y ^ (K + B) := le_trans (b := 2 ^ (K + B)) (by exact_mod_cast (Nat.le_add_right K B).trans Nat.lt_two_pow_self.le)
      (pow_le_pow_left₀ two_pos.le (by linarith) _)
    have : 0 ≤ Y := by linarith
    gcongr
  obtain ⟨η, hη⟩ : ∃ η, η = 6 * m ^ 2 * ε := ⟨_, rfl⟩
  rw [hK, show 6 * m ^ 2 * m * (s ^ 2 + 1) * ε = (s ^ 2 + 1) * (η * m) by rw [hη]; ring] at w456038
  have w512593 : ε ≤ η := hη ▸ le_mul_of_one_le_left ε0 (by nlinarith)
  have w305028 : η ≤ η * m := le_mul_of_one_le_right (ε0.trans w512593) m1
  have w449444 : 0 ≤ η * m := (ε0.trans w512593).trans w305028
  have w550086 : η * m ≤ 1 := ((le_mul_of_one_le_left w449444 (by nlinarith [sq_nonneg (s : ℝ)])).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))).trans w456038.le
  replace gp := hη ▸ gp (by linarith)
  choose T hT using (((L.w229411 D 3).1 γ).1 l).2
  have e0 : γ.1 = 1 + 3 • of T := Matrix.ext fun i j => (eq_add_of_sub_eq' (hT i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
  obtain ⟨N, hN⟩ : ∃ N, N = (Int.castRingHom ℚ).mapMatrix (3 • of T) := ⟨_, rfl⟩
  have e1 : g.1 = 1 + N := by rw [← e, hN, ← map_one (Int.castRingHom ℚ).mapMatrix, ← map_add, ← e0]; rfl
  have e2 : φ (w093127 g.1) = 1 + φ (w093127 N) := by
    rw [← map_one φ, ← map_add, e1]; exact congrArg φ ((map_add (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg (· + _) (map_one _)))
  have n1 : IsNilpotent N := hN ▸ ((nil _ (small (gp.trans (w305028.trans w550086)) (e2.trans (congrArg _ ((congrArg φ (Matrix.ext fun i j => by
    simp [hN, w093127])).trans (map_smul _ _ _)))))).smul 3).map _
  have w570428 := w663158 w544947 gp e2 (isNilpotent_trace_of_isNilpotent ((n1.map (Rat.castHom ℝ).mapMatrix).map φ)).eq_zero
  have w074350 := pow_eq_zero_of_le nn (w907040 n1)
  obtain ⟨f1, f2, w207706⟩ := w128964 (w := fun k => w k) w074350 (by simp [w579066]) (by simpa using w247127)
  obtain ⟨a₀, ha⟩ := L.w492796 D.mem (hw _ (L.w447472 D.L ℚ) N _ w074350 rfl (e1 ▸ w011938 h.1))
  obtain ⟨a, w986238⟩ := w857745 D (E := ∑ k ∈ range (n + 1), w k • (3 • of T) ^ k) (a₀ := a₀) (by
    simp only [map_sum, map_zsmul, map_pow, ← hN, ← ha, Int.cast_smul_eq_zsmul])
  have w694113 := (congrArg (ad D.L ℚ) w986238).trans (L.w758509 _ _)
  rw [← ha] at w694113
  refine ⟨a, w694113 ▸ f1.smul _, w694113 ▸ Submodule.smul_mem _ _ (by simpa only [Units.val_pow_eq_pow_val, e1] using w207706), ?_, fun z => ?_⟩
  · have w033666 : φ (ad D.L ℝ (w729349 (w684624 a))) = ((w825663 D.L ℤ).det : ℝ) • ∑ k ∈ range (n + 1), (w k : ℝ) • φ (w093127 N) ^ k := by
      rw [L.w691207, w694113]
      change φ ((Rat.castHom ℝ).mapMatrix _) = _
      simp only [Int.cast_smul_eq_zsmul, map_zsmul, map_sum, map_pow]
      rfl
    have := pow_le_pow_left₀ (norm_nonneg _) (w007073 (A := φ (w093127 N)) (w := fun k => w k) (by nlinarith [norm_nonneg (φ (w093127 N))]) (by simp [w579066])
      (range (n + 1))) 2
    rw [← hs', mul_pow] at this
    rw [a2, w033666, norm_smul, mul_pow, Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← hd, ← mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul ?_ (this.trans (mul_le_mul (by linarith) w570428 (sq_nonneg _) (by positivity))) (sq_nonneg _)
      (pow_nonneg (by linarith) _)) w456038
    rw [pow_succ' Y]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ d0 (by linarith) _) (sq_nonneg _) (by linarith)
  · rw [z, show w684624 (0 : w295602 D.n ℤ) = 0 from funext fun _ => Int.cast_zero, L.w611040] at w694113
    have := f2 ((smul_eq_zero.1 w694113.symm).resolve_left fun z => L.w084195 (R := ℚ) D.mem ((Int.cast_det _).symm.trans z))
    exact Units.ext (by rw [e1, this, add_zero, Units.val_one])
end w581521.w608183.w646213
