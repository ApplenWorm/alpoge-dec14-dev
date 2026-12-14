import P.M24435
import P.M79974
import P.M59423

set_option autoImplicit false
noncomputable section
namespace w399838.K.w559729
open Matrix MvPolynomial w060607

variable {N : ℕ} {a ι : Type} [Fintype ι] {V : ValuationSubring ℂ}
theorem w365017 [DecidableEq ι] (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {M : Matrix ι ι ℂ} (h : ∀ i j, w123946 N (M i j)) : w123946 (w857491^[12] N) M.det := by
  rw [det_apply', Function.iterate_add_apply w857491 4 8]
  refine w430289 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (c.trans (Nat.le_add_right N 2))).trans ((Nat.factorial_le_pow _).trans (w761155 (by norm_num : 1 ≤ 8) N))
  · have := t.trans (w180749 4 N)
    rw [Function.iterate_add_apply w857491 4 4]
    exact w722621 (w511838 (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; omega) (by omega)) (w924825 c fun i _ => h _ i) this
theorem small (w085240 : w061500) (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {T : Matrix a ι ℂ} (h : ∀ i j, w123946 N (T i j))
    (hV : ∀ z, w123946 (w857491^[20] N) z → z ∈ V) (v : ι → ℂ) (l : ∀ i, V.valuation ((T *ᵥ v) i) < 1) :
    ∃ w, T *ᵥ w = T *ᵥ v ∧ ∀ j, V.valuation (w j) < 1 := by
  obtain ⟨κ, _, _, f, k, e⟩ := v376252 T
  have s : ∀ i j, w123946 N ((T.submatrix f id)ᴴ i j) := fun i j => (w085240 N _ (h (f j) i)).2.2.2.1 starRingAut
  have g : ∀ i j, w123946 (w857491^[8] N) ((T.submatrix f id * (T.submatrix f id)ᴴ) i j) := fun i j => by
    rw [Function.iterate_add_apply w857491 4 4]
    exact w430289 (c.trans (w180749 4 N)) fun x _ => w722621 (h (f i) x) (s x j) t
  refine ⟨_, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) e), ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine w953931 (fun i j => hV _ (w758391 (s i j) (w180749 20 N))) (w953931 (fun i j => ?_) fun i => l (f i))
  generalize T.submatrix f id * (T.submatrix f id)ᴴ = G at g
  have t' := t.trans (w180749 8 N)
  have d := fun {M : Matrix κ κ ℂ} => w365017 t' (k.trans (c.trans (w180749 8 N))) (M := M)
  rw [Function.iterate_add_apply w857491 12 8] at hV
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine mul_mem (hV _ (w128281 (d g))) (hV _ (d fun x y => ?_))
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using w511838 (K := ℂ) (c := 1) (by rw [abs_one]; omega) (one_le_two.trans t'), w031921 (one_le_two.trans t'), g x y]
theorem flat (he : w841765) (w085240 : w061500) : w259524 := fun σ μ ν _ _ R M g c c' h p pp l V w573381 => by
  have g' : 65536 ≤ R := g
  have d1 : R + 1 < A 1 (R + 1) := lt_ack_right 6 _
  have d2 : w857491^[20] (w857491 (A 1 (R + 1))) ≤ A 3 R := (w461592 (k := 21) (R := A 1 (R + 1)) (le_trans (by omega) d1.le)).trans
    (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R)))
  have hV : ∀ z, w123946 (w857491^[20] (w857491 (A 1 (R + 1)))) z → z ∈ V := fun z a => (w085240 _ z a).2.2.2.2.2.1 p pp (d2.trans_lt l) V w573381
  replace he := fun N d => (he (IsLocalRing.ResidueField V) (Option σ) μ ν (R + 1) N (g'.trans R.le_succ)
    (by rw [Fintype.card_option]; omega) (by omega) d).1
  generalize A 1 (R + 1) = D at d1 hV he
  have r : R ≤ w857491 D := le_trans (by omega) (w180749 1 D)
  refine w937391 (P := w123946 R) (w031921 (by omega)) h fun N hN => lift (fun i j => ⟨(hN i j).1, fun m =>
    hV _ (w758391 ((hN i j).2 m) (r.trans (w180749 20 _)))⟩) (fun N d => he N fun i j => (d i j).trans R.le_succ) fun v v1 v2 => ?_
  obtain ⟨s, s1, s2⟩ := box (K := ℂ) (Option σ) D
  obtain ⟨v, rfl⟩ := w322772 fun j => s2 _ (v1 j)
  obtain ⟨w, w247127, w187560⟩ := small w085240 (T := v401834 N s) (by omega) (by
    rw [Fintype.card_prod, Fintype.card_coe, w857491, pow_succ' _ (D + 1)]
    rw [Fintype.card_option] at s1
    exact Nat.mul_le_mul (by omega) (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))))
    (fun i j => w758391 (by
      classical
      rw [v401834, of_apply, coeff_mul_monomial', mul_one]
      split_ifs
      exacts [(hN _ _).2 _, w031921 (by omega)]) r) hV v fun i => w327925 v i ▸ v2 _ _
  exact ⟨_, w339769.1 w247127, (w805805 (P := (V.valuation · < 1)) (by simp)).2 w187560⟩

end w399838.K.w559729
