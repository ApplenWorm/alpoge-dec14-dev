module
public import P.M73549

@[expose] public section

namespace w387988

private lemma w560710 (A B c : ℤ) (w : Fin 2 → ℤ) :
    w026787 A B (fun k => c * w k) = fun k => c ^ 4 * w026787 A B w k := by
  funext k
  fin_cases k <;> simp [w026787] <;> ring

private lemma w489811 (A B : ℤ) (w : Fin 2 → ℤ) (P : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (k : Fin 2) :
    MvPolynomial.eval w (w026787 A B P k) = w026787 A B (fun t => MvPolynomial.eval w (P t)) k := by
  fin_cases k <;> simp [w026787]

private lemma w862735 (A B : ℤ) (w : Fin 2 → ℤ) (i : ℕ) (k : Fin 2) :
    MvPolynomial.eval w (w643196 A B i k) = (w026787 A B)^[i] w k := by
  induction i generalizing k with
  | zero => fin_cases k <;> simp [w643196]
  | succ i ih =>
    rw [w643196, w489811, Function.iterate_succ_apply']
    congr 1
    funext t
    exact ih t

private lemma w655307 (hC : w648901) {A B : ℤ} (hD : w160820 A B ≠ 0)
    {p : ℕ} [Fact p.Prime] (W : Fin 2 → ℤ) (hW : Int.gcd (W 0) (W 1) ≠ 0) :
    Int.gcd (w026787 A B W 0) (w026787 A B W 1) ≠ 0 ∧
      padicValNat p (Int.gcd (w026787 A B W 0) (w026787 A B W 1)) ≤
        4 * padicValNat p (Int.gcd (W 0) (W 1)) + padicValInt p (4 * w160820 A B) := by
  set g := Int.gcd (W 0) (W 1) with hg
  have w453817 : 0 < g := Nat.pos_of_ne_zero hW
  set a := W 0 / (g : ℤ) with ha
  set b := W 1 / (g : ℤ) with hb
  have hab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd w453817)
  have w608196 : W = fun k => (g : ℤ) * (![a, b] : Fin 2 → ℤ) k := by
    funext k
    fin_cases k
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left (W 0) (W 1))).symm
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right (W 0) (W 1))).symm
  have hc := hC A B hD a b hab
  set c := Int.gcd (w026787 A B ![a, b] 0) (w026787 A B ![a, b] 1) with w839225
  have w229152 : (4 * w160820 A B) ≠ 0 := mul_ne_zero (by norm_num) hD
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, zero_dvd_iff] at hc
    exact w229152 hc
  have key : Int.gcd (w026787 A B W 0) (w026787 A B W 1) = g ^ 4 * c := by
    rw [w608196, w560710]
    simp only
    rw [Int.gcd_mul_left]
    simp [c, Int.natAbs_pow]
  have w504046 : g ^ 4 ≠ 0 := pow_ne_zero _ hW
  refine ⟨key ▸ mul_ne_zero w504046 hc0, ?_⟩
  rw [key, padicValNat.mul w504046 hc0, padicValNat.pow g 4]
  have hcle : padicValNat p c ≤ padicValInt p (4 * w160820 A B) := by
    have hdvd : c ∣ (4 * w160820 A B).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hc
      simpa using this
    have w713276 : (4 * w160820 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr w229152
    rw [padicValInt]
    exact (padicValNat_dvd_iff_le w713276).mp ((pow_padicValNat_dvd (n := c)).trans hdvd)
  omega

private def w834483 (A B : ℤ) (p : ℕ) (w : Fin 2 → ℤ) (i : ℕ) : ℕ :=
  padicValNat p (Int.gcd ((w026787 A B)^[i] w 0) ((w026787 A B)^[i] w 1))

private lemma w843333 (hC : w648901) {A B : ℤ} (hD : w160820 A B ≠ 0)
    (w : Fin 2 → ℤ) (hw : IsCoprime (w 0) (w 1)) (i : ℕ) :
    Int.gcd ((w026787 A B)^[i] w 0) ((w026787 A B)^[i] w 1) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction i with
  | zero => simp [Int.isCoprime_iff_gcd_eq_one.mp hw]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (w655307 (p := 2) hC hD _ ih).1

private lemma w186942 (hC : w648901) {A B : ℤ} (hD : w160820 A B ≠ 0) {p : ℕ}
    [Fact p.Prime] (w : Fin 2 → ℤ) (hw : IsCoprime (w 0) (w 1)) (i k : ℕ) :
    3 * w834483 A B p w (i + k) + padicValInt p (4 * w160820 A B) ≤
      4 ^ k * (3 * w834483 A B p w i + padicValInt p (4 * w160820 A B)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (w655307 (p := p) hC hD _
      (w843333 hC hD w hw (i + k))).2
    have hs : w834483 A B p w (i + (k + 1)) ≤
        4 * w834483 A B p w (i + k) + padicValInt p (4 * w160820 A B) := by
      rw [w834483, ← add_assoc, Function.iterate_succ_apply']
      exact h
    rw [pow_succ]
    nlinarith

private lemma w127265 (hC : w648901) {A B : ℤ} (hD : w160820 A B ≠ 0) {p : ℕ}
    [Fact p.Prime] (w : Fin 2 → ℤ) (hw : IsCoprime (w 0) (w 1)) {j m : ℕ} (hjm : j ≤ m) :
    ((4 : ℝ) ^ j - 1) / 4 ^ m * (w834483 A B p w m : ℝ) -
        3 * j * (padicValInt p (4 * w160820 A B) : ℝ) ≤
      ((∑ i : Fin j, 3 * w834483 A B p w i : ℕ) : ℝ) := by
  set d : ℝ := (padicValInt p (4 * w160820 A B) : ℝ) with hd
  set em : ℝ := (w834483 A B p w m : ℝ) with hem
  have w579870 : 0 ≤ d := Nat.cast_nonneg _
  have hi : ∀ i : Fin j, 3 * (4 : ℝ) ^ (i : ℕ) * (em / 4 ^ m) - d ≤
      3 * (w834483 A B p w i : ℝ) := by
    intro i
    have hle : (i : ℕ) ≤ m := by omega
    have h := w186942 (p := p) hC hD w hw i (m - i)
    rw [Nat.add_sub_cancel' hle] at h
    have hr : 3 * em + d ≤ (4 : ℝ) ^ (m - i) * (3 * (w834483 A B p w i : ℝ) + d) := by
      rw [hd, hem]
      exact_mod_cast h
    have h4 : (4 : ℝ) ^ m = 4 ^ (i : ℕ) * 4 ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hpos : (0 : ℝ) < 4 ^ (i : ℕ) := by positivity
    have w842435 : (0 : ℝ) < 4 ^ (m - i) := by positivity
    rw [mul_div_assoc', sub_le_iff_le_add, div_le_iff₀ (by positivity), h4]
    nlinarith [mul_le_mul_of_nonneg_left hr hpos.le, mul_nonneg hpos.le w579870,
      mul_nonneg (mul_nonneg hpos.le w842435.le) w579870]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  have w969259 : ∀ n : ℕ, ∑ i ∈ Finset.range n, 3 * (4 : ℝ) ^ i = 4 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun i => 3 * (4 : ℝ) ^ i) j, w969259] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast
  have hj : (0 : ℝ) ≤ j * d := mul_nonneg (Nat.cast_nonneg _) w579870
  calc ((4 : ℝ) ^ j - 1) / 4 ^ m * em - 3 * j * d
      ≤ (4 ^ j - 1) * (em / 4 ^ m) - j * d := by rw [div_mul_eq_mul_div, mul_div_assoc]; linarith
    _ ≤ _ := hsum

private lemma w926542 (A B : ℤ) (p j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ)
    (a b : Fin j → Fin 4) :
    (p : ℤ) ^ (∑ i : Fin j, 3 * w834483 A B p (v b) i) ∣ w103294 A B j v a b := by
  simp only [w103294, w014271, Matrix.of_apply, map_prod, map_mul, map_pow,
    w862735]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  have hdvd : ∀ k : Fin 2, (p : ℤ) ^ w834483 A B p (v b) i ∣ (w026787 A B)^[i] (v b) k := by
    intro k
    have h1 : ((p ^ w834483 A B p (v b) i : ℕ) : ℤ) ∣
        (Int.gcd ((w026787 A B)^[i] (v b) 0) ((w026787 A B)^[i] (v b) 1) : ℤ) :=
      Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
    push_cast at h1
    fin_cases k
    · exact h1.trans (Int.gcd_dvd_left _ _)
    · exact h1.trans (Int.gcd_dvd_right _ _)
  have ha : (a i : ℕ) + (3 - (a i : ℕ)) = 3 := by omega
  calc (p : ℤ) ^ (3 * w834483 A B p (v b) i)
      = ((p : ℤ) ^ w834483 A B p (v b) i) ^ (a i : ℕ) *
          ((p : ℤ) ^ w834483 A B p (v b) i) ^ (3 - (a i : ℕ)) := by
        rw [← pow_add, ha, ← pow_mul, mul_comm]
    _ ∣ _ := mul_dvd_mul (pow_dvd_pow_of_dvd (hdvd 0) _) (pow_dvd_pow_of_dvd (hdvd 1) _)

private lemma w639277 (A B : ℤ) (p j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ) :
    (p : ℤ) ^ (∑ b, ∑ i : Fin j, 3 * w834483 A B p (v b) i) ∣
      (w103294 A B j v).det := by
  set M := w103294 A B j v
  set c : (Fin j → Fin 4) → ℤ := fun b =>
    (p : ℤ) ^ (∑ i : Fin j, 3 * w834483 A B p (v b) i)
  have hM : M = (Matrix.of fun a b => M a b / c b) * Matrix.diagonal c := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.of_apply]
    exact (Int.ediv_mul_cancel (w926542 A B p j v a b)).symm
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact Dvd.intro_left _ rfl

theorem w658567 : w870023 := by
  intro hC A B hD p hp j m v hjm w573381 w557112
  have : Fact p.Prime := ⟨hp⟩
  have w107972 : ∑ b, ∑ i : Fin j, 3 * w834483 A B p (v b) i ≤
      padicValInt p (w103294 A B j v).det :=
    ((padicValInt_dvd_iff _ _).mp (w639277 A B p j v)).resolve_left w557112
  calc _ ≤ ∑ b, ((∑ i : Fin j, 3 * w834483 A B p (v b) i : ℕ) : ℝ) :=
        Finset.sum_le_sum fun b _ => w127265 hC hD (v b) (w573381 b) hjm
    _ = ((∑ b, ∑ i : Fin j, 3 * w834483 A B p (v b) i : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ _ := by exact_mod_cast w107972

end w387988
