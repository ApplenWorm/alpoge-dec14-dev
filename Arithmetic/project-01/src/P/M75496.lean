import P.M02744
import P.M39170
import P.M78616

namespace w595962

open w242173.K Matrix Complex w439130.w611278

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : v818345 ν} {κ : ℂ} {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem w891065 (h : Ω.IsSymm) (c a : V ν) (l : ν → ℤ) : ex (sym c a) * term Ω (a + c) l =
    ex (w040329 a.1 ⬝ᵥ w443008 Ω a) * (ex (2 * (w356441 c l ⬝ᵥ w443008 Ω a)) * term Ω c l) := by
  have e₁ : w356441 (a + c) l = w040329 a.1 + w356441 c l := funext fun i => by simp [w356441, w040329]; ring
  have e₂ : ∀ b : V ν, (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • w356441 b l - w040329 b.1 := fun b =>
    funext fun i => by simp [w356441, w040329]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← w340837, sym, w443008, ofReal_sub, ← w256371, Prod.fst_add, Prod.snd_add, w523211, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct, w860235 h (w040329 a.1) (w356441 c l),
    dotProduct_comm (w040329 c.2)]
  congr 1
  ring

theorem w292795 (h : (Ω.map im).PosDef) (c : V ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l, ex (s * (2 * (w356441 c l ⬝ᵥ z))) * (w356441 c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (w356441 c l ⬝ᵥ z) * (w356441 c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := w531305 h c (Real.pi * (2 * ‖z‖) + 1)
  refine w057274 one_pos ((w305819.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖w356441 c l i‖ ≤ |c.1 i| + |(l i : ℝ)| := (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖w356441 c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, w929164, ← mul_add, ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem w475452 (h : w421579 Ω) (c a : V ν) (j : ν) :
    HasDerivAt (fun t : ℝ => ex (sym c (t • a)) * w324956 Ω (t • a + c) (some j))
      (a.1 j * w385834 Ω c + Real.pi * I * ∑' l, 2 * (w356441 c l ⬝ᵥ w443008 Ω a) * (w356441 c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => ex (s * s * (w040329 a.1 ⬝ᵥ w443008 Ω a))) 0 0 := by
    simpa [ex] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const (w040329 a.1 ⬝ᵥ w443008 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul (w933000 h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (w292795 h.2 c (w443008 Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((w084119 h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((w084119 h.2 (t • a + c) none).of_norm.hasSum.mul_left ((t * a.1 j : ℝ) : ℂ))).mul_left
        (ex (sym c (t • a)))
    rw [← w197430, ← w197430, w722466 h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, v159054, ofReal_one, one_mul, mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := w891065 h.1 c (t • a) l
    simp only [w371225, Prod.smul_fst, w024670, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, w356441, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [ex, v159054, sym]

theorem v818345.w643928.w625662 (h : T.w643928 Ω W κ) (w976298 : w421579 Ω) (hW : w421579 W)
    (hA : ∀ a, w443008 W (T.map a) = A *ᵥ w443008 Ω a) (c : V ν) (j : ν) : w324956 Ω c (some j) =
      κ * ex (sym (v422919 2 T.w755921) (T.map c)) * ∑ i, w324956 W (T.map c + v422919 2 T.w755921) (some i) * A i j := by
  obtain ⟨P, hP⟩ := w976298.w867373
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := w933000 w976298 c a
  simp only [h.w911380 c, map_smul] at h1
  have h2 := h1.unique ((w933000 hW (T.map c + v422919 2 T.w755921) (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem v818345.w643928.w499906 (h : T.w643928 Ω W κ) (w976298 : w421579 Ω) (hW : w421579 W)
    (hA : ∀ a, w443008 W (T.map a) = A *ᵥ w443008 Ω a) (j k : ν) : ∃ δ, ∀ c d, d = T.map c + v422919 2 T.w755921 →
      ∑' l, w356441 c l j * w356441 c l k * term Ω c l = κ * ex (sym (v422919 2 T.w755921) (T.map c)) *
        (w385834 W d * δ + ∑' l, (w356441 d l ᵥ* A) j * (w356441 d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := w976298.w867373
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (w475452 hW d (T.map a) i).mul_const (A i j)).const_mul (κ * ex (sym (v422919 2 T.w755921) (T.map c)))
  have h2 := (w475452 w976298 c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.w625662 w976298 hW hA, hd, map_add, map_smul, ← T.sym_map c, w561525.w728276, w561525.w668331,
      ofReal_add, w561525.w958366, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (w356441 d l ᵥ* A) k * (w356441 d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ => (((w877232 hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (w356441 d l ᵥ* A) j * (w356441 d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (w356441 d l ᵥ* A) k * (w356441 d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, w356441 c l j * w356441 c l k * term Ω c l = ∑' l, w356441 c l k * (w356441 c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have w911673 : ∑ i, (T.map a).1 i * (w385834 W d * A i j) = w385834 W d * ∑ i, (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, v159054, ofReal_one, one_mul, ← hd, w911673] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : v818345 (Fin g)} {κ : ℂ}

theorem v818345.w643928.w698566 (h : T.w643928 Ω W κ) (w976298 : w421579 Ω) (hW : w421579 W) :
    ∃ B : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ, B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      w769181 Ω c = (κ * ex (sym (v422919 2 T.w755921) (T.map c))) • w769181 W (T.map c + v422919 2 T.w755921) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨B, hB, hq⟩ := w589939 A
  choose δ hδ using h.w499906 w976298 hW hper
  refine ⟨of fun q p => q.elim (p.elim 1 fun p => δ p.1.1 p.1.2) fun q => p.elim 0 (B q), ?_,
    fun c => funext fun p => ?_⟩
  · rw [pow_mul, ← hA, pow_right_comm, ← hB, ← det_reindex_self (Equiv.optionEquivSumPUnit.{0} _)]
    congr 1
    convert det_fromBlocks_zero₁₂ B (of fun (_ : PUnit.{1}) p => δ p.1.1 p.1.2) 1 using 2
    · ext (i | i) (j | j) <;> simp
    · simp
  cases p with
  | none => simp [vecMul, dotProduct, Fintype.sum_option, w279448 w976298.1, w279448 hW.1, h.2.2 c, v159054, mul_assoc]
  | some p =>
    rw [w396817, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, w279448 hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [w396817, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (w877232 hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end w595962
