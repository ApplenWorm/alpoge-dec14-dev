import P.M90224
import P.M01928

namespace w595962

open w439130.w611278 Matrix

variable {g : ℕ}

noncomputable def w127730 (Z : Matrix (Fin g) (Fin g) ℂ) (p : w574215 g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def w357107 (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (w574215 g) (w574215 g) ℂ :=
  of fun q p => w127730 (A * w629181 p * Aᵀ) q

private theorem w777421 (p : w574215 g) : (w629181 p).IsSymm := by
  simp [w629181, Matrix.IsSymm, add_comm]

private theorem w062581 (p q : w574215 g) :
    w127730 (w629181 p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [w127730, w629181, Matrix.add_apply, single_apply, Subtype.mk.injEq,
    Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

private theorem w117188 {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, w127730 Z p • w629181 p = Z := by
  have key : ∀ q : w574215 g,
    (∑ p, w127730 Z p • w629181 p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, w127730 Z p * w127730 (w629181 p) q = w127730 Z
        q
      simp [w062581]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ =>
      congrArg (w127730 Z p * ·) ((w777421 p).apply j i)

private theorem w672771 (A : Matrix (Fin g) (Fin g) ℂ) (p : w574215 g) :
    ∑ q, w357107 A q p • w629181 q = A * w629181 p * Aᵀ :=
  w117188 (by simp [Matrix.IsSymm, (w777421 p).eq, Matrix.mul_assoc])

private theorem w696159 (A B : Matrix (Fin g) (Fin g) ℂ) :
    w357107 (A * B) = w357107 A * w357107 B := by
  ext q p
  have : A * B * w629181 p * (A * B)ᵀ = A * (B * w629181 p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [w357107, of_apply, this, ← w672771, Matrix.mul_sum, Matrix.sum_mul,
    w127730,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

private theorem w951734 (d : Fin g → ℂ) :
    w357107 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : w357107 (diagonal d) q p = d q.1.1 * d q.1.2 * w127730
    (w629181 p) q := by
    simp only [w357107, of_apply, w127730, diagonal_transpose, mul_diagonal,
      diagonal_mul]
    ring
  simp [this, w062581, diagonal_apply, eq_comm]

private theorem w154317 (d : Fin g → ℂ) :
    ∏ p : w574215 g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) :
    ∏ p : w574215 g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib,
      ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) :
    ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem w889399 (A : Matrix (Fin g) (Fin g) ℂ) :
    (w357107 A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (w357107 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [w951734, det_diagonal, det_diagonal, w154317]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (w357107 (A * B)).det = (w357107 A).det * (w357107 B).det := by
    rw [w696159, det_mul]
  refine diagonal_transvection_induction (fun A => (w357107 A).det = A.det ^ (g + 1)) A
    (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply,
      single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one,
    hd] at h₁
  have h₂ : (w357107 (transvection i j c)).det ≠ 0 :=
    left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (w357107 (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (w357107 A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem w825767 (g : ℕ) : Fintype.card (w574215 g) = g * (g + 1) / 2 := by
  have h := w154317 (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (w574215 g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

private theorem w092718 (u : Fin g → ℂ) (p : w574215 g) :
    u ⬝ᵥ w629181 p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [w629181, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem w589939 (A : Matrix (Fin g) (Fin g) ℂ) :
    ∃ B : Matrix (w574215 g) (w574215 g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : w574215 g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : w574215 g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, w889399 A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← w092718, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec,
    ← w672771, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, w092718, smul_eq_mul]
  ring

end w595962

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : v818345 ν} {κ : ℂ}
    {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem w891065 (h : Ω.IsSymm) (c a : w340506 ν) (l : ν → ℤ) :
    w244397 (w040172 c a) * term Ω (a + c) l =
    w244397 (w903786 a.1 ⬝ᵥ w635763 Ω a) *
      (w244397 (2 * (w356441 c l ⬝ᵥ w635763 Ω a)) * term Ω c l) := by
  have e₁ : w356441 (a + c) l = w903786 a.1 + w356441 c l :=
    funext fun i => by simp [w356441, w903786]; ring
  have e₂ : ∀ b : w340506 ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • w356441 b l - w903786 b.1 := fun b =>
    funext fun i => by simp [w356441, w903786]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← w928827, w040172, w635763, ofReal_sub, ← w563256,
    Prod.fst_add, Prod.snd_add, w897630, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct,
      w121944 h (w903786 a.1) (w356441 c l),
    dotProduct_comm (w903786 c.2)]
  congr 1
  ring

theorem w292795 (h : (Ω.map im).PosDef) (c : w340506 ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l,
      w244397 (s * (2 * (w356441 c l ⬝ᵥ z))) * (w356441 c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (w356441 c l ⬝ᵥ z) * (w356441 c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := w531305 h c (Real.pi * (2 * ‖z‖) + 1)
  refine w405761 one_pos ((w685938.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
    simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖w356441 c l i‖ ≤ |c.1 i| + |(l i : ℝ)| :=
    (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖w356441 c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by
    positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, w647813, ← mul_add,
    ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem w475452 (h : w021954 Ω) (c a : w340506 ν) (j : ν) :
    HasDerivAt (fun t : ℝ => w244397 (w040172 c (t • a)) * w767398 Ω (t • a + c) (some j))
      (a.1 j * w498431 Ω c + Real.pi * I * ∑' l,
        2 * (w356441 c l ⬝ᵥ w635763 Ω a) * (w356441 c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => w244397 (s * s * (w903786 a.1 ⬝ᵥ w635763 Ω a))) 0
    0 := by
    simpa [w244397] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (w903786 a.1 ⬝ᵥ w635763 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul
    (w092146 h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (w292795 h.2 c (w635763 Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((w547766 h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((w547766 h.2 (t • a + c) none).of_norm.hasSum.mul_left
        ((t * a.1 j : ℝ) : ℂ))).mul_left
        (w244397 (w040172 c (t • a)))
    rw [← w754681, ← w754681, w766430 h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, w360844, ofReal_one, one_mul,
      mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := w891065 h.1 c (t • a) l
    simp only [w731808, Prod.smul_fst, w985513, smul_dotProduct, dotProduct_smul,
      smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, w356441, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [w244397, w360844, w040172]

theorem v818345.w643928.w073331 (h : T.w643928 Ω W κ) (w976298 : w021954 Ω)
    (hW : w021954 W)
    (hA : ∀ a, w635763 W (T.map a) = A *ᵥ w635763 Ω a) (c : w340506 ν) (j : ν) :
      w767398 Ω c (some j) =
      κ * w244397 (w040172 (v422919 2 T.w755921) (T.map c)) * ∑ i,
        w767398 W (T.map c + v422919 2 T.w755921) (some i) * A i j := by
  obtain ⟨P, hP⟩ := w976298.w643088
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := w092146 w976298 c a
  simp only [h.w393718 c, map_smul] at h1
  have h2 := h1.unique ((w092146 hW (T.map c + v422919 2 T.w755921)
    (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem v818345.w643928.w499906 (h : T.w643928 Ω W κ) (w976298 : w021954 Ω)
    (hW : w021954 W)
    (hA : ∀ a, w635763 W (T.map a) = A *ᵥ w635763 Ω a) (j k : ν) :
      ∃ δ, ∀ c d, d = T.map c + v422919 2 T.w755921 →
      ∑' l, w356441 c l j * w356441 c l k * term Ω c l = κ * w244397
        (w040172 (v422919 2 T.w755921) (T.map c)) *
        (w498431 W d * δ + ∑' l, (w356441 d l ᵥ* A) j * (w356441 d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := w976298.w643088
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (w475452 hW d (T.map a) i).mul_const (A i j)).const_mul
      (κ * w244397 (w040172 (v422919 2 T.w755921) (T.map c)))
  have h2 := (w475452 w976298 c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.w073331 w976298 hW hA, hd, map_add, map_smul, ← T.sym_map c,
      w626434, w685715,
      ofReal_add, w928827, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (w356441 d l ᵥ* A) k * (w356441 d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ =>
      (((w877232 hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (w356441 d l ᵥ* A) j * (w356441 d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (w356441 d l ᵥ* A) k * (w356441 d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, w356441 c l j * w356441 c l k * term Ω c l = ∑' l,
    w356441 c l k * (w356441 c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have w911673 : ∑ i, (T.map a).1 i * (w498431 W d * A i j) = w498431 W d * ∑ i,
    (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left,
    add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, w360844, ofReal_one, one_mul, ← hd,
      w911673] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : v818345 (Fin g)} {κ : ℂ}

theorem v818345.w643928.w698566 (h : T.w643928 Ω W κ) (w976298 : w021954 Ω)
    (hW : w021954 W) :
    ∃ B : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ,
      B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      w769181 Ω c = (κ * w244397 (w040172 (v422919 2 T.w755921) (T.map c))) • w769181 W
        (T.map c + v422919 2 T.w755921) ᵥ* B := by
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
  | none =>
    simp [vecMul, dotProduct, Fintype.sum_option, w279448 w976298.1, w279448 hW.1, h.2.2 c,
      w360844, mul_assoc]
  | some p =>
    rw [w396817, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, w279448 hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [w396817, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (w877232 hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem v818345.w849549 (T : v818345 (Fin g)) : ∃ γ : w618230 (Fin g),
    (∀ a, γ.map a = T.map a + v422919 2 T.w755921) ∧ ∀ a,
      γ.phase a = w244397 (w040172 (v422919 2 T.w755921) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (v422919 n l) = v422919 n l' := fun n l =>
    (T.w127640 l).imp fun l' e => by rw [v422919, v422919, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (v422919 2 T.w755921)),
    fun a => w244397 (w040172 (v422919 2 T.w755921) (T.map a)), fun n a a' => ?_, ⟨T.w755921, by
      simp⟩,
    fun a => w726714 _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [v154270, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.w014816 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, v422919, v422919, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, v422919, v422919, w478646, w844390,
      w699023, w244397, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.w755921.1 ⬝ᵥ l'.2 - T.w755921.2 ⬝ᵥ l'.1)]
    generalize T.w755921.1 ⬝ᵥ l'.2 - T.w755921.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem w276772 {b b' : v892385 (Fin g) M}
    (h : v154270 1 (w680086 b) (w680086 b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by
    simpa [w680086, v422919, w099752] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by
      simpa [w680086, v422919, w099752] using congrFun (congrArg Prod.snd hl) i))

theorem w910223 (hM : M ≠ 0) (b : v892385 (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w244397 ((l.1 ⬝ᵥ l.2 : ℤ) + w040172 (w680086 b) (w099752 l)) ^ (2 * M) =
      1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [w881204, w478646,
    w699023]
  generalize (w881019 b).1 ⬝ᵥ l.2 - (w881019 b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [w244397, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem v818345.w423476 (T : v818345 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : v697191 g M, ∀ Ω W κ, w021954 Ω → w021954 W → T.w643928 Ω W κ →
      s.w891620 Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.w849549
  have h₁ (b : v892385 (Fin g) M) :
    ∃ (b' : v892385 (Fin g) M) (l : _),
    γ.map (w680086 b) = w680086 b' + w099752 l := by
    obtain ⟨b', l, e⟩ :=
      (((γ.w819990 M _ _).2 (w032708 hM dvd_rfl b)).trans
      (γ.map_zero.w955924 h₂ hM)).w033163 hM
    exact ⟨b', l, by simpa [v422919, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : v154270 1 (γ.map (w680086 b)) (w680086 (σ b)) :=
    ⟨l b, by simp [hσ, v422919]⟩
  have h₄ (b : v892385 (Fin g) M) : w855666 b ≠ 0 := w232323 _
  refine ⟨⟨σ, fun b => w855666 b * γ.phase (w680086 b) * w244397
    (((l b).1 ⬝ᵥ (l b).2 : ℤ) + w040172 (w680086 (σ b)) (w099752 (l b))) /
    w855666 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ w976298 hW h => ?_⟩
  · obtain ⟨b', e⟩ :=
      γ.w762899 hM h₂ (w032708 hM dvd_rfl b)
    exact ⟨b', w276772 ((h₃ b').symm.trans e)⟩
  · have k (b : v892385 (Fin g) M) : w855666 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, w864774, one_pow]
    have k' : γ.phase (w680086 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by
        ring, pow_mul, w881204, ← v422919, γ.w033751 M _ h₂,
          one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, w910223 hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ :=
      hχ q ((γ.w819990 4 _ _).1 (hq.trans (γ.map_zero.w955924 (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.v873494 two_ne_zero (one_dvd 2)).trans ((γ.w819990 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.w698566 w976298 hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, v697191.null, w360781 w976298.1,
      w360781 hW.1,
      h.2.2, w360844, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← w279448 hW.1,
        w215449, w279448 hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => w769181 Ω (w680086 (f i)) j) = of (fun i j =>
      (κ * (γ.phase (w680086 (f i)) *
        w244397 (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + w040172 (w680086 (σ (f i)))
          (w099752 (l (f i)))))) *
          ((of fun i j => w769181 W (w680086 (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply,
        w215449,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, w855666 (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, v697191.v489398, w282201 w976298, w282201 hW, w283965, e,
      det_mul_column,
      det_mul, w283965, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, w825767, Function.comp_apply, w277345]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem v697191.w280352 :
    ∃ s : v697191 g M, s.v223920 ∧ ∀ Ω, s.null Ω = w667951 M Ω ∧
    s.v489398 Ω = fun f => w593078 M Ω f ^ 4 := by
  let s : v697191 g M :=
    ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = w667951 M Ω ∧ s.v489398 Ω = fun f => w593078 M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [v697191.v489398, s]⟩
  have k (Ω) : s.w891620 Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω w976298 => ⟨Ω, w976298, k Ω⟩, fun Ω w976298 => ⟨Ω, w976298, k Ω⟩⟩, h⟩

theorem v697191.w904714 (r s : v697191 g M) :
    ∃ u : v697191 g M, ∀ Ω W Z, r.w891620 Ω W → s.w891620 W Z → u.w891620 Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.w033751, s.w033751,
      one_mul], fun χ h => s.w537560 _ (r.w537560 χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, v697191.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, v697191.v489398, smul_eq_mul, Function.comp_apply, mul_pow,
      Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem v155653.w862070 {W : Matrix (Fin g) (Fin g) ℂ} (s : v155653 Ω W) :
    ∃ (T : v818345 (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, w021954 Z → w021954 (f Z) ∧ (∃ Y, w021954 Y ∧ f Y = Z) ∧ ∃ κ,
        T.w643928 Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := w866868 hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨w368538 k hS, w793610 k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := w756514 hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨w974912 k hU, w272194 k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, w452761 i, rfl, fun Z k =>
      ⟨w711506 k i, w684166 k i, _, w432085 k i⟩⟩

theorem w423476 (hM : M ≠ 0) (h₂ : Even M) (h : w021954 Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen v155653 Ω W) : ∃ s : v697191 g M, s.v223920 ∧ s.w891620 Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := v697191.w280352 (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.w862070
    obtain ⟨s, hs⟩ := T.w423476 hM h₂
    have k (Z) (w512847 : w021954 Z) : s.w891620 Z (f Z) :=
      (hf Z w512847).2.2.elim fun κ => hs _ _ κ w512847 (hf Z w512847).1
    obtain ⟨u, hu⟩ := r.w904714 s
    refine ⟨u, ⟨fun X hX => ?_, fun Z w512847 => ?_⟩, hu _ _ _ r₂ (k _ (w923339 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z w512847).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end w595962

end
