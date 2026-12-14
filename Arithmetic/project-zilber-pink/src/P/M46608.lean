import P.M57877

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w300739
open Matrix w581521.L w581521.E.w590302 Finset IsUltrametricDist
open IsNilpotent (exp)
open w209888 (w732326 w579530 w831843 w490593)
open A (w791763 w645121 w051035 w317951 w312257 w550453 w344644 w835860 w240368 w198786 w391818 v142819)
variable {n l : ℕ} [Fact l.Prime] {L : w148367 n} {a x : w295602 n ℚ_[l]} {g N N' : w427199 n ℚ_[l]} {t : ℚ_[l]}

theorem w899077 (a : ‖N‖ ≤ 1) (b : ‖N'‖ ≤ 1) (j : ℕ) : ‖N ^ j - N' ^ j‖ ≤ ‖N - N'‖ := by
  induction j with
  | zero => simp
  | succ j i =>
    rw [show N ^ (j + 1) - N' ^ (j + 1) = N * (N ^ j - N' ^ j) + (N - N') * N' ^ j by rw [pow_succ', pow_succ']; noncomm_ring]
    exact w550453 ((w110838 a _).trans i) (w962180 (pow_mem (S := v142819 n l) b j) _)
theorem w619901 (h : IsNilpotent N) : N ^ (n + 1) = 0 := by
  have := aeval_self_charpoly N
  rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] at this
  exact pow_eq_zero_of_le n.le_succ (by simpa using this)
theorem w623490 (h : IsNilpotent N) (t : ℚ_[l]) : exp (t • N) = ∑ k ∈ range (n + 1), (t ^ k / k.factorial) • N ^ k := by
  rw [IsNilpotent.exp_eq_sum (w619901 (h.smul t))]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_pow, ← Rat.cast_smul_eq_qsmul ℚ_[l], smul_smul, div_eq_inv_mul]
  simp
theorem w419407 (ln : n < l) (h : ‖t‖ ≤ l) {M : ℕ → w427199 n ℚ_[l]} {r : ℝ} (b : ∀ k, ‖M k‖ ≤ r) :
    ‖∑ k ∈ range (n + 1), (t ^ k / k.factorial) • M k‖ ≤ l ^ n * r := by
  have w575353 := (norm_nonneg _).trans (b 0)
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k m => ?_
  rw [mem_range_succ_iff] at m
  rw [norm_smul, norm_div, w873529 fun d => ((Fact.out : l.Prime).dvd_factorial.1 d).not_gt (m.trans_lt ln), div_one, norm_pow]
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) h k).trans (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) m)) (b k)
    (norm_nonneg _) (by positivity)
theorem w292208 (d : ‖(w825663 L ℚ_[l]).det‖ = 1) (h : ∀ y, ‖y‖ ≤ 1 → ‖(ad L ℚ_[l] y * ad L ℚ_[l] x).trace‖ < 1) : ‖x‖ < 1 := by
  have a : ‖(w825663 L ℚ_[l]).adjugate‖ ≤ 1 := by
    rw [← w367697 (Int.castRingHom ℚ_[l]), ← RingHom.map_adjugate]
    exact (w968726 zero_le_one).2 fun i j => Padic.norm_int_le_one _
  have := w051035 a (w825663 L ℚ_[l] *ᵥ x)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, norm_smul, d, one_mul] at this
  refine this.trans_lt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), w891079]
  exact h _ (by rw [Pi.norm_single, norm_one])
theorem w195323 (h : ‖N‖ ≤ 1) {k : ℕ} (h' : ‖N ^ k‖ < 1) : ‖N.trace‖ < 1 := w902978 ((w968726 zero_le_one).1 h) ((w015743 one_pos).1 h')

theorem w699507 (w322294 : w608183.w210422) (is : w883683) : w430145 := by
  rintro n L l _ ⟨J, w513829⟩ ln d a π V g s t pj w173738 w835748 w076561 fx w398963 w510753
  have l1 : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  have w990714 : n < l := by omega
  obtain ⟨P, p1, p2, w042049, w182631, w682313, w734003, w868376⟩ := proj w322294 w513829 t w835748 (fun x m => (fx x m).1) (r := ((l : ℝ) ^ (2 * n))⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)))
  have w450000 : ∀ x : w295602 n ℚ_[l], (∀ y, y ⬝ᵥ w825663 L ℚ_[l] *ᵥ x = 0) → x = 0 := fun x e =>
    eq_zero_of_mulVec_eq_zero (w084195 w513829) (funext fun i => (single_one_dotProduct i _).symm.trans (e _))
  have c := w682313 π (ext_of_mulVec_single fun i => sub_eq_zero.1 (w450000 _ fun y => by
    have e := fun x => w240368 pj (w344644.1 w173738 _ (w198786 pj x))
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVec_sub, dotProduct_sub, ← w391818 pj, ← w391818 pj, sub_eq_zero, ← neg_inj, ← w519622, ← w519622,
      ← w391818 pj, e]))
  have q : w071842 L (P * π) (V ⊓ LinearMap.eqLocus P.mulVecLin .id) := ⟨(w791763 zero_le_one).2 ((w110838 p1 _).trans ((w791763 zero_le_one).1 pj.1)),
    by rw [c.symm.mul_mul_mul_comm, p2, pj.2.1], by rw [transpose_mul, mul_assoc, w042049, ← mul_assoc, pj.2.2.1, mul_assoc, c.eq],
    le_antisymm (by
      rintro _ ⟨x, rfl⟩
      exact ⟨by rw [c.eq, mulVecLin_apply, ← mulVec_mulVec]; exact w198786 pj _, (mulVec_mulVec x P (P * π)).trans (by rw [← mul_assoc, p2]; rfl)⟩)
      fun x m => ⟨x, (mulVec_mulVec x P π).symm.trans (by rw [w240368 pj m.1]; exact m.2)⟩,
    fun x u y w => ⟨pj.2.2.2.2 x u.1 y w.1, w182631 x y u.2 w.2⟩⟩
  obtain ⟨x, u, z, w, w253539, w223984⟩ := is n L l ⟨J, w513829⟩ w990714 d _ _ q (by_contra fun e => w510753 fun x m => by
    have m' := w198786 q x
    rw [← mulVec_mulVec, w240368 pj m] at m'
    refine ⟨_, ⟨m'.1, w450000 (ad L ℚ_[l] a *ᵥ P *ᵥ x) fun y => ?_⟩, inv_inv ((l : ℝ) ^ (2 * n)) ▸ w868376 x⟩
    have f : P *ᵥ ad L ℚ_[l] a *ᵥ P *ᵥ x = ad L ℚ_[l] a *ᵥ P *ᵥ x := by
      rw [mulVec_mulVec, (w682313 _ (.refl _)).eq, ← mulVec_mulVec, show P *ᵥ P *ᵥ x = P *ᵥ x from m'.2]
    rw [← w240368 q (x := ad L ℚ_[l] a *ᵥ P *ᵥ x) ⟨w344644.1 w173738 _ m'.1, f⟩, ← w391818 q, w605519, mulVec_neg, dotProduct_neg, ← w519622,
      A.w458773.1 (not_not.1 (fun k => e ⟨_, m', k⟩) (w198786 q y)), zero_dotProduct])
  obtain ⟨Z, w617143, w020316, w209388⟩ : ∃ Z ∈ V ⊓ LinearMap.eqLocus P.mulVecLin .id, IsNilpotent (ad L ℚ_[l] Z) ∧ ‖Z‖ = 1 := by
    obtain ⟨j, -⟩ := Function.ne_iff.1 w253539
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖(ad L ℚ_[l] x *ᵥ z) i‖) ⟨j, mem_univ j⟩
    refine ⟨_, Submodule.smul_mem _ ((ad L ℚ_[l] x *ᵥ z) i)⁻¹ (q.2.2.2.2 x u z w), by rw [w758509]; exact w223984.smul _, ?_⟩
    rw [norm_smul, norm_inv, (norm_le_pi_norm _ i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (mem_univ j))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 w253539)
  have n1 := (w317951 (L := L) Z).trans w209388.le
  have w136914 : ∀ t : ℚ_[l], exp (-t • ad L ℚ_[l] Z) * exp (t • ad L ℚ_[l] Z) = 1 := fun t => by
    rw [neg_smul]; exact (w020316.smul t).exp_neg_mul_exp_self
  have w236842 : ∀ t : ℚ_[l], ‖t‖ ≤ l → ‖exp (t • ad L ℚ_[l] Z)‖ ≤ l ^ n := fun t e => by
    rw [w623490 w020316]; exact (w419407 w990714 e fun k => pow_mem (S := v142819 n l) n1 k).trans_eq (mul_one _)
  have w344057 : ∀ c : ℕ, ‖(c : ℚ_[l]) / l‖ ≤ l := fun c => by
    rw [norm_div, Padic.norm_p, div_inv_eq_mul]; exact mul_le_of_le_one_left l1.le (norm_natCast_le_one _ c)
  by_contra e
  replace e : ∀ c : ℕ, ‖exp (-((c : ℚ_[l]) / l) • ad L ℚ_[l] Z) * s * exp (((c : ℚ_[l]) / l) • ad L ℚ_[l] Z)‖ ≤ 1 := fun c => by_contra fun k =>
    e ⟨_, V.smul_mem ((c : ℚ_[l]) / l) w617143.1, by
      have b := w236842 _ ((norm_neg _).trans_le (w344057 c))
      rw [w758509]
      refine ⟨w020316.smul _, ?_⟩
      intro u
      rw [inv_eq_left_inv (w136914 _)]
      refine ⟨(w791763 (by positivity)).2 (w236842 _ (w344057 c)), (w791763 (by positivity)).2 b, (w791763 zero_le_one).2 ?_, fun k' => k ((w791763 zero_le_one).1 k')⟩
      have : g * u = (u + ∑ k ∈ range (n + 1), (((c : ℚ_[l]) / l) ^ k / k.factorial) • (ad L ℚ_[l] (g *ᵥ Z) ^ k - ad L ℚ_[l] Z ^ k)) * g := by
        simp only [u, w623490 w020316, smul_sub, sum_sub_distrib, add_sub_cancel, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
        exact sum_congr rfl fun k _ => congrArg _ (SemiconjBy.pow_right (w835748.1.2 Z) k)
      rw [mul_assoc, this, ← mul_assoc, mul_add, w136914]
      refine (w962180 ((w791763 zero_le_one).1 w835748.2.1) _).trans (w550453 (v142819 n l).one_mem ((norm_mul_le_of_le b (w419407 w990714 (w344057 c) fun k =>
        (w899077 ((w317951 _).trans ((w051035 ((w791763 zero_le_one).1 w835748.2.1) _).trans w209388.le)) n1 k).trans (le_trans ?_ w734003))).trans_eq ?_))
      · have := w645121 ((g - 1) * P) Z
        rw [w209388, mul_one, ← mulVec_mulVec, show P *ᵥ Z = Z from w617143.2, sub_mulVec, one_mulVec] at this
        rw [← w550753]
        exact (w317951 _).trans this
      · rw [← mul_assoc, ← pow_add, ← two_mul, mul_inv_cancel₀ (by positivity)]⟩
  obtain _ | n := n
  · exact w253539 (Subsingleton.elim _ _)
  have e1 : ‖ad L ℚ_[l] (s *ᵥ Z - Z)‖ < 1 := by
    rw [← mul_one (ad _ _ _), ← mul_nonsing_inv s ((isUnit_iff_isUnit_det s).1 w076561.1.1), ← mul_assoc, w550753, sub_mul, ← w076561.1.2]
    refine (w962180 ((w791763 zero_le_one).1 w076561.2.2) _).trans_lt ((w015743 one_pos).2 fun i j => ?_)
    have := w268944 (fun k m => (-(l : ℚ_[l])⁻¹) ^ k / (k.factorial : ℚ_[l]) * ((l : ℚ_[l])⁻¹ ^ m / (m.factorial : ℚ_[l]) *
      (ad L ℚ_[l] Z ^ k * s * ad L ℚ_[l] Z ^ m) i j)) ln fun c => by
        convert (w968726 zero_le_one).1 (e c) i j using 2
        simp only [w623490 w020316, sum_mul]
        simp only [mul_sum, smul_mul_assoc, mul_smul_comm, smul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
        rw [neg_pow, neg_pow (_ / _)]
        ring
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one, neg_mul, neg_add_eq_sub,
      ← mul_sub, norm_mul, norm_inv] at this
    exact ((inv_mul_le_one₀ w575353).1 this).trans_lt v385814
  obtain ⟨x₀, ⟨-, x1⟩, w838305⟩ := w398963 Z trivial
  rw [pow_zero, one_mul] at w838305
  replace w838305 := w838305.trans_lt (w292208 d fun y e => w195323 ((w110838 ((w317951 y).trans e) _).trans e1.le) (k := 1) (by
    rw [pow_one]; exact (w110838 ((w317951 y).trans e) _).trans_lt e1))
  have w862646 : ‖ad L ℚ_[l] x₀‖ ≤ 1 := (w317951 _).trans (sub_sub_cancel Z x₀ ▸ w312257 w209388.le w838305.le)
  have w023185 := w899077 n1 w862646 (n + 1 + 1)
  rw [w619901 w020316, zero_sub, norm_neg, ← w550753] at w023185
  obtain ⟨E, Q, w087246, w105579, -, w358612, -⟩ := w777366 t
  have w330657 := w292208 (x := x₀) d fun y e => by
    have w223984 := (w317951 (L := L) _).trans ((w051035 w087246 y).trans e)
    have c : Commute (ad L ℚ_[l] x₀) (ad L ℚ_[l] (E *ᵥ y)) := sub_eq_zero.1 (by
      rw [← w343292, w835860 (t.2.1 _ x1) x1 (by rw [mulVec_mulVec, w105579, zero_mulVec]), w611040])
    rw [← w891079, ← one_mulVec y, ← w358612, add_mulVec, add_dotProduct, ← mulVec_mulVec, w519622, A.w458773.1 x1, mulVec_zero, dotProduct_zero,
      neg_zero, add_zero, w891079]
    refine w195323 ((w110838 w223984 _).trans w862646) (k := n + 1 + 1) ?_
    rw [c.symm.mul_pow]
    exact (w110838 (pow_mem (S := v142819 _ l) w223984 _) _).trans_lt ((w023185.trans (w317951 _)).trans_lt w838305)
  exact ((norm_add_le_max (Z - x₀) x₀).trans_lt (max_lt w838305 w330657)).ne (by rw [sub_add_cancel, w209388])
end w581521.w248003.w300739
