import P.M59200
import P.M50919
import P.M58495

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : w312489 g}

private theorem w690931 (b : v892385 (Fin g) M) : ‖w855666 b‖ = 1 := by
  rw [w855666, w563256, w726714]

private theorem w023910 (b : w340506 (Fin g)) (l : Fin g → ℤ) :
    ‖w244397 (2 * (w356441 b l ⬝ᵥ P.2)) * term P.1 b l‖ =
    Real.exp (-(Real.pi * w090440 P fun i => l i + b.1 i)) := by
  rw [norm_mul, w778902, w647813, ← Real.exp_add, w090440, w463381]
  simp [w356441, dotProduct, im_sum, mul_add, add_comm]

private theorem w148569 (e : Bool) (x : Fin g → ℝ) (t : w414299 g) :
    ‖w485562 e (w903786 x) t‖ ≤ Real.exp (2 * ∑ i, |x i|) := by
  have h0 : 0 ≤ ∑ i, |x i| := by positivity
  have h1 : 1 ≤ Real.exp (∑ i, |x i|) := Real.one_le_exp h0
  have h2 (j) : ‖w903786 x j‖ ≤ Real.exp (∑ i, |x i|) := w751397 (some j) x
  rw [two_mul, Real.exp_add]
  rcases t with (e' | j) | p
  · simp only [w485562]
    split_ifs
    · simpa using one_le_mul_of_one_le_of_one_le h1 h1
    · rw [norm_zero]
      positivity
  · simp only [w485562]
    split_ifs
    · exact (h2 j).trans (le_mul_of_one_le_right (by positivity) h1)
    · rw [norm_zero]
      positivity
  · exact (norm_mul_le _ _).trans (mul_le_mul (h2 _) (h2 _) (norm_nonneg _) (by positivity))

private theorem w619606.w814716 {R : ℕ} (hM : M ≠ 0) (hR : R ≠ 0) (h : w619606 M R P)
    (e : Bool)
    (b : v892385 (Fin g) M) (t : w414299 g) :
    ‖w393588 e P.1 P.2 (w680086 b) t‖ ≤ Real.exp ((g + 4) * R) * 4 ^ g := by
  obtain ⟨h1, h2⟩ := w631403 (w680086 b).1
  rw [Fintype.card_fin] at h2
  refine (tsum_of_norm_bounded (h1.hasSum.mul_left (Real.exp ((g + 4) * R))) fun l => ?_).trans (by
    gcongr)
  have w575353 : (0 : ℝ) < R := by positivity
  have k := h.le fun i => M * l i + (b.1 i : ℕ)
  have e1 (i) : ((M * l i + (b.1 i : ℕ) : ℤ) : ℝ) / M = l i + (w680086 b).1 i := by
    simp only [w680086]
    push_cast
    field_simp
  have e2 : w356441 (w680086 b) l = w903786 fun i =>
    l i + (w680086 b).1 i := by
    funext i
    simp [w356441, w903786]
  rw [norm_mul, w023910, e2]
  refine (mul_le_mul_of_nonneg_right (w148569 e _ t) (by positivity)).trans ?_
  simp only [e1] at k
  simp only [add_comm ((w680086 b).1 _)]
  have h3 : 3 * ∑ i, |l i + (w680086 b).1 i| ≤ 3 * ((∑ i,
    (l i + (w680086 b).1 i) ^ 2) / R) + g * R := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, show (g : ℝ) * R = ∑ _ : Fin g, (R : ℝ) by
      simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ w575353]
    nlinarith [sq_nonneg (2 * |l i + (w680086 b).1 i| - R)]
  have h4 : 0 ≤ (∑ i, (l i + (w680086 b).1 i) ^ 2) / R := by positivity
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left k Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le h4,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le w575353.le]

theorem w956373 (g : ℕ) (hM : M ≠ 0) {R : ℕ} (hR : R ≠ 0) :
    ∀ P : w312489 g, w021954 P.1 →
    w619606 M R P → ∀ r t, ‖w899672 M P r t‖ ≤ (3 ^ ((g + 4) * R) * 4 ^ g : ℕ) := by
  refine fun P hP h r t => le_trans (b := Real.exp ((g + 4) * R) * 4 ^ g) ?_ ?_
  swap
  · rw [show ((g + 4) * R : ℝ) = ((g + 4) * R : ℕ) by push_cast; ring, ← Real.exp_one_pow]
    push_cast
    gcongr
    exact Real.exp_one_lt_three.le
  cases r with
  | inl b =>
    rw [w071254 hP, Pi.smul_apply, norm_smul, w690931, one_mul]
    refine w619606.w814716 (P := (P.1, 0)) hM hR ⟨h.w258963, fun l => ?_⟩ _ _ _
    have := h.w258963 fun i => l i / M
    simp only [w090440, w463381, Pi.zero_apply, zero_im, mul_zero, Finset.sum_const_zero,
      add_zero, sq]
    rw [one_div_mul_eq_div] at this
    exact (sub_le_self _ R.cast_nonneg).trans this
  | inr b =>
    rw [w177509 hP, Pi.smul_apply, norm_smul, w690931, one_mul]
    exact h.w814716 hM hR _ _ _

private theorem w177736 (h : w021954 Ω) (a c : w340506 (Fin g))
    (j : Option (Fin g)) : w244397 (w040172 c a) * w767398 Ω (a + c) j =
    w244397 (w903786 a.1 ⬝ᵥ w635763 Ω a) * (j.elim 0 (fun i =>
      w393588 true Ω (w635763 Ω a) c (.inl (.inr i))) +
      j.elim 1 (w903786 a.1) * w393588 true Ω (w635763 Ω a) c (.inl (.inl true))) := by
  have hs t := (w615349 h.2 true (w635763 Ω a) c t).of_norm
  rw [w754681, ← tsum_mul_left]
  simp only [mul_left_comm (w244397 (w040172 c a)), w891065 h.1,
    mul_left_comm _ (w244397 (w903786 a.1 ⬝ᵥ w635763 Ω a)), tsum_mul_left]
  congr 1
  cases j with
  | none => simp [w393588, w485562]
  | some i =>
    simp only [Option.elim_some, w393588]
    rw [← tsum_mul_left, ← (hs _).tsum_add ((hs _).mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [w485562, w356441, w903786, Prod.fst_add, Pi.add_apply, ofReal_add,
      ite_true]
    ring

private theorem w543953 (h : w021954 P.1) (b : v892385 (Fin g) M) :
    w304546 M P.1 P.2 b = w855666 b * w393588 true P.1 P.2 (w680086 b)
      (.inl (.inl true)) :=
  congrFun (w177509 h b) (.inl (.inl true))

private theorem w773655 (h : Ω.IsSymm) (a : w340506 (Fin g)) (x : Fin g → ℝ) :
    (w463381 Ω fun i => a.1 i + x i) = w463381 Ω a.1 + w090440 (Ω, w635763 Ω a) x := by
  have e (i) : (w635763 Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    simp [w635763, w903786, mulVec, dotProduct, im_sum]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  change w463381 Ω (a.1 + x) = _
  simp only [w090440, w463381, e, mulVec_add, add_dotProduct, dotProduct_add, s]
  rw [two_mul, ← dotProduct]
  ring

private theorem w757441.w774198 (h : w757441 M P) (hM : w493923 g ≤ M)
    (n : Fin g → ℤ) :
    (2 * g + 2) * ∑ i, |(n i : ℝ)| ≤ w090440 P fun i => M * n i := by
  have f1 : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have m : 16 * ((g + 2) * (g + 1).factorial : ℝ) ≤ M := by
    have : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
    exact_mod_cast (Nat.mul_le_mul_right _ this).trans hM
  have w586492 : (0 : ℝ) ≤ g := g.cast_nonneg
  have w066881 : (2 : ℝ) ≤ M := by nlinarith
  have k := h.nonneg n
  have e (c : ℝ) : (w090440 P fun i => c * n i) =
      c ^ 2 * w463381 P.1 (fun i => n i) + 2 * (c * ∑ i, n i * (P.2 i).im) := by
    change w090440 P (c • fun i => (n i : ℝ)) = _
    simp only [w090440, w463381, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Pi.smul_apply, mul_assoc,
      ← Finset.mul_sum, sq]
  simp only [div_eq_inv_mul, e] at k ⊢
  have a := h.reduced.v834982 fun i => n i
  have b : ∑ i, |(n i : ℝ)| ≤ ∑ i, (n i : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
    exact_mod_cast (Int.le_self_sq _).trans (sq_abs _).le
  have s : 0 ≤ ∑ i, |(n i : ℝ)| := by positivity
  push_cast at a
  generalize w463381 P.1 (fun i => n i) = y at k a ⊢
  have w253539 : 0 ≤ y := nonneg_of_mul_nonneg_right (s.trans (b.trans a)) (by positivity)
  have w475049 := mul_nonneg (sq_nonneg (M : ℝ)) k
  rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by
    positivity), one_pow, one_mul, mul_left_comm, sq,
    mul_assoc, mul_inv_cancel_left₀ (by positivity)] at w475049
  have w303567 := mul_le_mul_of_nonneg_left (b.trans a) (show (0 : ℝ) ≤ 2 * g + 2 by positivity)
  have w824431 : (2 * g + 2) * (2 * (g + 1).factorial) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right w824431 w253539]

theorem w757441.w801792 (h : w757441 M P) (hM : w493923 g ≤ M) :
    ∃ b, 1 / 2 ≤ ‖w304546 M P.1 P.2 b‖ := by
  obtain ⟨Ω, z⟩ := P
  have w976298 : w021954 Ω := h.reduced.w499241
  have w646646 : M ≠ 0 := ((show 0 < w493923 g by unfold w493923; positivity).trans_le hM).ne'
  obtain ⟨E, hE⟩ := w976298.w643088
  obtain ⟨a, rfl⟩ : ∃ a, w635763 Ω a = z := hE ▸ E.surjective z
  have := NeZero.mk w646646
  obtain ⟨b, hb⟩ :=
    Finite.exists_max fun b : v892385 (Fin g) M => ‖w304546 M Ω (w635763 Ω a) b‖
  refine ⟨b, ?_⟩
  obtain ⟨u, u1, hu⟩ := w484776 w646646 a 0
  have one : w668776 fun _ : Fin g → ℝ => 1 := w751397 none
  have e := hu Ω _ _ h.reduced.v834982 one
  have hs := h.reduced.v834982.v406039 one w646646 a.2 a.1
  simp only [w233411, Pi.zero_apply, Int.cast_zero, zero_div, add_zero, one_mul] at e hs
  set G := Real.exp (-(Real.pi * w463381 Ω a.1)) with hG
  have w400965 : 0 < G := Real.exp_pos _
  have up (c : v892385 (Fin g) M) :
    ‖v902823 Ω (a + w680086 c) fun _ =>
    1‖ = G * ‖w304546 M Ω (w635763 Ω a) c‖ := by
    have k := congrArg norm (w177736 w976298 a (w680086 c) none)
    rw [w216483, norm_mul, w726714, one_mul] at k
    rw [w543953 (P := (Ω, w635763 Ω a)) w976298, norm_mul, w690931, one_mul]
    refine k.trans ?_
    simp [w647813, hG, w635763, w463381, w903786, dotProduct, mulVec, im_sum]
  have w780697 : ‖∑' n :
    Fin g → ℤ, w210963 Ω a.2 fun i =>
    a.1 i + M * n i‖ ≤ G * ‖w304546 M Ω (w635763 Ω a) b‖ := by
    rw [← e]
    refine (norm_sum_le_of_le _ fun c _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((up c).trans_le (mul_le_mul_of_nonneg_left (hb c) w400965.le)) (norm_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) u1
  obtain ⟨h1, h2⟩ := w631403 (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at h1 h2
  have w991243 := tsum_of_norm_bounded (h1.hasSum.mul_left (G * Real.exp (-(2 * g + 1))))
    (f := fun n => if n = 0 then 0 else w210963 Ω a.2 fun i => a.1 i + M * n i) fun n => by
      split_ifs with hn
      · rw [norm_zero]
        positivity
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      have w456038 : 1 ≤ ∑ i, |(n i : ℝ)| := le_trans (by exact_mod_cast Int.one_le_abs hi)
        (Finset.single_le_sum (fun j _ => abs_nonneg (n j : ℝ)) (Finset.mem_univ i))
      have w475049 := h.w774198 hM n
      have w303567 := mul_le_mul_of_nonneg_left w456038 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
      rw [w083103, w773655 w976298.1, hG, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
        (le_trans (by positivity) w475049)]
  have u4 : Real.exp (-(2 * g + 1)) * 4 ^ g ≤ 1 / 2 := by
    have k : (2 : ℝ) ^ (2 * g + 1) ≤ Real.exp 1 ^ (2 * g + 1) :=
      pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    rw [Real.exp_one_pow, pow_succ, pow_mul] at k
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    norm_num at k ⊢
    linarith
  rw [hs.tsum_eq_add_tsum_ite 0] at w780697
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at w780697
  have w801816 := (norm_le_add_norm_add _ _).trans (add_le_add w780697 (w991243.trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))))
  rw [w083103, ← hG, mul_assoc] at w801816
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left u4 w400965.le]) w400965

theorem v354052.w271547 (h : v354052 P.1) (hM : w493923 g ≤ M)
    (hQ : Q.1.IsSymm) {c d : ℂ}
    (hc : ∀ b, HasDerivAt (fun t : ℂ => w457676 M (P + t • Q) (.inl b))
      (c * w457676 M P (.inl b)) 0)
    (hd : ∀ b, HasDerivAt (fun t : ℂ => w457676 M (P + t • Q) (.inr b))
      (d * w457676 M P (.inr b)) 0) :
    Q = 0 := by
  obtain ⟨Ω, z⟩ := P
  obtain ⟨D, w⟩ := Q
  have w976298 : w021954 Ω := h.w499241
  have phase (b : v892385 (Fin g) M) : w855666 b ≠ 0 := w232323 _
  obtain rfl : D = 0 := h.w752385 hM hQ (c := c) fun b => by
    have k : HasDerivAt (fun t : ℂ => w667951 M (Ω + t • D) b) (c * w667951 M Ω b) 0 :=
      hc b
    simp only [fun t : ℂ => w360781 (w976298.1.add (hQ.smul t)) b,
      w360781 w976298.1] at k
    simpa only [mul_left_comm c, inv_mul_cancel_left₀ (phase b)] using k.const_mul (w855666 b)⁻¹
  obtain ⟨E, hE⟩ := w976298.w643088
  obtain ⟨a, rfl⟩ : ∃ a, w635763 Ω a = z := hE ▸ E.surjective z
  obtain ⟨J, w513829⟩ := h.w064698 hM a
  have hW : (v615937 Ω fun i => a + w680086 (J i)) ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero] at w513829
    exact w513829.not_gt (Real.exp_pos _)
  have zero := eq_zero_of_mulVec_eq_zero hW (v := fun j =>
    j.elim (-(d / (2 * Real.pi * I) + w903786 a.1 ⬝ᵥ w)) w)
    (funext fun i => mul_left_cancel₀ (w232323 (w040172 (w680086 (J i)) a))
      <| by
      have k := hd (J i)
      simp only [w457676, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero,
        add_zero] at k
      have e := k.unique (w950240 (P := (Ω, w635763 Ω a)) w976298 (J i) w)
      simp only [w543953 (P := (Ω, w635763 Ω a)) w976298,
        w177509 (P := (Ω, w635763 Ω a)) w976298, Pi.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ (w855666 (J i)),
          mul_right_inj' (phase _)] at e
      rw [mulVec, dotProduct, Finset.mul_sum]
      simp only [of_apply, ← mul_assoc, w177736 w976298]
      simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_option, Option.elim_none,
        Option.elim_some, add_mul,
        Finset.sum_add_distrib, mul_left_comm (w903786 a.1 _), Pi.zero_apply, mul_zero]
      refine mul_eq_zero_of_right _ ?_
      rw [dotProduct]
      field_simp
      linear_combination -e)
  exact Prod.ext rfl (funext fun j => congrFun zero (some j))

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : w312489 g}

theorem w971137.v122109 : w971137 1 (1 : Matrix (w414299 g) (w414299 g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem w971137.mul {c d : ℂ} {A B : Matrix (w414299 g) (w414299 g) ℂ}
    (hA : w971137 c A)
    (hB : w971137 d B) : w971137 (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, w512847⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, w512847, hZ']

private theorem w133725 (h : w021954 Ω) (e : Bool) (z : Fin g →
    ℂ) (b : w340506 (Fin g))
    (B : Matrix (w414299 g) (w414299 g) ℂ) (t : w414299 g) :
      (w393588 e Ω z b ᵥ* B) t =
      ∑' l, (w485562 e (w356441 b l) ᵥ* B) t *
        (w244397 (2 * (w356441 b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [w393588, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ =>
    (w615349 h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, w485562 e (w356441 b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem w402069 (h : w021954 Ω) (z : Fin g → ℂ) (a : w340506 (Fin g)) :
    ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    w971137 1 B ∧ ∀ b, w393588 false Ω 0 b = w393588 false Ω 0 b ᵥ* B ∧
      w393588 true Ω (z + w635763 Ω a) b = (d * w244397 (w040172 b a)) • w393588 true
        Ω z (a + b) ᵥ* B := by
  let α := w903786 a.1
  let B : Matrix (w414299 g) (w414299 g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, w485562 false x ᵥ* B = w485562 false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, w485562, one_apply]
  have h₂ : ∀ x, w485562 true (α + x) ᵥ* B = w485562 true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, w485562]
    · simp [B, vecMul, dotProduct, w485562, one_apply]
    · simp [B, vecMul, dotProduct, w485562, one_apply, mul_sub]
      ring
  refine ⟨w244397 (-(α ⬝ᵥ w635763 Ω a) - 2 * (α ⬝ᵥ z)), B, w232323 _, ⟨_, _, _, _, rfl, by
    simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [w133725 h, h₁, w393588]
  · rw [Pi.smul_apply, w133725 h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : w356441 (a + b) l = α + w356441 b l :=
      funext fun i => by simp [w356441, w903786, α]; ring
    have e₂ : w244397 (2 * (w356441 b l ⬝ᵥ (z + w635763 Ω a))) = w244397
      (-(α ⬝ᵥ w635763 Ω a) - 2 * (α ⬝ᵥ z)) *
        w244397 (2 * ((α + w356441 b l) ⬝ᵥ z)) * (w244397 (α ⬝ᵥ w635763 Ω a) * w244397
          (2 * (w356441 b l ⬝ᵥ w635763 Ω a))) := by
      simp only [← w928827, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(w485562 true (w356441 b l) t * w244397 (-(α ⬝ᵥ w635763 Ω a) - 2 *
      (α ⬝ᵥ z)) *
      w244397 (2 * ((α + w356441 b l) ⬝ᵥ z)))) * w891065 h.1 b a l

theorem v818345.w643928.w417150 {W : Matrix (Fin g) (Fin g) ℂ} {T : v818345 (Fin g)} {κ : ℂ}
    (h : T.w643928 Ω W κ) (w976298 : w021954 Ω) (hW : w021954 W) :
      ∃ B, w971137 κ B ∧ ∀ e c, w393588 e Ω 0 c =
      (κ * w244397 (w040172 (v422919 2 T.w755921) (T.map c))) • w393588 e W 0
        (T.map c + v422919 2 T.w755921) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, w512847, hq⟩ := w589939 A
  choose δ hδ using h.w499906 w976298 hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [w512847, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, w021954 U → ∀ b, ∑' l,
    term U b l = w498431 U b := fun hU b => by
    simp [← w766430 hU.1, w754681]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, w393588, w485562, w922061, null w976298, null hW, h.2.2 c,
        w360844, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, w393588, w485562]
    · simpa [vecMul, dotProduct, w393588, w485562, w922061,
        w754681] using h.w073331 w976298 hW hper c j
  · have s₁ := (w877232 hW.2 (T.map c + v422919 2 T.w755921) []).of_norm.mul_left
      (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : w574215 g) _ =>
      (w877232 hW.2 (T.map c + v422919 2 T.w755921) [q.1.1, q.1.2]).of_norm.mul_left
        (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by
          simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [w133725 hW]
    simp only [w393588, w485562, dotProduct_zero, mul_zero, w922061, one_mul, e₁,
      ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, w485562]

end w595962

end
