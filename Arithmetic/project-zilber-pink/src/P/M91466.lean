import P.M73985
import P.M37331
import P.M81986
import P.M79382

set_option autoImplicit false
noncomputable section
namespace w399838.w059462.w936406
open Matrix Complex Metric w581521 w581521.L w581521.w926680 w581521.w817237
variable {n j : ℕ} {L : w148367 n} {x y b : w295602 n ℝ} {N : Seminorm ℝ (w295602 n ℝ)} (m : w536022 L y N) (h : y ∈ w715738 L)
include m h
theorem w392112 (k : b ∈ w283160 L y) {r : ℝ} (l : N (w353116 L y b - y) ≤ r) (l' : N b ≤ r) {u : w295602 n ℝ} (o : N u ≤ 1) :
    N ((w178655 L y * w178655 L (w353116 L y b)) *ᵥ u - u + (4 : ℝ) • ad L ℝ b *ᵥ u) ≤ 6 * r ^ 2 := by
  have w408590 : ∀ w, N (w178655 L y *ᵥ w) ≤ N w := fun w => w705969 (by rw [m.sq, m.sq, w128473, w128473, v594492 h, w198395])
  have e := eq_add_of_sub_eq (w792183 k)
  obtain ⟨d, hd⟩ : ∃ d, w353116 L y b = y + d := ⟨w353116 L y b - y, by simp⟩
  rw [hd, add_sub_cancel_left] at e l
  have w575353 := (apply_nonneg N d).trans l
  have e0 : N (ad L ℝ b *ᵥ d) ≤ r ^ 2 := (m.w059037 b d).trans ((mul_le_mul l' l (apply_nonneg N d) w575353).trans_eq (sq r).symm)
  generalize ad L ℝ b *ᵥ d = f at e e0
  have h0 : ∀ w, ad L ℝ d *ᵥ w = (2 : ℝ) • (ad L ℝ b *ᵥ ad L ℝ y *ᵥ w - ad L ℝ y *ᵥ ad L ℝ b *ᵥ w) + ad L ℝ f *ᵥ w := fun w => by
    simp only [e, w512220, w758509, w343292, add_mulVec, smul_mulVec, sub_mulVec, mulVec_mulVec]
  have h1 := congrArg (ad L ℝ y *ᵥ ·) (h0 u)
  have h2 := h0 (ad L ℝ y *ᵥ u)
  have w464246 := congrArg (· *ᵥ u) (k.1.v034485 h)
  have e1 : w178655 L (y + d) *ᵥ u = w178655 L y *ᵥ u - (4 : ℝ) • w178655 L y *ᵥ ad L ℝ b *ᵥ u +
      (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ f *ᵥ u + ad L ℝ f *ᵥ ad L ℝ y *ᵥ u + ad L ℝ d *ᵥ ad L ℝ d *ᵥ u) := by
    simp only [w178655, w512220, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul,
      mulVec_sub] at w464246 h1 ⊢
    linear_combination (norm := module) (2 : ℝ) • h1 + (2 : ℝ) • h2 + (2 : ℝ) • w464246
  rw [hd, ← mulVec_mulVec, e1, mulVec_add, mulVec_sub, mulVec_smul, v594492 h, v594492 h, show ∀ a b c : w295602 n ℝ, a - b + c - a + b = c from
    fun a b c => by abel]
  refine (w408590 _).trans ?_
  have p : ∀ {v w : w295602 n ℝ} {s t : ℝ}, N v ≤ s → N w ≤ t → N (ad L ℝ v *ᵥ w) ≤ s * t := fun a c =>
    (m.w059037 _ _).trans (mul_le_mul a c (apply_nonneg _ _) ((apply_nonneg _ _).trans a))
  rw [map_smul_eq_mul, Real.norm_two]
  linarith [(map_add_le_add N _ _).trans (add_le_add ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (p e0 o))
    (p e0 ((m.J u).trans o)))) (p l (p l o)))]
theorem w059609 (hx : x ∈ w715738 L) (l : N (x - y) ≤ 1) : ((16 : ℝ) • w814766 L y - w814766 L x).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (((w396750 h).smul (by norm_num : (0 : ℝ) < 16)).1.sub (w396750 hx).1) fun z => by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg, star_trivial, ← m.sq]
    exact (m.v387518 x z).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ (2 : ℝ)) 4).trans
      (by norm_num)) (sq_nonneg _))
theorem w044627 (w430843 : w680175) (hx : x ∈ w715738 L) (l : N (x - y) ≤ 1) {B : Matrix (Fin n) (Fin j) ℝ} (r : B.rank = j) {δ : ℝ} {u : w295602 j ℝ}
    (o : N (B *ᵥ u) ≤ 1) (d0 : 0 ≤ δ) (k : ∀ z, 16 ^ 2 * δ ≤ N ((w178655 L y * w178655 L x) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) :
    (1 + δ) * w113447 (w814766 L y) B ^ 2 ≤ w113447 (w814766 L x) B * w113447 (w814766 L (w178655 L y *ᵥ x)) B := by
  have i : (w178655 L y * w178655 L x)⁻¹ = w178655 L x * w178655 L y := inv_eq_right_inv (by
    rw [mul_assoc, ← mul_assoc (w178655 L x), w310680 hx.1, one_mul, w310680 h.1])
  have a : w814766 L y * (w178655 L y * w178655 L x) = w814766 L x := by rw [w814766, w814766, neg_mul, mul_assoc, ← mul_assoc (w178655 L y), w310680 h.1, one_mul]
  have a' : w814766 L y * (w178655 L x * w178655 L y) = w814766 L (w178655 L y *ᵥ x) := by
    rw [w814766, w814766, (w582246 h.1).w178655 (w310680 h.1), neg_mul, mul_assoc, mul_assoc]
  have := w430843 n j (w814766 L y) (w178655 L y * w178655 L x) B 16 δ u (w396750 h) (a ▸ w396750 hx) r (by norm_num) (a ▸ w059609 m h hx l)
    ((m.sq _).ge.trans (pow_le_one₀ (apply_nonneg _ _) o)) d0 fun z => (k z).trans_eq (m.sq _)
  rwa [i, a, a'] at this
omit m h
theorem w641148 {R : ℝ} (l : 8192 ≤ R) : R ^ 100 ≤ X 2 R := by
  have a := Real.quadratic_le_exp_of_nonneg (x := R) (by linarith)
  refine (pow_le_pow_left₀ (by linarith) (by nlinarith : R ≤ Real.exp R) 100).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by push_cast; nlinarith)

theorem w219048 : w771553 := fun _ w430843 D t P R c d β χ w597550 hI id ir w229224 w214359 ch => by
  have h := D.mem
  obtain ⟨N, m⟩ := w094086 h
  have e : ∀ v, w770535 D D.y₀ v = N v ^ 2 := fun v => (m.sq v).symm
  have w406518 : (8192 : ℝ) ≤ R := by exact_mod_cast w597550.1
  replace w229224 : (c : ℝ) ≤ R := Nat.cast_le.2 w229224
  replace w214359 : (d : ℝ) ≤ R := Nat.cast_le.2 w214359
  have nR : (D.n : ℝ) ≤ R := Nat.cast_le.2 w597550.2.1
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  generalize (R : ℝ) = ϱ at ir w406518 w229224 w214359 nR
  have w774495 := w641148 w406518
  obtain ⟨r, w575353, hr⟩ : ∃ r : ℝ, 0 < r ∧ ϱ ^ 3 * r = 1 := ⟨(ϱ ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have r1 : 8192 * (ϱ * (ϱ * r)) ≤ 1 := by nlinarith [mul_pos (show 0 < ϱ * ϱ by positivity) w575353]
  have r2 : 8192 * (ϱ * r) ≤ ϱ * (ϱ * r) := mul_le_mul_of_nonneg_right w406518 (by positivity)
  have w080042 : 8192 * r ≤ ϱ * r := mul_le_mul_of_nonneg_right w406518 w575353.le
  have w460362 : ∀ i, r ^ i ≤ 1 := fun i => pow_le_one₀ w575353.le (by linarith)
  let ρ : (Fin d → ℂ) →ₗ[ℝ] w295602 D.n ℝ := reLm.compLeft _ ∘ₗ β.toLinearMap.restrictScalars ℝ
  have hb : ∀ a ∈ ball 0 1, ρ a ∈ w283160 D.L D.y₀ ∧ χ a = w353116 D.L D.y₀ (ρ a) ∧ N (χ a - D.y₀) ≤ ‖a‖ ∧ ‖a‖ ≤ ϱ * N (ρ a) := fun a o => by
    obtain ⟨b, k, f⟩ := (w062206 h).1.le (ch.pt a o).1.1
    have t := (ch.pt a o).2.1
    rw [← f, w258724 h k] at t
    obtain rfl : ρ a = b := (congrArg (fun v i => re (v i)) t.symm).trans (w497102 _ b)
    obtain ⟨u, w⟩ := (ch.pt 0 (mem_ball_self one_pos)).2.2 a o
    rw [ch.w069986.1, v974390, e, zero_sub, norm_neg] at u w
    have w' := w705969 w
    refine ⟨k, f.symm, w', w705969 (u.trans ?_)⟩
    have a1 := map_add_le_add N ((2 : ℝ) • ad D.L ℝ (ρ a) *ᵥ D.y₀) (ad D.L ℝ (ρ a) *ᵥ (w353116 D.L D.y₀ (ρ a) - D.y₀))
    rw [← eq_add_of_sub_eq (w792183 k), map_smul_eq_mul, Real.norm_two, (m.pp _ k.1).1, f] at a1
    have a2 := (m.w059037 (ρ a) _).trans (mul_le_of_le_one_right (apply_nonneg _ _) (w'.trans (mem_ball_zero_iff.1 o).le))
    have a3 := mul_le_mul w229224 (pow_le_pow_left₀ (apply_nonneg _ _) (show N (χ a - D.y₀) ≤ 3 * N (ρ a) by linarith) 2) (sq_nonneg _)
      (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ ϱ * (ϱ - 9) by nlinarith) (sq_nonneg (N (ρ a)))]
  have hn : ∀ a, ‖a‖ ≤ ϱ * N (ρ a) := fun a => by
    rcases (norm_nonneg a).eq_or_lt with z | z
    · rw [← z]; positivity
    have i : 0 < (2 * ‖a‖)⁻¹ := by positivity
    have := (hb ((2 * ‖a‖)⁻¹ • a) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg i.le, inv_mul_lt_iff₀ (by positivity)]; linarith)).2.2.2
    rw [map_smul, map_smul_eq_mul, norm_smul, Real.norm_of_nonneg i.le, mul_left_comm] at this
    exact le_of_mul_le_mul_left this i
  have q0 : 0 < 2 * (4 * (d : ℝ) + 1) := by positivity
  have w087246 : 1 ≤ 2 * (4 * (d : ℝ) + 1) := by linarith
  have w105579 : (r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2 ≤ (r ^ 6) ^ 3 / (2 * (4 * d + 1)) :=
    div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by positivity) (w460362 6) (by norm_num)) q0 (by nlinarith)
  have w358612 : (r ^ 6) ^ 3 / (2 * (4 * d + 1)) ≤ 1 := (div_le_one q0).2 ((pow_le_one₀ (by positivity) (w460362 6)).trans w087246)
  have w862949 : 1 ≤ X 2 ϱ * ((r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right w774495 (by positivity))
    rw [← mul_div_assoc, one_le_div (by positivity), show ϱ ^ 100 * (r ^ 6) ^ 4 = (ϱ ^ 14) ^ 2 * (ϱ ^ 3 * r) ^ 24 by ring, hr, one_pow,
      mul_one]
    exact pow_le_pow_left₀ q0.le (le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 14))) 2
  refine ⟨r, _, _, w575353, by linarith, w862949.trans (mul_le_mul_of_nonneg_left w105579 (le_trans (by positivity) w774495)), w358612, w862949, w105579.trans w358612,
    fun ζ hζ j B rk iso ⟨A, hA⟩ ne => ?_⟩
  have nm : ∀ (i : Fin d) (k : ℕ), ‖(Pi.single i (I ^ k * ζ) : Fin d → ℂ)‖ = r := fun i k => by
    rw [Pi.norm_single, norm_mul, norm_pow, norm_I, hζ, one_pow, one_mul]
  have ms : ∀ (i : Fin d) (k : ℕ), Pi.single i (I ^ k * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun i k => by
    rw [mem_ball_zero_iff, nm]; linarith
  have w322294 := fun a o => w915505 (ch.pt a o).1.1
  have w586492 : 0 < w113447 (w814766 D.L D.y₀) B := (E.w181371 (w396750 h) rk).det_pos
  have gp : ∀ a ∈ ball 0 1, 0 < w113447 (w814766 D.L (χ a)) B / w113447 (w814766 D.L D.y₀) B := fun a o =>
    div_pos (E.w181371 (w396750 (w322294 a o)) rk).det_pos w586492
  have l1 : ∀ a ∈ ball 0 1, N (χ a - D.y₀) ≤ 1 := fun a o => (hb a o).2.2.1.trans (mem_ball_zero_iff.1 o).le
  have w571971 : ∀ a ∈ ball (0 : Fin d → ℂ) 1, -a ∈ ball 0 1 := fun a o => by simpa using o
  let ℓ := fun a => Real.log (w113447 (w814766 D.L (χ a)) B / w113447 (w814766 D.L D.y₀) B)
  have pr : ∀ a ∈ ball 0 1, ∀ (δ : ℝ) u, N (B *ᵥ u) ≤ 1 → 0 ≤ δ →
      (∀ z, 16 ^ 2 * δ ≤ N ((w178655 D.L D.y₀ * w178655 D.L (χ a)) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) → Real.log (1 + δ) ≤ ℓ a + ℓ (-a) :=
    fun a o δ u u1 δ0 k => by
      rw [show ℓ a + ℓ (-a) = _ from (Real.log_mul (gp a o).ne' (gp _ (w571971 a o)).ne').symm, div_mul_div_comm, ← sq, ch.w224517 a o]
      exact Real.log_le_log (by linarith) ((le_div_iff₀ (by positivity)).2 (w044627 m h w430843 (w322294 a o) (l1 a o) rk u1 δ0 k))
  have p0 : ∀ a ∈ ball 0 1, 0 ≤ ℓ a + ℓ (-a) := fun a o => by simpa using pr a o 0 0 (by simp) le_rfl fun z => by simp
  have up : ∀ a ∈ ball 0 1, ℓ a ≤ 16 * ϱ := fun a o => by
    refine (Real.log_le_log (gp a o) ((div_le_iff₀ w586492).2 (w670975 (w396750 (w322294 a o)) (w059609 m h (w322294 a o) (l1 a o)) B (w617245 B rk)))).trans ?_
    rw [Real.log_pow, mul_comm]
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)])
      ((Nat.cast_le.2 (rk.ge.trans (rank_le_height B))).trans nR) (by positivity) (by norm_num)
  have s2 : ∀ p : Fin d × Fin 4, r ^ 6 * |ℓ (Pi.single p.1 (I ^ p.2.1 * ζ))| ≤ 1 := fun p => by
    have a := ms p.1 p.2
    have : r ^ 6 ≤ r := by rw [pow_succ]; exact mul_le_of_le_one_left w575353.le (w460362 5)
    linarith [mul_le_mul this (abs_le.2 ⟨by linarith [p0 _ a, up _ (w571971 _ a)], up _ a⟩) (abs_nonneg _) w575353.le]
  have s1 : r ^ 6 ≤ ∑ p : Fin d × Fin 4, ℓ (Pi.single p.1 (I ^ p.2.1 * ζ)) := not_lt.1 fun lt => by
    have e2 : ∀ (i : Fin d) (k : ℕ), (Pi.single i (I ^ (k + 2) * ζ) : Fin d → ℂ) = -Pi.single i (I ^ k * ζ) := fun i k => by
      rw [← Pi.single_neg, pow_add, I_sq, mul_neg_one, neg_mul]
    have w942729 : ∑ i, (ℓ (Pi.single i (I ^ 0 * ζ)) + ℓ (-Pi.single i (I ^ 0 * ζ)) + (ℓ (Pi.single i (I ^ 1 * ζ)) +
        ℓ (-Pi.single i (I ^ 1 * ζ)))) < r ^ 6 := lt_of_eq_of_lt (by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_four, ← e2, ← e2, add_add_add_comm, ← add_assoc]; rfl) lt
    obtain ⟨v, mv, f, v1, _, ⟨w, rfl⟩, x1, w278090⟩ := ir (LinearMap.range (P * B).mulVecLin)
      (fun z => ne (mulVec_injective (funext fun u => (z.le ⟨u, rfl⟩).trans (zero_mulVec u).symm))) (by
        rintro _ ⟨u, rfl⟩
        rw [mulVecLin_apply]
        exact ⟨by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1], by rw [hA, ← mulVec_mulVec, w528884, iso, zero_mulVec, dotProduct_zero]⟩)
    have w857491 : P *ᵥ (P * B) *ᵥ w = (P * B) *ᵥ w := by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1]
    replace w278090 := fun z => w278090 _ ⟨z, rfl⟩
    simp only [mulVecLin_apply] at x1 w278090
    obtain ⟨u, hu⟩ : ∃ u, (P * B) *ᵥ w = B *ᵥ u := ⟨A *ᵥ w, by rw [hA, mulVec_mulVec]⟩
    rw [hu] at x1 w278090 w857491
    rw [e] at x1 v1
    replace x1 : N (B *ᵥ u) ≤ 1 := w705969 (x1.trans_eq (one_pow 2).symm)
    replace v1 : N v ≤ 1 := w705969 (v1.trans_eq (one_pow 2).symm)
    let w625294 := fun a (ε : ℝ) => ∃ z, N (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z) ≤ ε
    have w407332 : ∀ a a' ε ε', w625294 a ε → w625294 a' ε' → w625294 (a + a') (ε + ε') := fun a a' ε ε' ⟨z, k⟩ ⟨z', k'⟩ => ⟨z + z', by
      rw [map_add, w512220, add_mulVec, mulVec_add, add_sub_add_comm]
      exact (map_add_le_add N _ _).trans (add_le_add k k')⟩
    have one : ∀ i k (s : ℝ), |s| * r ≤ ϱ → ℓ (Pi.single i (I ^ k * ζ)) + ℓ (-Pi.single i (I ^ k * ζ)) < r ^ 6 →
        w625294 (s • Pi.single i (I ^ k * ζ)) (2 * (ϱ * r)) := fun i k s hs lo => by
      obtain ⟨w456038, w475049, w303567, -⟩ := hb _ (ms i k)
      have w553964 : r ^ 6 ≤ Real.log (1 + r ^ 5) := le_trans (by
        rw [le_div_iff₀ (by positivity), pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left (show r * (r ^ 5 + 2) ≤ 2 by nlinarith [w460362 5]) (pow_pos w575353 5).le])
        (Real.le_log_one_add_of_nonneg (pow_pos w575353 5).le)
      obtain ⟨z, hz⟩ := not_forall.1 (mt (pr _ (ms i k) _ u x1 (pow_pos w575353 5).le) (lo.trans_le w553964).not_ge)
      replace hz := w705969 (b := r ^ 2) ((not_le.1 hz).le.trans (by nlinarith [pow_pos w575353 4]))
      rw [nm, w475049] at w303567
      have a := w392112 m h w456038 w303567 ((m.w236842 h w456038).2.trans w303567) x1
      rw [w475049] at hz
      have a' := (map_sub_le_add N _ _).trans (add_le_add a hz)
      refine ⟨(s / 4) • (u - z), le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left a' (show 0 ≤ |s| / 4 by positivity)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hs w575353.le]))⟩
      rw [show |s| / 4 = ‖s / 4‖ by simp, ← map_smul_eq_mul, map_smul, w758509, smul_mulVec, mulVec_smul, mulVec_sub]
      congr 1
      module
    obtain ⟨a, w986238⟩ := (ch.w370625 (Lie.w596062 D.L D.y₀ v)).2 ⟨w347431 (w916007 ((w925571 h).1 mv)), by
      rw [Lie.w596062, mulVec_add, mulVec_smul, ← w801708, ← w801708, f, Lie.w059037, w954675.w059037 hI.1.1.2, f, hI.2.2.1]⟩
    obtain rfl : ρ a = v := (congrArg (fun v i => re (v i)) w986238).trans (w497102 _ v)
    have al : ∀ s : Finset (Fin d), w625294 (∑ i ∈ s, Pi.single i (a i)) (∑ i ∈ s, (2 * (ϱ * r) + 2 * (ϱ * r))) := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp [w611040]⟩
      | insert i s k ih =>
        rw [Finset.sum_insert k, Finset.sum_insert k]
        refine w407332 _ _ _ _ ?_ ih
        have s := (Finset.single_le_sum (fun i _ => add_nonneg (p0 _ (ms i 0)) (p0 _ (ms i 1))) (Finset.mem_univ i)).trans_lt w942729
        have z0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ.trans_ne w575353.ne')
        have b : ‖a i / ζ‖ * r ≤ ϱ := by
          rw [norm_div, hζ, div_mul_cancel₀ _ w575353.ne']
          exact (norm_le_pi_norm a i).trans ((hn a).trans (mul_le_of_le_one_right (by linarith) v1))
        rw [show a i = (a i / ζ).re • (I ^ 0 * ζ) + (a i / ζ).im • (I ^ 1 * ζ) by
          rw [real_smul, real_smul, pow_zero, pow_one, one_mul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ z0],
          Pi.single_add, Pi.single_smul', Pi.single_smul']
        exact w407332 _ _ _ _ (one i 0 _ ((mul_le_mul_of_nonneg_right (abs_re_le_norm _) w575353.le).trans b) (by linarith [p0 _ (ms i 1)]))
          (one i 1 _ ((mul_le_mul_of_nonneg_right (abs_im_le_norm _) w575353.le).trans b) (by linarith [p0 _ (ms i 0)]))
    obtain ⟨z, hz⟩ := al Finset.univ
    rw [Finset.univ_sum_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    have k := w569026.w448063.w630627 hI.2.2.2 (fun x => (id.2.2 x).symm) id.2.1 (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z)
    rw [mulVec_sub, mulVec_mulVec _ P, id.2.2, ← mulVec_mulVec, w857491, mulVec_mulVec z] at k
    have k' := (w278090 z).trans (mul_le_mul_of_nonneg_left (k.trans ((e _).trans_le (pow_le_pow_left₀ (apply_nonneg _ _)
      (hz.trans (mul_le_mul_of_nonneg_right w214359 (by positivity))) 2))) (by linarith))
    have : ϱ * (ϱ * (2 * (ϱ * r) + 2 * (ϱ * r))) ^ 2 = 16 * (ϱ * (ϱ * r)) * (ϱ ^ 3 * r) := by ring
    rw [this, hr] at k'
    linarith
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at s1; linarith [pow_pos w575353 6]), le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (E.v952775 (pow_pos w575353 6) (w460362 6) (by simp [mul_comm]) s1 s2) (Real.rpow_nonneg w586492.le _))⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have u := gp _ (ms p.1 p.2)
  exact (congrArg (· ^ _) (div_mul_cancel₀ _ w586492.ne').symm).trans ((Real.mul_rpow u.le w586492.le).trans
    (congrArg (· * _) (Real.rpow_def_of_pos u _)))

end w399838.w059462.w936406
