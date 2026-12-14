import P.M06423
import P.M47800
import P.M13252
import P.M58449
import P.M88707
import P.M90307
import P.M25368

set_option autoImplicit false
noncomputable section
namespace w581521.w817237
open Matrix Complex Finset w581521.L
open w926680 (w770535 v974390 w687699 w738794 w181703)
open w964983 (w595371)
open NormedSpace (exp)

section
variable {n : ℕ} {L : w148367 n} {y b : w295602 n ℝ} {N : Seminorm ℝ (w295602 n ℝ)}
variable (L) in
structure w536022 (y : w295602 n ℝ) (N : Seminorm ℝ (w295602 n ℝ)) : Prop where
  sq : ∀ v, N v ^ 2 = v ⬝ᵥ w814766 L y *ᵥ v
  cs : ∀ u v, |u ⬝ᵥ w814766 L y *ᵥ v| ≤ N u * N v
  z : ∀ v, N v ≤ 0 → v = 0
  w059037 : ∀ v w, N (ad L ℝ v *ᵥ w) ≤ N v * N w
  kl : ∀ u v, |u ⬝ᵥ w825663 L ℝ *ᵥ v| ≤ N u * N v
  J : ∀ w, N (ad L ℝ y *ᵥ w) ≤ N w
  pp : ∀ v, w728383 L y v → N (ad L ℝ v *ᵥ y) = N v ∧ N v ^ 2 = v ⬝ᵥ w825663 L ℝ *ᵥ v
  top : ∀ v, (∀ w, N (ad L ℝ v *ᵥ w) ≤ N w) → N v ^ 2 ≤ n
  w755921 : ∀ v w, w728383 L y v → w728383 L y w → 2 * N (ad L ℝ v *ᵥ w) ^ 2 ≤ N v ^ 2 * N w ^ 2
theorem w128473 (u v : w295602 n ℝ) : u ⬝ᵥ w814766 L y *ᵥ v = -(u ⬝ᵥ w825663 L ℝ *ᵥ w178655 L y *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec, w814766]
theorem w705969 {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (z : 0 ≤ b := by positivity) : a ≤ b := (abs_le_of_sq_le_sq' h z).2
theorem w422813 (h : y ∈ w715738 L) (v : w295602 n ℝ) : (ad L ℝ v)ᵀ * w814766 L y = w814766 L y * ad L ℝ (-(w178655 L y *ᵥ v)) := by
  rw [w814766, mul_neg, ← mul_assoc, w003932, w846479, neg_mul, neg_neg, neg_mul_neg, mul_assoc, mul_assoc, w582246 h.1, v594492 h]
theorem w094086 (h : y ∈ w715738 L) : ∃ N, w536022 L y N := by
  obtain ⟨N, n1, w570428, w074350⟩ := w111197 (w396750 h)
  have kl : ∀ u v, |u ⬝ᵥ w825663 L ℝ *ᵥ v| ≤ N u * N v := fun u v => by
    have := w570428 u (w178655 L y *ᵥ v)
    rwa [w128473, v594492 h, abs_neg, (pow_left_inj₀ (apply_nonneg N (w178655 L y *ᵥ v)) (apply_nonneg N v) two_ne_zero).1 (by
      rw [n1, n1, w128473, w128473, v594492 h, w198395])] at this
  have j : ∀ w, N (ad L ℝ y *ᵥ w) ^ 2 = -(w ⬝ᵥ w814766 L y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ w) := fun w => by
    rw [n1, v179057 (w422813 h y), w805931, w846479, neg_mulVec, mulVec_neg, dotProduct_neg]
  have w794211 : ∀ v, w728383 L y v → N v ^ 2 = v ⬝ᵥ w825663 L ℝ *ᵥ v := fun v p => by rw [n1, w128473, p, mulVec_neg, dotProduct_neg, neg_neg]
  refine ⟨N, n1, w570428, fun v l => by_contra fun o => ?_, fun v w => w705969 ?_, kl, fun w => w705969 ?_, fun v p => ⟨?_, w794211 v p⟩,
    fun v l => ?_, fun v w p q => ?_⟩
  · have : 0 < v ⬝ᵥ _ := (w396750 h).dotProduct_mulVec_pos o
    rw [← n1, le_antisymm l (apply_nonneg N v)] at this
    simp at this
  · have := (w074350 _ _ (w422813 h (-(w178655 L y *ᵥ v)))).1 w
    rwa [mulVec_neg, v594492 h, neg_neg, ← w891079, mulVec_neg, dotProduct_neg, ← w128473, ← n1, ← mul_pow] at this
  · have a := w128473 (L := L) (y := y) w (w178655 L y *ᵥ w)
    rw [v594492 h, w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← n1] at a
    linarith [j w, (abs_le.1 (kl w w)).2]
  · refine (pow_left_inj₀ (apply_nonneg N _) (apply_nonneg N v) two_ne_zero).1 ?_
    rw [w605519, map_neg_eq_map, j, w936305.1 p, mulVec_neg, dotProduct_neg, neg_neg, n1]
  · have := (w074350 _ _ (w422813 h v)).2 l
    rwa [← w891079, w198395, mulVec_neg, dotProduct_neg, ← w128473, ← n1] at this
  · have a := p.v034485 h
    have t := w310680 h.1
    have := (w074350 ((1 - w178655 L y) * ad L ℝ v) (ad L ℝ v * (1 - w178655 L y)) (by
      rw [transpose_mul, ← mul_assoc (w814766 L y), ← p.sym h, transpose_sub, transpose_one, w814766]
      linear_combination (norm := noncomm_ring) (ad L ℝ v)ᵀ * w220697 h * w178655 L y)).1 w
    rw [show ad L ℝ v * (1 - w178655 L y) * ((1 - w178655 L y) * ad L ℝ v) = ad L ℝ v * ad L ℝ v + ad L ℝ v * ad L ℝ v +
      (ad L ℝ v * (ad L ℝ v * w178655 L y) - ad L ℝ v * w178655 L y * ad L ℝ v) by
        linear_combination (norm := noncomm_ring) ad L ℝ v * t * ad L ℝ v - ad L ℝ v * a, trace_add, trace_add, trace_sub,
      trace_mul_comm _ (_ * w178655 L y), ← w891079, ← w794211 v p, ← mulVec_mulVec, sub_mulVec, one_mulVec, q, sub_neg_eq_add, ← two_smul ℝ,
      mulVec_smul, map_smul_eq_mul, Real.norm_two] at this
    linarith
theorem w536022.v387518 (m : w536022 L y N) (x v : w295602 n ℝ) : v ⬝ᵥ w814766 L x *ᵥ v ≤ (1 + N (x - y)) ^ 4 * N v ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by simp⟩
  have e : w178655 L (y + d) *ᵥ v = w178655 L y *ᵥ v + (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ d *ᵥ v + ad L ℝ d *ᵥ ad L ℝ y *ᵥ v +
      ad L ℝ d *ᵥ ad L ℝ d *ᵥ v) := by
    simp only [w178655, w512220, pow_two, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add]; module
  have d0 := apply_nonneg N d
  have v0 := apply_nonneg N v
  have a := (neg_le_abs _).trans ((m.kl v _).trans (mul_le_mul_of_nonneg_left ((map_add_le_add N _ _).trans (add_le_add
    ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (m.w059037 d v)) ((m.w059037 d _).trans (mul_le_mul_of_nonneg_left (m.J v) d0))))
    ((m.w059037 d _).trans (mul_le_mul_of_nonneg_left (m.w059037 d v) d0)))) v0))
  rw [add_sub_cancel_left, w128473, e, mulVec_add, dotProduct_add, neg_add, ← w128473, ← m.sq, mulVec_smul, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_nonneg (sq_nonneg (N v * N d)) (show 0 ≤ 4 + 4 * N d + N d ^ 2 by positivity)]
theorem w792183 (k : b ∈ w283160 L y) : w353116 L y b - y - ad L ℝ b *ᵥ (w353116 L y b - y) = (2 : ℝ) • ad L ℝ b *ᵥ y := by
  have := (w392670 (z := y) k).1 rfl
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
  rw [mulVec_sub]; linear_combination (norm := module) this
theorem w536022.w596062 (m : w536022 L y N) (h : y ∈ w715738 L) (p : w728383 L y b) :
    ‖star (Lie.w596062 L y b) ⬝ᵥ (w814766 L y).map ofReal *ᵥ Lie.w596062 L y b‖ = 2 * N b ^ 2 := by
  have e : ∀ u v, star (v337716 u) ⬝ᵥ (w814766 L y).map ofReal *ᵥ v337716 v = (u ⬝ᵥ w814766 L y *ᵥ v : ℝ) := fun u v => by
    rw [← w801708]; simp [v337716, dotProduct]
  have s : ∀ u v, u ⬝ᵥ w814766 L y *ᵥ v = v ⬝ᵥ w814766 L y *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, show (w814766 L y)ᵀ = _ from (w396750 h).1]
  have j : N (ad L ℝ y *ᵥ b) = N b := by rw [w605519, map_neg_eq_map, (m.pp b p).1]
  refine (congrArg norm ?_).trans (Complex.norm_of_nonneg (by positivity))
  simp only [Lie.w596062, Lie.w059037, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, e, s b (_ *ᵥ b), ← m.sq, j, smul_eq_mul, star_def, conj_I]
  push_cast
  linear_combination -(N b : ℂ) ^ 2 * I_mul_I
theorem w536022.v099498 (m : w536022 L y N) (h : y ∈ w715738 L) (k : b ∈ w283160 L y) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.w387038 L y b t c)
    (l : ∀ a, 1 - t a ^ 2 ≠ 0) : (∀ a, 2 ≤ N (c a) ^ 2) ∧ ∑ a, N (c a) ^ 2 ≤ n ∧ N (w353116 L y b - y) ^ 2 =
      ∑ a, 4 * (t a ^ 2 / (1 - t a ^ 2)) * (1 + 2 * (t a ^ 2 / (1 - t a ^ 2))) * N (c a) ^ 2 ∧
      (w353116 L y b - y) ⬝ᵥ w814766 L y *ᵥ y = ∑ a, 2 * (t a ^ 2 / (1 - t a ^ 2)) * N (c a) ^ 2 := by
  have p : ∀ a, w728383 L y (c a) := fun a => w763981.1 (f.pos a).2.2.1
  obtain ⟨u, hu⟩ : ∃ u : Fin s → w295602 n ℝ, ∀ a, ad L ℝ (c a) *ᵥ y = u a := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin s → w295602 n ℝ, ∀ a, ad L ℝ (c a) *ᵥ u a = w a := ⟨_, fun _ => rfl⟩
  have h3 : ∀ a, ad L ℝ (c a) *ᵥ w a = u a := fun a => by
    rw [← hw, ← hu, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f.pos a).2.2.2]
  have o : ∀ a a', a' ≠ a → ad L ℝ (c a') *ᵥ u a = 0 ∧ ad L ℝ (c a') *ᵥ w a = 0 := fun a a' d => by
    have : ad L ℝ (c a') *ᵥ u a = 0 := hu a ▸ (f.w358304 _ _ d).2
    exact ⟨this, by rw [← hw, v511422, this, show ad L ℝ (c a') *ᵥ c a = 0 from (f.w358304 _ _ d).1]; simp [w611040]⟩
  have A : ∀ v, ad L ℝ b *ᵥ v = ∑ a, t a • ad L ℝ (c a) *ᵥ v := fun v => by
    simp only [f.sum, w963047, sum_mulVec, w758509, smul_mulVec]
  have w509195 : ∀ a, ad L ℝ b *ᵥ u a = t a • w a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).1, smul_zero]) (by simp), hw]
  have w465421 : ∀ a, ad L ℝ b *ᵥ w a = t a • u a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).2, smul_zero]) (by simp), h3]
  have nu : ∀ a, u a ⬝ᵥ w814766 L y *ᵥ u a = N (c a) ^ 2 := fun a => by rw [← m.sq, ← hu, (m.pp _ (p a)).1]
  have w454046 : ∀ a v, w a ⬝ᵥ w814766 L y *ᵥ v = u a ⬝ᵥ w814766 L y *ᵥ ad L ℝ (c a) *ᵥ v := fun a v => by rw [← hw, v179057 ((p a).sym h)]
  have uy : ∀ a, u a ⬝ᵥ w814766 L y *ᵥ y = 0 := fun a => by
    have := w519622 (L := L) (c a) y y
    rw [hu, w198395 y] at this
    rw [w128473, w805931]; linarith
  have w961203 : ∀ a, w a ⬝ᵥ w814766 L y *ᵥ y = N (c a) ^ 2 := fun a => by rw [w454046, hu, nu]
  have d : w353116 L y b - y = ∑ a, (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) := sub_eq_of_eq_add' ((w392670 k).2 (by
    have : ∀ a, (1 - ad L ℝ b) *ᵥ (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) = (2 : ℝ) • t a • u a := fun a => by
      have := l a
      rw [mulVec_smul, sub_mulVec, one_mulVec, mulVec_add, mulVec_smul, w509195, w465421]
      match_scalars <;> field_simp <;> ring
    simp only [mulVec_add (1 - _) y, mulVec_sum, this, ← smul_sum]
    simp only [← hu, ← A, sub_mulVec, add_mulVec]; module)).symm
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · have := m.w755921 _ (u a) (p a) (by rw [← hu, w605519, ← mulVec_neg]; exact w383314 h _)
    rw [hw, m.sq (w a), w454046, h3, m.sq (u a), nu] at this
    exact le_of_mul_le_mul_right this (pow_pos (lt_of_not_ge fun z => (f.pos a).2.1 (m.z _ z)) 2)
  · have e : N (∑ a, w a) ^ 2 = ∑ a, N (c a) ^ 2 := by
      rw [m.sq, sum_dotProduct]
      exact sum_congr rfl fun a _ => by rw [w454046, mulVec_sum (ad _ _ _), sum_eq_single a (fun a' _ d => (o _ _ d.symm).2) (by simp), h3, nu]
    have := (le_abs_self _).trans (m.cs (∑ a, w a) y)
    simp only [sum_dotProduct, w961203] at this
    nlinarith [m.top y m.J, sq_nonneg (N (∑ a, w a) - N y)]
  · rw [m.sq]
    nth_rw 1 [d]
    rw [sum_dotProduct]
    refine sum_congr rfl fun a _ => ?_
    have e := congrArg (((1 + t a ^ 2) • u a + (2 * t a) • w a) ⬝ᵥ w814766 L y *ᵥ ·) (w792183 k)
    generalize w353116 L y b - y = d at e ⊢
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← v179057 (k.1.sym h), mulVec_add, w509195, w465421, add_dotProduct,
      smul_dotProduct, uy, w961203, smul_eq_mul] at e ⊢
    have := l a
    field_simp
    linear_combination 2 * t a * e
  · simp only [d, sum_dotProduct, smul_dotProduct, add_dotProduct, uy, w961203, smul_eq_mul]
    exact sum_congr rfl fun a _ => by ring
end

variable {D : w063846} {x y : w295602 D.n ℝ}
open w964983.P in
theorem w341874 {b : w295602 D.n ℝ} (h : b ∈ Lie.v142819 D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.w387038 D.L D.y₀ b t c)
    (q : ∀ i, 0 < 1 - t i ^ 2) : w964983.v376252 D (w353116 D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ w825663 D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := v761929 (D := D)
  have e := w885815 _ D.L _ D.mem b h s t c f B hB
  have a := w911733 hB (v201174 D (Lie.w100606 D.L (Lie.w596062 D.L D.y₀ b)) * Lie.w100606 D.L (Lie.w596062 D.L D.y₀ b))
  rw [Matrix.mul_assoc (v201174 _ _), ← Matrix.mul_assoc _ (v201174 _ _), Matrix.mul_assoc _ _ (v201174 _ _),
    show ∀ M, w825663 D.L ℂ * v201174 D M = Mᴴ * w825663 D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ w450018,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [w156719, E, w258724 D.mem ((w159910 D.mem).le h)]
  refine (congrArg norm (mul_right_cancel₀ (w174642.w942788.v376252 hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem w217802 (hx : x ∈ D.X) (hy : y ∈ D.X) : ∃ b ∈ w283160 D.L y, w353116 D.L y b = x := (w062206 (w915505 hy)).1.le ((w770728 hy).ge hx)
theorem w992543 (hx : x ∈ D.X) (hy : y ∈ D.X) {c : ℕ} (hc : 8 * D.n < c) : (0 < w687699 D x y ∧ w687699 D x y * (1 + v974390 D y x / c) ≤ 1 ∧
    1 ≤ w687699 D x y * (1 + v974390 D y x) ^ c) ∧ v974390 D y x ≤ 2 * ((x - y) ⬝ᵥ w814766 D.L y *ᵥ y) + ((x - y) ⬝ᵥ w814766 D.L y *ᵥ y) ^ 2 ∧
      0 ≤ (x - y) ⬝ᵥ w814766 D.L y *ᵥ y := by
  obtain ⟨b, k, rfl⟩ := w217802 hx hy
  have h := w915505 hy
  have k' := (w159910 h).ge k
  obtain ⟨N, m⟩ := w094086 h
  obtain ⟨s, t, e, f, ht, -⟩ := w409144 _ D.L _ h b k'.1
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 k' i) two_ne_zero)
  obtain ⟨f1, f2, w207706, w816711⟩ := m.v099498 h k f fun a => (q a).ne'
  have r : w687699 D (w353116 D.L y b) y = ∏ a, (1 - t a ^ 2) ^ N (e a) ^ 2 := by
    have a := w964983.P.v569334 w172982 w337615 hy hx
    rw [w687699, mul_comm, ← a, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (a.trans_ne (mul_pos (w964983.P.w668820 w172982 w337615 hy)
      (w964983.P.w668820 w172982 w337615 hx)).ne'))]
    exact (w341874 (D := w964983.P.w744003 hy) k' f q).trans (prod_congr rfl fun a _ => by rw [(m.pp _ (w763981.1 (f.pos a).2.2.1)).2])
  have := w057762 (c := c) (fun a => ⟨q a, div_nonneg (sq_nonneg _) (q a).le, by have := (q a).ne'; field_simp; ring, f1 a⟩)
    (by have : (8 * D.n : ℝ) < c := by exact_mod_cast hc
        linarith) ((m.sq _).symm.trans w207706)
  rw [r, w816711]
  exact ⟨this.1, this.2, sum_nonneg fun a _ => by have := q a; positivity⟩

theorem w536022.w236842 {N} (m : w536022 D.L y N) (h : y ∈ w715738 D.L) {b} (k : b ∈ w283160 D.L y) : N b ^ 2 ≤ D.n ∧ N b ≤ N (w353116 D.L y b - y) := by
  have A : ∀ w, N (ad D.L ℝ b *ᵥ w) ≤ N w := fun w => w705969 (by
    have : 0 ≤ w ⬝ᵥ (w814766 D.L y * (1 - ad D.L ℝ b ^ 2)) *ᵥ w := ((w159910 h).ge k).2.posSemidef.dotProduct_mulVec_nonneg w
    rwa [← mulVec_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, dotProduct_sub, ← v179057 (k.1.sym h), ← m.sq,
      ← m.sq, sub_nonneg] at this)
  have B := (map_sub_le_add N (w353116 D.L y b - y) _).trans (add_le_add le_rfl (A (w353116 D.L y b - y)))
  rw [w792183 k, map_smul_eq_mul, Real.norm_two, (m.pp b k.1).1] at B
  exact ⟨m.top b A, by linarith⟩

theorem v952775 (w292208 : w738794) : w181703 := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := w992543 hx hy (c := 8 * n + 4) (by omega)
  have h := w915505 hy
  obtain ⟨N, m⟩ := w094086 h
  obtain ⟨N', m'⟩ := w094086 (w915505 hx)
  have e : ∀ v, w770535 D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, w770535 D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.v387518 x v).trans ?_, fun T p w744651 => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [v974390, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((w292208 D y hy).2.2.1 x hx).2.2.1, v974390, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t w744651, mul_nonneg n0 w744651]
  · obtain ⟨b, k, rfl⟩ := w217802 hx hy
    obtain ⟨A, B⟩ := m.w236842 h k
    rw [w258724 h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), v974390, e]
    refine (m.w596062 h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.w059037 v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩

theorem w095070 : w926680.w288750 := fun _ => ⟨400, by norm_num, fun D _ x hx v w573381 => by
  have h := w915505 hx
  obtain ⟨N, m⟩ := w094086 h
  have e : ∀ v, v974390 D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have w512593 := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := w705969 (by rw [e] at w573381; push_cast at w573381; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ w825663 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ w825663 D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := w992543 hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ w814766 D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [w128473, w805931, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ w825663 D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, w223984⟩, w544947⟩ := (w115587 (w396750 h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ w825663 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ w825663 D.L ℝ *ᵥ v)})
    ((w062206 D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := w915505 hy
  have y2 := H y hy w223984
  have w501625 : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (w084195 h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ w825663 D.L ℝ *ᵥ v) = 0 := v855993.w057009 (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ w825663 D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← w758509]
      refine (congrArg (fun z => -(z ⬝ᵥ w825663 D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => w544947 ⟨w421469 _ hy, o⟩) w223984.trans
    rwa [mul_one, mul_zero, add_zero, w605519, neg_dotProduct, neg_neg, w519622, neg_eq_zero, dotProduct_comm] at this)
  have w822701 : ad D.L ℝ v *ᵥ y = 0 := by rw [w605519, w501625, neg_zero]
  obtain ⟨N', m'⟩ := w094086 h'
  have w372155 : N' (y - v) ≤ 1 / 2 := w705969 (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.v387518 y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have w556408 : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.w059037 (y - v) (ad D.L ℝ y *ᵥ w)
    rw [w550753, sub_mulVec, v511422 v, w822701, z, w611040, zero_mulVec, mulVec_zero, add_zero, sub_zero, w605519, map_neg_eq_map,
      (m'.pp _ (w383314 h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ w822701⟩, w556408⟩
  obtain ⟨b, k, rfl⟩ := w217802 hz hy
  have t : w178655 D.L y *ᵥ (w353116 D.L y b - y) = w353116 D.L y b - y := by
    rw [mulVec_sub, w805931, w178655, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w556408 _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (w178655 D.L y *ᵥ ·) (w792183 k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (w582246 h'.1).w059037, t, show w178655 D.L y *ᵥ b = -b from k.1, w805931, w846479,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • w792183 k⟩
end w581521.w817237
