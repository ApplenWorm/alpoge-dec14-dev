import P.M28732
import P.M29378

set_option autoImplicit false
noncomputable section
namespace w399838.B
open Matrix w581521 w581521.L
open w174642 (v748001)
open w174642.B (w258383 w982633 w566162 w884941 w573169 w384556 w689435 w030402 w922917)
open w810138 (w300491 v460876 w613553 w040329 toR w163463 w238469 w550940 w890549)
open w299695 (w524132 E Le)
open w299695.U.w554999 (φ w505702 w613309 w863049 w783288 w419421 w609088 e2)
variable {D : w063846} {g m R : ℕ} (c : v748001 D.L D.y₀ g m) {x y v : w295602 D.n ℝ} {σ : w300491 g}

theorem w392675 {e : w427199 D.n ℝ} (i : e * e = e) (h : ∀ x, e * ad D.L ℝ x = ad D.L ℝ x * e) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    e *ᵥ x + (1 - e) *ᵥ y ∈ D.X := by
  have h' : ∀ x, (1 - e) * ad D.L ℝ x = ad D.L ℝ x * (1 - e) := fun x => by rw [sub_mul, mul_sub, h, one_mul, mul_one]
  have k : ∀ x ∈ D.X, e *ᵥ x + (1 - e) *ᵥ y ∈ w715738 D.L := fun x hx => by
    obtain ⟨a1, a2⟩ := w915505 hx
    obtain ⟨w747348, w583709⟩ := w915505 hy
    have ha := h x
    have hb := h y
    have t := w249555 h
    rw [w715738, Set.mem_setOf, w512220, w295910 h, w295910 h']
    generalize ad D.L ℝ x = a, ad D.L ℝ y = b, w825663 D.L ℝ = κ at *
    have m : ∀ a b a' b' : w427199 D.n ℝ, e * a = a * e → e * b = b * e →
        (e * a + (1 - e) * b) * (e * a' + (1 - e) * b') = e * (a * a') + (1 - e) * (b * b') := fun a b a' b' p q => by
      linear_combination (norm := noncomm_ring) (i * (a - b) - e * p - (1 - e) * q) * (a' - b')
    refine ⟨by rw [pow_three, m a b a b ha hb, m a b _ _ ha hb, ← pow_three, ← pow_three, a1, w747348, mul_neg, mul_neg, neg_add], ?_⟩
    have f : -(κ * (1 + (2 : ℝ) • (e * a + (1 - e) * b) ^ 2)) = eᴴ * -(κ * (1 + (2 : ℝ) • a ^ 2)) * e +
        (1 - e)ᴴ * -(κ * (1 + (2 : ℝ) • b ^ 2)) * (1 - e) := by
      rw [sq, m a b a b ha hb, conjTranspose_sub, conjTranspose_one, conjTranspose_eq_transpose_of_trivial]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) t * ((1 + (2 : ℝ) • a ^ 2) * e - (1 + (2 : ℝ) • b ^ 2) * (1 - e)) + (2 : ℝ) • (κ * (i + i * a ^ 2 +
        i * b ^ 2 - e * (ha * a + a * ha) + (1 - e) * (hb * b + b * hb)))
    have p1 := a2.posSemidef.conjTranspose_mul_mul_same e
    have p2 := w583709.posSemidef.conjTranspose_mul_mul_same (1 - e)
    rw [f]
    refine .of_dotProduct_mulVec_pos (p1.add p2).1 fun v v0 => ?_
    have q : ∀ Q A : w427199 D.n ℝ, star v ⬝ᵥ (Aᴴ * Q * A) *ᵥ v = star (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v := fun Q A => by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [add_mulVec, dotProduct_add]
    by_cases z : e *ᵥ v = 0
    · exact add_pos_of_nonneg_of_pos (p1.dotProduct_mulVec_nonneg v) (q _ _ ▸ w583709.dotProduct_mulVec_pos (by
        rwa [sub_mulVec, one_mulVec, z, sub_zero]))
    · exact add_pos_of_pos_of_nonneg (q _ _ ▸ a2.dotProduct_mulVec_pos z) (p2.dotProduct_mulVec_nonneg v)
  exact (w770728 hy).le ((isPreconnected_connectedComponentIn.image (fun x => e *ᵥ x + (1 - e) *ᵥ y) (Continuous.continuousOn
    ((continuous_const.matrix_mulVec continuous_id).add continuous_const))).subset_connectedComponentIn
    ⟨y, hy, by simp [sub_mulVec]⟩ (by rintro _ ⟨x, hx, rfl⟩; exact k x hx) ⟨x, hx, rfl⟩)

theorem v343061 (hy : y ∈ D.X) (o : c.w878349 σ y) (p : v ∈ D.pp y) (v0 : v ≠ 0) {a : ℝ} (e : v407895 c ℝ *ᵥ v = a • v) :
    ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k := by
  obtain ⟨s, t, u, f, -, w249014⟩ := w409144 _ D.L y (w915505 hy) v ((w926741 D y hy).2.1.ge p)
  have st : ∀ z, ∀ x ∈ LinearMap.eqLocus (v407895 c ℝ).mulVecLin (a • LinearMap.id),
      Lie.w059037 D.L ℝ z x ∈ LinearMap.eqLocus (v407895 c ℝ).mulVecLin (a • LinearMap.id) := fun z x (h : v407895 c ℝ *ᵥ x = a • x) =>
    show v407895 c ℝ *ᵥ ad D.L ℝ z *ᵥ x = a • ad D.L ℝ z *ᵥ x by rw [mulVec_mulVec, w647771, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨i⟩ : Nonempty (Fin s) := not_isEmpty_iff.1 fun _ => v0 (f.sum.trans (Finset.sum_of_isEmpty _))
  replace w249014 : v407895 c ℝ *ᵥ u i = a • u i := w249014 _ (fun x _ => st x) (st y) e i
  obtain ⟨-, u0, u1, w780697⟩ := f.pos i
  generalize u i = w at w249014 u0 u1 w780697
  have j := ((w550940 g).1 _ o.1.1).1
  have h1 := w174642.U.w456816 w550940 o w
  have h2 := w573169 c y w
  have k := congrArg (w258383 ℝ c) w780697
  rw [show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ w = -w from w287471.1 u1, map_neg, neg_neg] at h1
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, w566162, w566162 c w (_ *ᵥ y), w605519, map_neg] at k
  rw [← o.2] at h2
  have w464246 : w258383 ℝ c w * w040329 σ = -(w040329 σ * w258383 ℝ c w) := by
    linear_combination (norm := noncomm_ring) j * w258383 ℝ c w * w040329 σ - w040329 σ * h1
  rw [show w258383 ℝ c (ad D.L ℝ y *ᵥ w) = -(w258383 ℝ c w * w040329 σ) by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (w464246 - h2), neg_neg] at k
  have w538570 : (4 : ℝ) • w258383 ℝ c w ^ 3 = w258383 ℝ c w := by
    generalize w040329 σ = J, w258383 ℝ c w = A at k j w464246
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * w464246) - A * w464246 * A) * J
  have β : (4 : ℝ) • ad D.L ℝ w ^ 5 + ad D.L ℝ w = (5 : ℝ) • ad D.L ℝ w ^ 3 := mulVec_injective (funext fun x => w884941 c (by
    simp only [add_mulVec, smul_mulVec, pow_succ, pow_zero, one_mul, ← mulVec_mulVec, map_add, map_smul, w566162]
    generalize w258383 ℝ c w = A, w258383 ℝ c x = X at w538570
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) A * A * w538570 * X - w538570 * X - (5 : ℝ) • (A * w538570 * X * A) - (10 : ℝ) • (A * A * X * w538570) +
      (10 : ℝ) • (w538570 * X * A * A) + (5 : ℝ) • (A * X * w538570 * A) - X * w538570 * A * A + X * w538570))
  have t0 := w742341 c w w
  rw [← w689656, ← mulVec_mulVec, w249014, mulVec_smul, dotProduct_smul, w891079, smul_eq_mul] at t0
  have w160042 : w258383 ℝ c w ≠ 0 := fun z => u0 (w884941 c (z.trans (map_zero _).symm))
  generalize w258383 ℝ c w = A, ad D.L ℝ w = B at w538570 β t0 w160042
  have t1 := w174642.w942788.w507060 (e := (4 : ℝ) • (A * A)) (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (w538570 * A))
  have t2 := w174642.w942788.w507060 (e := (4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B)) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 / 9 : ℝ) • B ^ 3 + (1 / 3 : ℝ) • B) * β)
  have w823203 := w174642.w942788.w507060 (e := (16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((64 / 9 : ℝ) • B ^ 3 - (16 / 3 : ℝ) • B) * β)
  have w575353 : ((4 : ℝ) • (A * A)).rank ≠ 0 := fun z => w160042 (by
    have : ((4 : ℝ) • (A * A)).mulVecLin = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z)
    rw [← w538570, pow_three', ← smul_mul_assoc, toLin'.map_eq_zero_iff.1 this, zero_mul])
  have r1 := rank_le_card_width ((4 : ℝ) • (A * A))
  have r2 := rank_le_width ((4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B))
  have w080042 := rank_le_width ((16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4)
  simp only [trace_sub, trace_smul, smul_eq_mul, Fintype.card_sum, Fintype.card_fin] at t1 t2 w823203 r1
  generalize Matrix.rank ((4 : ℝ) • (A * A)) = i, Matrix.rank (_ - (1 / 3 : ℝ) • (B * B)) = k₁ at *
  generalize Matrix.rank (_ - (16 / 3 : ℝ) • B ^ 4) = k₂ at *
  have q : a * (4 * k₁ + k₂ : ℕ) = i := by push_cast; linear_combination t1 + 4 * t0 - a * (4 * t2 + w823203)
  have w450000 : ((4 * k₁ + k₂ : ℕ) : ℝ) ≠ 0 := right_ne_zero_of_mul (q.trans_ne (Nat.cast_ne_zero.2 w575353))
  exact ⟨i, _, by omega, r1, Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 w450000), by omega, eq_div_of_mul_eq w450000 q⟩

theorem w314679 {n : ℕ} {Q T G : w427199 n ℝ} (C : w609625 Q T) {l : ℝ} (h : (T - l • 1) * (T - l • 1) * G * ((T - l • 1) * (T - l • 1)) =
    (T - l • 1) * (T - l • 1)) : 1 - (T - l • 1) * G * (T - l • 1) = C.E l := by
  have e : T - l • 1 = C.F (id - l • 1) := by rw [map_sub, C.id, map_smul, map_one]
  have k : C.F (id - l • 1)⁻¹ * ((T - l • 1) * (T - l • 1)) = T - l • 1 := by
    rw [e, ← map_mul, ← map_mul]
    exact congrArg _ (funext fun x => (mul_assoc _ _ _).symm.trans (inv_mul_mul_self _))
  refine C.ext' fun a _ v ev => ?_
  have n : (T - l • 1) *ᵥ v = (a - l) • v := by rw [sub_mulVec, ev, smul_mulVec, one_mulVec, sub_smul]
  generalize T - l • 1 = ν at h k n
  by_cases z : a = l
  · rw [sub_mulVec, ← mulVec_mulVec, n, ← z, C.w859079 ev, sub_self, zero_smul, mulVec_zero, sub_zero, one_mulVec]
  · rw [C.w122294 ev z, ← smul_eq_zero_iff_right (sub_ne_zero.2 z), ← mulVec_smul, ← n, mulVec_mulVec, show (1 - ν * G * ν) * ν = 0 by
      linear_combination (norm := noncomm_ring) k * G * ν * ν - C.F (id - l • 1)⁻¹ * h - k, zero_mulVec]
theorem w148765 {n : ℕ} {A B : w427199 n ℚ} (h : w343542 A = w343542 B) : A = B := Matrix.map_injective Rat.cast_injective h
variable {c}
theorem w002935 (lin : w013658) (on : w174642.w242089) (n : w623087 D R) (s : w781627 c R) : ∃ j ≤ E 1 R, ∃ (ε : Fin j → w427199 D.n ℚ) (q : ℕ), 0 < q ∧ q ≤ E 1 R ∧
    (∀ i, w343542 (ε i) * w343542 (ε i) = w343542 (ε i) ∧ (∀ x, w343542 (ε i) * ad D.L ℝ x = ad D.L ℝ x * w343542 (ε i)) ∧ ∀ a b, w384056 (E 5 R) (ε i a b)) ∧
    (∀ x, (∀ i, ε i *ᵥ x = 0) → x = 0) ∧ ∀ y ∈ D.X, ∀ v ∈ D.pp y, ∑ i, v407895 c ℝ *ᵥ w343542 (ε i) *ᵥ v = (q : ℝ) • v := by
  classical
  have b := n.1
  have n1 := n.2.1.1
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  obtain ⟨Q, w087246, w105579⟩ : ∃ Q : Finset ℚ, Q.card ≤ (g + g) * (5 * D.n) ∧ ∀ a, a ∈ Q ↔
      ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k :=
    ⟨(Finset.Ioc 0 (g + g) ×ˢ Finset.Ioc 0 (5 * D.n)).image fun p => p.1 / p.2, Finset.card_image_le.trans (by simp), fun a => by
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ioc, Prod.exists, and_assoc, eq_comm]⟩
  have x1 : Le 1 R (g + g) := .add (.v570375 s.1) (.v570375 s.1)
  have w838305 : Le 1 R (5 * D.n) := .mul .v952775 (.v570375 n1)
  have : ∀ a : Q, ∃ (μ : ℕ) (e : w427199 D.n ℚ), 0 < μ ∧ μ ≤ (g + g).factorial * (5 * D.n) ∧ μ * a.1 = (g + g).factorial ∧ w023567 10 (E 4 R) e ∧
      ∀ y (C : w609625 (w814766 D.L y) (v407895 c ℝ)), w343542 e = C.E a.1 := fun ⟨a, ha⟩ => by
    obtain ⟨i, k, i0, w674330, w450000, w456038, e⟩ := (w105579 a).1 ha
    obtain ⟨μ, hμ⟩ := Nat.dvd_factorial i0 w674330
    have ν : w023567 13 (E 2 R) (v407895 c ℚ - a • 1) := (w138385 lin n s).v121055 (w023567.smul (.v570375 (w583580.2 ⟨i, k, Nat.le_add_right_of_le w674330, w450000,
      Nat.le_add_left_of_le w456038, by simpa using e⟩) (w299695.up (w299695.w938564 b (x1.add w838305).mono))) .v122109)
    obtain ⟨G, g1, g2⟩ := lin _ _ (E 3 R) _ (b.E 3) (w299695.w718892 3 l) (w299695.w718892 3 l) fun x y => (ν.mul (b.E 2) (w299695.w718892 2 l) ν x y).v791119 b
    have ν' : w023567 0 (E 4 R) (v407895 c ℚ - a • 1) := fun x y => .v570375 ((ν x y).v791119 b) (w299695.up le_rfl)
    have w310890 : 0 < μ := Nat.pos_of_mul_pos_left (hμ ▸ Nat.factorial_pos _)
    rw [w299695.w579519] at g2
    refine ⟨μ * k, 1 - (v407895 c ℚ - a • 1) * G * (v407895 c ℚ - a • 1), by positivity, Nat.mul_le_mul (hμ ▸ Nat.le_mul_of_pos_left _ i0) w456038,
      by simp only [hμ, e]; push_cast; field_simp, w023567.v122109.v121055 ((ν'.mul (b.E 4) (w299695.w718892 4 l) fun x y => .v570375 (g2 x y) le_rfl).mul (b.E 4)
        (w299695.w718892 4 l) ν'.mono), fun y C => ?_⟩
    have r : w343542 (v407895 c ℚ - a • 1) = v407895 c ℝ - (a : ℝ) • 1 := by
      rw [← w023159]
      ext i j
      simp only [w343542, map_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
      split_ifs <;> simp
    replace g1 := congrArg w343542 g1
    simp only [w932100, r] at g1
    rw [← w314679 C g1, ← r, ← w932100, ← w932100, ← w261683]
    exact Matrix.map_sub _ Rat.cast_sub _ _
  choose μ e w310890 μ1 μ2 e1 e2 using this
  have e0 : w343542 (1 - ∑ a, e a) = 1 - ∑ a, w343542 (e a) := by
    rw [← w261683]; ext; simp only [w343542, map_apply, Matrix.sub_apply, Matrix.sum_apply, Rat.cast_sub, Rat.cast_sum]
  have w249014 := fun y (hy : y ∈ D.X) => w240553 (w396750 (w915505 hy)) (w059712 c y)
  obtain ⟨C⟩ := w249014 _ w964983.P.w350410
  have w221971 : ∀ a a', w343542 (e a) * w343542 (e a') = if a = a' then w343542 (e a) else 0 := fun a a' => mulVec_injective (funext fun v => by
    change _ *ᵥ v = _ *ᵥ v
    rw [← mulVec_mulVec, e2 a _ C, e2 a' _ C]
    split_ifs with h
    · rw [h, C.w859079 (C.w335017 _ v)]
    · rw [C.w122294 (C.w335017 _ v) fun o => h (Subtype.ext (Rat.cast_injective o.symm)), zero_mulVec])
  have w986238 : ∀ a x, w343542 (e a) * ad D.L ℝ x = ad D.L ℝ x * w343542 (e a) := fun a x => by
    rw [e2 a _ C]
    exact C.w731930 C (φ := id) (fun a _ v h => by rw [mulVec_mulVec, w647771, ← mulVec_mulVec, h, mulVec_smul, id]) _
  have w729349 : Le 2 R (Fintype.card Q) := (x1.mul w838305).v558824 (by simpa using w087246)
  let π := (Fintype.equivFin (Option (Σ a : Q, Fin (μ a)))).symm
  refine ⟨_, w299695.w938564 b ?_, fun i => (π i).elim (1 - ∑ a, e a) fun p => e p.1, (g + g).factorial, Nat.factorial_pos _,
    w299695.w938564 b x1.v576702.mono, fun i => ?_, fun x h => ?_, fun y hy v p => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
    exact Le.add (Le.v078602 w729349.mono fun a _ => ((x1.v576702.mul w838305.mono).v558824 (μ1 a)).mono) .v952775
  · beta_reduce
    obtain _ | p := π i
    · refine ⟨?_, fun x => ?_, fun x y => (w023567.v122109.v121055 (w023567.v078602 (b.E 4) (w299695.up (w299695.w938564 b w729349.mono)) e1) x y).v791119 b⟩ <;>
        rw [Option.elim, e0]
      · simp [sub_mul, mul_sub, Finset.sum_mul_sum, w221971]
      · simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, w986238, one_mul, mul_one]
    · exact ⟨(w221971 _ _).trans (if_pos rfl), w986238 _, fun x y => (e1 _ x y).v791119 b⟩
  · have h0 := h (π.symm none)
    have h1 := fun a => h (π.symm (some ⟨a, 0, w310890 a⟩))
    simp only [π.apply_symm_apply, Option.elim] at h0 h1
    simpa [sub_mulVec, sum_mulVec, h1] using h0
  obtain ⟨C⟩ := w249014 y hy
  obtain ⟨σ, o⟩ := on g _ m _ _ c D.mem y hy
  have w573381 : ∑ a, w343542 (e a) *ᵥ v = v := by
    rw [← C.w086473 v]
    simp only [mulVec_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases z : C.E a *ᵥ v = 0
    · simp [z]
    obtain ⟨i, k, i0, w674330, w450000, w456038, r⟩ := v343061 c hy o (C.w006465 (by
      rintro _ ⟨x, rfl⟩
      exact ⟨v407895 c ℝ *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, w647771]⟩) _ v p) z (C.w335017 a v)
    have r' : a = ((i / k : ℚ) : ℝ) := by rw [r]; push_cast; rfl
    rw [Finset.sum_eq_single ⟨_, (w105579 _).2 ⟨i, k, i0, w674330, w450000, w456038, rfl⟩⟩ (fun a' _ d => by
      rw [e2 a' _ C, C.w122294 (C.w335017 _ v) fun o => d (Subtype.ext (Rat.cast_injective (o.symm.trans r')))]) (by simp), e2 _ _ C, ← r',
      C.w859079 (C.w335017 _ v)]
  rw [π.sum_comp fun o => v407895 c ℝ *ᵥ w343542 (o.elim (1 - ∑ a, e a) fun p => e p.1) *ᵥ v, Fintype.sum_option, Fintype.sum_sigma]
  simp only [Option.elim, e0, sub_mulVec, one_mulVec, sum_mulVec, w573381, sub_self, mulVec_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  conv_rhs => rw [← w573381, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e2 a _ C, C.w335017, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  exact congrArg (· • _) (by exact_mod_cast μ2 a)
theorem w224080 {j : ℕ} (A : Fin j → v460876 g ℝ) : (φ ℝ A).trace = ∑ i, (A i).trace := by
  rw [← trace_blockDiagonal]
  exact (e2 g j).symm.sum_comp fun p => blockDiagonal A p p
theorem w023567.φ {j k : ℕ} {A : Fin j → v460876 g ℚ} (h : ∀ i, w023567 k R (A i)) : w023567 k R (φ ℚ A) := fun x y => by
  obtain ⟨⟨p, i⟩, rfl⟩ := (e2 g j).surjective x
  obtain ⟨⟨q, i'⟩, rfl⟩ := (e2 g j).surjective y
  rw [w863049]
  exact w276613.v947633 _ (h i p q)

theorem v132757 (on : w174642.w242089) : w541304 := fun lin w481204 D g m c R n s => by
  obtain ⟨j, w630743, ε, q, q0, w087246, h1, h2, h3⟩ := w002935 lin on n s
  obtain ⟨y, u, ⟨hy, u1, w780697⟩, w991243⟩ := w481204 D R n
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 w780697
  choose τ hτ using fun i => on g _ m _ _ c D.mem _ (w392675 (h1 i).1 (h1 i).2.1 w964983.P.w350410 hy)
  have b := n.1
  have l := w299695.w718892 5 (show Fintype.card (Fin D.n) ≤ R by simpa using n.2.1.1)
  have w674330 : ∀ i, ε i * ε i = ε i := fun i => w148765 (by rw [w932100, (h1 i).1])
  have w399631 : ∀ i x, ε i * ad D.L ℚ x = ad D.L ℚ x * ε i := fun i x => w148765 (by rw [w932100, w932100, ← w691207, (h1 i).2.1])
  have w059037 : ∀ (e e' : w427199 D.n ℚ) x x', (∀ x, e * ad D.L ℚ x = ad D.L ℚ x * e) → (∀ x, e' * ad D.L ℚ x = ad D.L ℚ x * e') →
      ad D.L ℚ (e *ᵥ x) *ᵥ e' *ᵥ x' = (e * e') *ᵥ ad D.L ℚ x *ᵥ x' := fun e e' x x' p p' => by
    rw [w295910 p, mulVec_mulVec, mul_assoc, ← p', ← mul_assoc, mulVec_mulVec]
  have w514551 : ∀ i x, (1 - ε i) * ad D.L ℚ x = ad D.L ℚ x * (1 - ε i) := fun i x => by rw [sub_mul, mul_sub, w399631, one_mul, mul_one]
  obtain ⟨P, W, p1, p2, w042049⟩ : ∃ (P : Fin (m + D.n) → w295602 D.n ℚ) (W : Fin (m + D.n) → w295602 m ℚ), (∀ k l, ad D.L ℚ (P k) *ᵥ P l = 0) ∧
      (∀ k, (∀ i, w276613 0 (E 5 R) (P k i)) ∧ ∀ i, w276613 0 (E 5 R) (W k i)) ∧
      ∃ t : w295602 (m + D.n) ℝ, ∑ k, t k • w729349 (P k) = (2 : ℝ) • y ∧ ∑ k, t k • w729349 (W k) = c.t :=
    ⟨Fin.append 0 u, Fin.append (fun k i => if i = k then 1 else 0) 0, fun k l => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [w611040, u1],
      fun k => by
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
        exacts [⟨fun _ => .v947633 False .v122109, fun _ => .v947633 _ .v122109⟩, ⟨fun i => .v570375 (w991243 k i) le_rfl, fun _ => .v947633 False .v122109⟩],
      Fin.append c.t ((2 : ℝ) • a), by rw [← ha]; ext i; simp [Fin.sum_univ_add, w729349, Finset.mul_sum, mul_assoc], by
        ext i; simp [Fin.sum_univ_add, w729349, apply_ite]⟩
  obtain ⟨t, t1, t2⟩ := w042049
  have sp : ∀ x w, w238469 (w258383 ℚ c x + w982633 ℚ c w) := fun x w => w174642.B.w771417 c w890549 _ ((w174642.B.w512826 c _).2 ⟨x, w, rfl⟩)
  have w942729 : ∀ x : w295602 D.n ℚ, ∑ k, x k • φ ℚ (fun i => w258383 ℚ c (ε i *ᵥ Pi.single k 1)) = φ ℚ fun i => w258383 ℚ c (ε i *ᵥ x) := fun x => by
    simp only [← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, ← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ' x]
  have sr : ∀ x : w295602 D.n ℝ, ∑ k, x k • (φ ℚ fun i => w258383 ℚ c (ε i *ᵥ Pi.single k 1)).map (Rat.cast : ℚ → ℝ) =
      φ ℝ fun i => w258383 ℝ c (w343542 (ε i) *ᵥ x) := fun x => by
    simp only [w613309 _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, show ∀ z, (w258383 ℚ c z).map Rat.cast = w258383 ℝ c (w729349 z) from w030402 c, ← map_smul, ← map_sum]
    exact congrArg _ (funext fun k => by simp [w729349, w343542, mulVec, dotProduct, Pi.single_apply, mul_comm])
  have cm : ∀ (A B : Fin j → w295602 D.n ℚ) w w', (∀ i, ad D.L ℚ (A i) *ᵥ B i = 0) → φ ℚ (fun i => w258383 ℚ c (A i) + w982633 ℚ c w) *
      φ ℚ (fun i => w258383 ℚ c (B i) + w982633 ℚ c w') = φ ℚ (fun i => w258383 ℚ c (B i) + w982633 ℚ c w') * φ ℚ fun i => w258383 ℚ c (A i) + w982633 ℚ c w :=
    fun A B w w' h => by
      rw [← map_mul, ← map_mul]
      exact congrArg _ (funext fun i => sub_eq_zero.1 ((w174642.B.w139012 c _ _ _ _).trans (by rw [h, map_zero])))
  have hs : ∀ {κ : Type} [Fintype κ] {k} {x : κ → ℚ} {A : κ → v460876 g ℚ}, Fintype.card κ ≤ E 5 R → (∀ i, w276613 k (E 5 R) (x i)) →
      (∀ i a b, w384056 R (A i a b)) → w023567 (k + 4) (E 5 R) (∑ i, x i • (A i).map (Rat.cast : ℚ → ℚ)) := fun l p p' =>
    w023567.v078602 (b.E 5) l fun i => w023567.smul (p i) fun _ _ => .v570375 (p' i _ _) (w299695.w633640 _ _)
  have he : ∀ i, w023567 0 (E 5 R) (ε i) := fun i x y => .v570375 ((h1 i).2.2 x y) le_rfl
  refine ⟨j * g, m + D.n, ⟨fun k => φ ℚ fun i => w258383 ℚ c (ε i *ᵥ Pi.single k 1),
    fun k => φ ℚ fun i => w258383 ℚ c ((1 - ε i) *ᵥ P k) + w982633 ℚ c (W k), t, w299695.U.w283160 τ, Fintype.linearIndependent_iff.2 fun x h =>
      congrFun (h2 x fun i => w884941 c ((congrFun (w783288 _ ((w942729 x).symm.trans (h.trans (map_zero _).symm))) i).trans (map_zero _).symm)),
    fun k l => ?_, fun k => (w505702 _).2 fun i => by simpa using sp _ 0, fun k => (w505702 _).2 fun i => sp _ _,
    fun k => ⟨fun l => by
      simpa only [map_zero, add_zero] using cm _ (fun i => ε i *ᵥ Pi.single l 1) (W k) 0 fun i => by
        rw [w059037 _ _ _ _ (w514551 i) (w399631 i), sub_mul, one_mul, w674330, sub_self, zero_mulVec],
      fun l => cm _ _ _ _ fun i => by rw [w059037 _ _ _ _ (w514551 i) (w514551 i), p1, mulVec_zero]⟩,
    w419421 fun i => (hτ i).1.1, (((w550940 _).1 _ (w419421 fun i => (hτ i).1.1)).2.2.2.2 _).2 ?_⟩, q, q0, w299695.up w087246,
    ⟨w299695.up (w299695.v791119 b (.mul (.v570375 w630743) (.v570375 (w299695.w718892 1 s.1)))), w299695.up (w299695.w938564 b (.add (.v570375 s.2.1) (.v570375 n.2.1.1))),
      fun k x y => w942054 ((w023567.φ (fun i => hs l (fun x => w276613.v078602 (b.E 5) (.v570375 l) fun z => (he i x z).mul (by
        rw [Pi.single_apply]; exact .v947633 _ .v122109)) s.2.2.1) x y).v791119 b) (w299695.up le_rfl),
      fun k x y => w942054 ((w023567.φ (fun i => (hs l (fun x => w276613.v078602 (b.E 5) (.v570375 l) fun z => (w023567.v122109.v121055 (he i) x z).mul
        ((p2 k).1 z).mono) s.2.2.1).add (hs (w299695.w718892 5 (by simpa using s.2.1)) (p2 k).2 s.2.2.2).mono) x y).v791119 b) (w299695.up le_rfl)⟩,
    fun y hy v p => ?_⟩
  · rw [w942729 fun s => D.L.c k s l, ← map_mul, ← map_mul, ← map_sub]
    refine congrArg _ (funext fun i => (w566162 c _ _).symm.trans (congrArg _ ?_))
    rw [w059037 _ _ _ _ (w399631 i) (w399631 i), w674330, w945512, w447472, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl
  · rw [w609088 fun i => (hτ i).1.1, sr]
    simp only [w613309 _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum, ← map_add]
    refine congrArg _ (funext fun i => ?_)
    have r : w343542 (1 - ε i) = 1 - w343542 (ε i) := w261683 ▸ Matrix.map_sub _ Rat.cast_sub _ _
    simp only [(hτ i).2, w174642.B.w290572, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, show ∀ z w, (w258383 ℚ c z + w982633 ℚ c w).map Rat.cast =
      w258383 ℝ c (w729349 z) + w982633 ℝ c (w729349 w) from fun z w => (w174642.B.w083930 _ _).trans (congrArg₂ (· + ·) (w030402 c z) (w922917 c w)), smul_add,
      Finset.sum_add_distrib, ← w506176, r, map_add]
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, t1, t2, add_assoc]
  · rw [w174642.v748001.w687699, sr, sq, ← map_mul, w224080, ← smul_eq_mul (q : ℝ), ← dotProduct_smul, ← mulVec_smul, ← h3 y hy v p, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : w343542 (ε i) *ᵥ v407895 c ℝ *ᵥ w343542 (ε i) *ᵥ v = v407895 c ℝ *ᵥ w343542 (ε i) *ᵥ v := w304938 D.mem (by
      rw [w295910 (h1 i).2.1, (h1 i).2.1, w295910 (w647771 c), w295910 (h1 i).2.1, (h1 i).2.1, mul_assoc, mul_assoc, (h1 i).1])
    rw [Pi.mul_apply, ← w742341, ← w689656, ← mulVec_mulVec, ← vecMul_transpose (w343542 (ε i)) v, ← dotProduct_mulVec, vecMul_transpose,
      mulVec_mulVec _ _ (w825663 D.L ℝ), w249555 (h1 i).2.1, ← mulVec_mulVec, e]

end w399838.B
