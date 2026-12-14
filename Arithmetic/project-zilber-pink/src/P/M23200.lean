import P.M70851

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w236753
open Matrix w174642.B
open w810138 (v460876 w300491 w613553 w467740 w238469 w499241 w040329 v886128 toR w217070 v804937 v972529 w129794)
variable {g n : ℕ}
section
variable {R : Type} [Field R] [CharZero R]
omit [CharZero R] in
def ev (x : w613553 g → R) : v460876 g R →ₗ[R] w613553 g → R := ⟨⟨fun A => A *ᵥ x, fun A B => add_mulVec A B x⟩, fun c A => smul_mulVec c A x⟩

theorem w458558 (φ : v460876 g R →ₗ[R] v460876 g R) (h1 : ∀ A, w238469 A → w238469 (φ A))
    (h2 : ∀ A B, w238469 A → w238469 B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) {e f w : w613553 g → R} {c : R} (w160708 : v407895 e f = 1)
    (c0 : c ≠ 0) (w579066 : w ≠ 0) (hw : φ (v728589 e e) = c • v728589 w w) : ∃ β : v460876 g R, (∀ A, w238469 A → φ A * β = β * A) ∧
      (∀ u, φ (v728589 u u) = c • v728589 (β *ᵥ u) (β *ᵥ u)) ∧ ∀ u v, c * v407895 (β *ᵥ u) (β *ᵥ v) = v407895 u v := by
  have w621253 : v407895 f e = -1 := by rw [w433376, w160708]
  have w476996 : ∀ r, c • v728589 r w = 0 → r = 0 := fun r h => w787581 w579066 ((smul_eq_zero.1 h).resolve_left c0)
  have w450000 : ∀ A, w238469 A → φ (v728589 (A *ᵥ e) e) = c • v728589 (φ A *ᵥ w) w := fun A a => by
    have := h2 A _ a (w952811 e e)
    rw [w800672 a, hw, mul_smul_comm, smul_mul_assoc, ← smul_sub, w800672 (h1 A a), w547501 e, w547501 w, map_add] at this
    linear_combination (norm := module) (2 : R)⁻¹ • this
  have w592866 : ∀ v, ∃ A, w238469 A ∧ A *ᵥ e = v := fun v => ⟨-v728589 v f - (v407895 v e / 2) • v728589 f f,
    (w660852 g R).sub_mem ((w660852 g R).neg_mem (w952811 v f)) ((w660852 g R).smul_mem _ (w952811 f f)), by
      rw [sub_mulVec, neg_mulVec, smul_mulVec, w777447, w777447, w621253]; module⟩
  obtain ⟨σ, hσ⟩ := (ev e ∘ₗ (w660852 g R).subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun v => let ⟨A, a, q⟩ := w592866 v; ⟨⟨A, a⟩, q⟩)
  obtain ⟨β, K⟩ : ∃ β : v460876 g R, ∀ A, w238469 A → φ A *ᵥ w = β *ᵥ A *ᵥ e :=
    ⟨LinearMap.toMatrix' (ev w ∘ₗ φ ∘ₗ (w660852 g R).subtype ∘ₗ σ), fun A a => by
      rw [← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix']
      have := w450000 _ ((w660852 g R).sub_mem a (σ (A *ᵥ e)).2)
      rw [sub_mulVec, show (σ (A *ᵥ e)).1 *ᵥ e = A *ᵥ e from LinearMap.congr_fun hσ _, w997326, sub_self, map_zero, map_sub,
        sub_mulVec] at this
      exact sub_eq_zero.1 (w476996 _ this.symm)⟩
  have S1 : ∀ v, φ (v728589 v e) = c • v728589 (β *ᵥ v) w := fun v => by
    obtain ⟨A, a, rfl⟩ := w592866 v
    rw [w450000 A a, K A a]
  have be : β *ᵥ e = w := sub_eq_zero.1 (w476996 _ (by rw [w997326, smul_sub, ← S1, hw, sub_self]))
  obtain ⟨d, hd⟩ : ∃ d : v460876 g R → (w613553 g → R) → w613553 g → R, ∀ A v, d A v = φ A *ᵥ β *ᵥ v - β *ᵥ A *ᵥ v := ⟨_, fun _ _ => rfl⟩
  have w649985 : ∀ A, w238469 A → ∀ v, φ (v728589 (A *ᵥ e) v) = c • v728589 (β *ᵥ A *ᵥ e) (β *ᵥ v) + c • v728589 (d A v) w := fun A a v => by
    have := h2 A _ a (w952811 v e)
    rw [w800672 a, map_add, S1, S1, mul_smul_comm, smul_mul_assoc, ← smul_sub, w800672 (h1 A a), K A a, w547501 v,
      w547501 (β *ᵥ v)] at this
    rw [hd, w997326]
    linear_combination (norm := module) this
  have a : ∀ A t, w238469 A → A *ᵥ e = t • e → ∀ v, d A v = 0 := fun A (t : R) a q v => w476996 _ (by
    have := w649985 A a v
    rw [q, mulVec_smul, w986162, w986162, map_smul, w547501 e, S1, be, w547501 w] at this
    linear_combination (norm := module) -this)
  have b : ∀ A, w238469 A → φ A *ᵥ β *ᵥ e = β *ᵥ A *ᵥ e := fun A a => by rw [be, K A a]
  have he : ∀ x, v728589 x e *ᵥ e = v407895 x e • e := fun x => by rw [w777447, w279557, zero_smul, zero_add]
  have st : ∀ x F B v, w238469 F → F *ᵥ e = x → w238469 B →
      φ (v728589 x e) *ᵥ d B v = v407895 e (B *ᵥ e) • d F v + v407895 e v • d B x + v407895 e x • d B v := fun x F B v p q r => by
    have aH : ∀ v, φ (v728589 x e) *ᵥ β *ᵥ v = β *ᵥ v728589 x e *ᵥ v := fun v => sub_eq_zero.1 (hd _ v ▸ a _ _ (w952811 x e) (he x) v)
    have := a (v728589 x e * B - B * v728589 x e + v407895 x e • B - v407895 e (B *ᵥ e) • F) (v407895 x (B *ᵥ e)) ((w660852 g R).sub_mem
      ((w660852 g R).add_mem (w133299 (w952811 x e) r) ((w660852 g R).smul_mem _ r)) ((w660852 g R).smul_mem _ p)) (by
        rw [sub_mulVec, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, he, q, w777447,
          mulVec_smul]
        module) v
    rw [hd, map_sub, map_add, map_smul, map_smul, h2 _ _ (w952811 x e) r] at this
    simp only [hd, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_add, mulVec_smul, aH, w777447,
      b B r, w433376 x e] at this ⊢
    linear_combination (norm := module) this
  have w364621 : ∀ x, c * v407895 (β *ᵥ x) w = v407895 x e := fun x => smul_left_injective R w579066 (by
    have := K _ (w952811 x e)
    rwa [he, mulVec_smul, be, S1, smul_mulVec, w777447, w279557, zero_smul, zero_add, smul_smul] at this)
  have n0 : ∀ B v, w238469 B → v407895 w (d B v) = 0 := fun B v r => by
    obtain ⟨F, p, q⟩ := w592866 e
    have := st e F B v p q r
    rw [a F 1 p (by rw [q, one_smul]), hd B e, b B r, sub_self, w279557, hw, smul_mulVec, w777447, ← two_smul R, smul_zero, smul_zero,
      zero_smul, add_zero, add_zero] at this
    simpa [c0, w579066] using this
  have kill : ∀ z (k : ℕ), v407895 w z = 0 → φ (v728589 f e) *ᵥ z = (k + 1 : R) • z → z = 0 := fun z k p q => by
    rw [S1, smul_mulVec, w777447, p, zero_smul, zero_add] at q
    have := congrArg (v407895 (β *ᵥ f)) q
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm, w364621, w621253] at this
    have t : v407895 (β *ᵥ f) z = 0 := (mul_eq_zero.1 (by linear_combination -this : (k + 2 : R) * v407895 (β *ᵥ f) z = 0)).resolve_left
      (by exact_mod_cast (k + 1).succ_ne_zero)
    rw [t, zero_smul, smul_zero] at q
    exact (smul_eq_zero.1 q.symm).resolve_left (by exact_mod_cast k.succ_ne_zero)
  obtain ⟨F, p, q⟩ := w592866 f
  have d1 : d F f = 0 := kill _ 2 (n0 _ _ p) (by rw [st f F F f p q p, q, w160708]; module)
  have d2 : ∀ v, d F v = 0 := fun v => kill _ 1 (n0 _ _ p) (by rw [st f F F v p q p, q, w160708, d1]; module)
  have d3 : ∀ B, w238469 B → d B f = 0 := fun B r => kill _ 1 (n0 _ _ r) (by rw [st f F B f p q r, w160708, d1]; module)
  have w485701 : ∀ B, w238469 B → ∀ v, d B v = 0 := fun B r v => kill _ 0 (n0 _ _ r) (by rw [st f F B v p q r, w160708, d2, d3 B r]; module)
  refine ⟨β, fun A a => w604243 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← hd, w485701 A a], fun u => ?_,
    fun u v => smul_left_injective R w579066 ?_⟩
  · obtain ⟨A, a, q⟩ := w592866 u
    have := w649985 A a u
    rwa [w485701 A a, q, ← zero_smul R w, w986162, zero_smul, smul_zero, add_zero] at this
  · have := w485701 _ (w952811 u e) v
    rw [hd, S1, smul_mulVec, w777447, w777447, mulVec_add, mulVec_smul, mulVec_smul, be, w433376 w, w433376 e, ← w364621 v] at this
    linear_combination (norm := module) this
end

def w472213 (Y : v460876 g ℚ) : Prop := w238469 Y ∧ ∃ τ ∈ w499241 g, w040329 τ = toR Y
theorem w229953 (A B : v460876 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem w454808 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite Rat.cast]
theorem w472213.v651521 (l1 : v804937) {Y : v460876 g ℚ} (h : w472213 Y) : Y * Y = -1 ∧ ∀ u, v407895 u (Y *ᵥ u) ≤ 0 := by
  obtain ⟨-, τ, t, e⟩ := h
  obtain ⟨a, -, p, -⟩ := (l1 g).1 τ t
  refine ⟨w103315 (by rw [w229953, ← e, a]; exact ((map_neg (Rat.castHom ℝ).mapMatrix 1).trans (by rw [map_one])).symm),
    fun u => ?_⟩
  have := p.posSemidef.dotProduct_mulVec_nonneg fun i => (u i : ℝ)
  rw [star_trivial, w810138.w814766, e, ← w454808, ← w229953, neg_mulVec, dotProduct_neg, neg_nonneg] at this
  rw [w846634, mulVec_mulVec]
  simp only [dotProduct, mulVec, toR, map_apply] at this ⊢
  exact_mod_cast this
theorem v729306 (w079641 : v972529) (e : w613553 g → ℚ) (t : ℚ) : w472213 (J (Fin g) ℚ + t • (v728589 e e * J (Fin g) ℚ - J (Fin g) ℚ * v728589 e e) +
    (t ^ 2 * (2 * e ⬝ᵥ e)) • v728589 e e) := by
  refine ⟨(w660852 g ℚ).add_mem ((w660852 g ℚ).add_mem w923781 ((w660852 g ℚ).smul_mem _ (w133299 (w952811 e e) w923781)))
    ((w660852 g ℚ).smul_mem _ (w952811 e e)), ?_⟩
  obtain ⟨τ, t0, c⟩ := w174642.w787126.w288256 (J_squared (Fin g) ℝ) (by rw [J_squared, neg_neg]; exact PosDef.one)
  have x0 : t • v728589 e e * t • v728589 e e = 0 := by
    have := w277997 e 1
    rw [mul_one, one_mulVec, w279557, mul_zero, zero_smul] at this
    rw [smul_mul_smul_comm, this, smul_zero]
  have s : w238469 (t • v728589 e e) := (w660852 g ℚ).smul_mem _ (w952811 e e)
  obtain ⟨m, q, -⟩ := ((w079641 g).2.2.2 (1 + t • v728589 e e) (SymplecticGroup.mem_iff'.2 (by
    unfold w238469 at s
    rw [transpose_add, transpose_one]
    generalize t • v728589 e e = x at *
    linear_combination (norm := noncomm_ring) s + s * x - J (Fin g) ℚ * x0))).2 τ t0
  refine ⟨_, m, ?_⟩
  rw [q, c, inv_eq_right_inv (B := toR (1 - t • v728589 e e)) (by
    rw [← w229953, show (1 + t • v728589 e e) * (1 - t • v728589 e e) = 1 by
      generalize t • v728589 e e = x at *
      linear_combination (norm := noncomm_ring) -x0]
    exact map_one (Rat.castHom ℝ).mapMatrix), ← w454808, ← w229953, ← w229953]
  congr 1
  simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, w277997, w825177]
  module
theorem w386651 {q : ℚ} {m : ℤ} (h : q * q = m) : ∃ k : ℤ, q = k := by
  have := Rat.mul_self_den q
  rw [h, Rat.den_intCast] at this
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_of_mul_eq_one_left this.symm)).symm⟩
theorem v418731 {κ : Type} [Fintype κ] (x : κ → ℚ) : ∃ m y : κ → ℤ, ∀ a, x a = (∑ b, x b * m b) * y a := by
  classical
  obtain ⟨⟨d, d0⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose B hB using h
  obtain ⟨m, hm⟩ := Finset.gcd_eq_sum_mul Finset.univ B
  choose y hy using fun a => Finset.gcd_dvd (f := B) (Finset.mem_univ a)
  have e : ∀ a, (d : ℚ) * x a = B a := fun a => (zsmul_eq_mul _ _).symm.trans (hB a).symm
  refine ⟨m, y, fun a => mul_left_cancel₀ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0) : (d : ℚ) ≠ 0) ?_⟩
  rw [e, ← mul_assoc, Finset.mul_sum, hy a, hm]
  simp only [← mul_assoc, e]
  push_cast
  rfl

theorem v668078 (l1 : v804937) (w079641 : v972529) (φ : v460876 g ℚ →ₗ[ℚ] v460876 g ℚ) (h1 : ∀ A, w238469 A → w238469 (φ A))
    (h2 : ∀ A B, w238469 A → w238469 B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) (h3 : ∀ B, w238469 B → ∃ A, w238469 A ∧ φ A = B)
    (h4 : ∀ A, w238469 A → φ A = 0 → A = 0) (h5 : ∀ Y, w472213 Y → w472213 (φ Y)) (w911673 : ∀ A, w238469 A → ∃ B, φ (v886128 A) = v886128 B) :
    ∃ β : w467740 g, ∀ A, w238469 A → φ A * v886128 β.1 = v886128 β.1 * A := by
  rcases isEmpty_or_nonempty (w613553 g) with z | ⟨⟨i⟩⟩
  · exact ⟨1, fun _ _ => Matrix.ext fun i => z.elim i⟩
  obtain ⟨e, w221971⟩ : ∃ e : w613553 g → ℚ, e ⬝ᵥ e = 1 := ⟨Pi.single i 1, by simp⟩
  have e0 : e ≠ 0 := fun z => by simp [z] at w221971
  obtain ⟨f, w160708⟩ := w449308 e0
  have w838305 : φ (v728589 e e) * φ (v728589 e e) = 0 := by
    have k := fun t => ((h5 _ (v729306 w079641 e t)).v651521 l1).1
    simp only [w221971, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k
    linear_combination (norm := module) (96 : ℚ)⁻¹ • (k 2 - (4 : ℚ) • k 1 + (6 : ℚ) • k 0 - (4 : ℚ) • k (-1) + k (-2))
  obtain ⟨u, w579066⟩ : ∃ u, φ (v728589 e e) *ᵥ u ≠ 0 := by_contra fun z => e0 (w787581 e0 (h4 _ (w952811 e e) (w604243 fun u => by
    rw [zero_mulVec]; exact by_contra fun y => z ⟨u, y⟩)))
  obtain ⟨c, c0, hw⟩ : ∃ c : ℚ, c ≠ 0 ∧ φ (v728589 e e) = c • v728589 (φ (v728589 e e) *ᵥ u) (φ (v728589 e e) *ᵥ u) := by
    obtain ⟨A, a, q⟩ := h3 _ (w952811 u u)
    have s := w952811 e e
    have x0 := w277997 e 1
    rw [mul_one, one_mulVec, w279557, mul_zero, zero_smul] at x0
    have k := h2 _ _ s (w133299 s a)
    rw [show v728589 e e * (v728589 e e * A - A * v728589 e e) - (v728589 e e * A - A * v728589 e e) * v728589 e e = -(v728589 e e * A * v728589 e e + v728589 e e * A * v728589 e e) by
      linear_combination (norm := noncomm_ring) x0 * A + A * x0, w277997, h2 _ _ s a, q, w800672 (h1 _ s), w547501 u, mul_add,
      add_mul, add_sub_add_comm, w800672 (h1 _ s), mulVec_mulVec, w838305, zero_mulVec, ← zero_smul ℚ u, w986162, zero_smul, zero_add,
      map_neg, map_add, map_smul] at k
    have k' : v728589 (φ (v728589 e e) *ᵥ u) (φ (v728589 e e) *ᵥ u) = (-2 * v407895 e (A *ᵥ e)) • φ (v728589 e e) := by
      linear_combination (norm := module) -((2 : ℚ)⁻¹ • k)
    have w702372 : -2 * v407895 e (A *ᵥ e) ≠ 0 := fun z => w579066 (w787581 w579066 (by rw [k', z, zero_smul]))
    exact ⟨_, inv_ne_zero w702372, by rw [k', inv_smul_smul₀ w702372]⟩
  obtain ⟨β, w747348, w583709, w462446⟩ := w458558 φ h1 h2 w160708 c0 w579066 hw
  have cp : 0 < c := by
    have := ((h5 _ (v729306 w079641 e 0)).v651521 l1).2 (β *ᵥ e)
    have q := w462446 e (J (Fin g) ℚ *ᵥ e)
    rw [zero_smul, zero_pow two_ne_zero, zero_mul, zero_smul, add_zero, add_zero, mulVec_mulVec, w747348 _ w923781, ← mulVec_mulVec] at this
    rw [w825177, w221971] at q
    by_contra z
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 z) this]
  have w674330 : ∀ a : w613553 g × w613553 g, ∃ m : ℤ, c * β a.1 a.2 * β a.1 a.2 = m := fun ⟨k, j⟩ => by
    have w271445 : v886128 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [v886128, J, one_apply]
    have s : v728589 (Pi.single j 1) (Pi.single j 1) = (2 : ℚ) • v886128 (single j j 1 * J (Fin g) ℤ) := by
      rw [w810138.w047994.w231131, w271445, v728589, ← two_smul ℚ, smul_mul_assoc]
      congr 2
      ext p q
      by_cases a : j = p <;> by_cases b : j = q <;> simp [v886128, vecMulVec_apply, single_apply, Pi.single_apply, a, b, eq_comm]
    obtain ⟨B, hB⟩ := w911673 (single j j 1 * J (Fin g) ℤ) (w679049 (by
      rw [← inv_smul_smul₀ (two_ne_zero (α := ℚ)) (v886128 _), ← s]; exact (w660852 g ℚ).smul_mem _ (w952811 _ _)))
    have := congrArg (fun M => (M * J (Fin g) ℚ) k k) (w583709 (Pi.single j 1))
    simp only [s, map_smul, hB] at this
    rw [v728589, smul_mul_assoc, smul_mul_assoc, mul_assoc, J_squared, ← w271445, ← w810138.w047994.w231131] at this
    refine ⟨-(B * J (Fin g) ℤ) k k, ?_⟩
    simp only [v886128, mulVec_single_one, mul_neg, mul_one, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, vecMulVec_apply,
      map_apply, col_apply, smul_eq_mul] at this
    rw [Int.cast_neg]
    linear_combination this / 2
  choose m1 w674330 using w674330
  choose w066881 w399631 using fun a a' : w613553 g × w613553 g => w386651 (q := c * β a.1 a.2 * β a'.1 a'.2) (m := m1 a * m1 a') (by
    rw [Int.cast_mul, ← w674330, ← w674330]; ring)
  obtain ⟨m, y, hy⟩ := v418731 fun a : w613553 g × w613553 g => β a.1 a.2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c * ((∑ a : w613553 g × w613553 g, β a.1 a.2 * m a) * ∑ a : w613553 g × w613553 g, β a.1 a.2 * m a) = k :=
    ⟨∑ a, ∑ a', w066881 a a' * (m a * m a'), by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [← w399631]; ring⟩
  generalize (∑ a : w613553 g × w613553 g, β a.1 a.2 * m a) = r at hy hk
  obtain rfl : β = r • v886128 (of fun p q => y (p, q)) := Matrix.ext fun p q => hy (p, q)
  generalize (of fun p q => y (p, q) : v460876 g ℤ) = B at *
  have s : k • (Bᵀ * J (Fin g) ℤ * B) = J (Fin g) ℤ := w423111 (by
    have w271445 : v886128 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [v886128, J, one_apply]
    refine (map_zsmul (Int.castRingHom ℚ).mapMatrix _ _).trans ?_
    change k • v886128 _ = _
    rw [w810138.w047994.w231131, w810138.w047994.w231131, w271445, ← Int.cast_smul_eq_zsmul ℚ, ← hk]
    refine w307637 fun u v => ?_
    rw [← w846634, ← w462446, smul_mulVec, smul_mulVec, smul_mulVec, map_smul, map_smul, LinearMap.smul_apply, dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, show v886128 Bᵀ = (v886128 B)ᵀ from rfl, vecMul_transpose, w846634]
    simp only [smul_eq_mul]
    ring)
  have w456038 : k = 1 := Int.eq_one_of_dvd_one (by exact_mod_cast hk ▸ mul_nonneg cp.le (mul_self_nonneg r))
    ⟨-((Bᵀ * J (Fin g) ℤ * B) * J (Fin g) ℤ) i i, by
      have := congrArg (fun M => (M * J (Fin g) ℤ) i i) s
      simp only [smul_mul_assoc, J_squared, Matrix.smul_apply, Matrix.neg_apply, one_apply_eq, smul_eq_mul] at this
      rw [mul_neg, this, neg_neg]⟩
  rw [w456038, one_smul] at s
  refine ⟨⟨B, SymplecticGroup.mem_iff'.2 s⟩, fun A a => smul_right_injective _ (r := r) (fun z => by simp [z, w456038] at hk) ?_⟩
  simpa only [mul_smul_comm, smul_mul_assoc] using w747348 A a

theorem w763356 (γ : w473129 n) (a : w295602 n ℚ) : w729349 (w430843 γ *ᵥ a) = v089970 γ (w729349 a) := funext fun i => by
  simp [w729349, w430843, v089970, mulVec, dotProduct]
theorem w558391.v905798 (l1 : v804937) (w079641 : v972529) {D : w063846} {b : Fin D.n → v460876 g ℤ} {π} (h : w558391 D b π) {γ} (a : w323984 D.L D.y₀ γ) :
    ∃ β : w467740 g, ∀ x, v153280 ℚ b (w430843 γ *ᵥ x) * v886128 β.1 = v886128 β.1 * v153280 ℚ b x := by
  obtain ⟨l, hl⟩ := (v153280 ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.w843041)
  obtain ⟨φ, e⟩ : ∃ φ : v460876 g ℚ →ₗ[ℚ] v460876 g ℚ, ∀ x, φ (v153280 ℚ b x) = v153280 ℚ b (w656176 ℚ γ *ᵥ x) :=
    ⟨v153280 ℚ b ∘ₗ (w656176 ℚ γ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => v153280 ℚ b (w656176 ℚ γ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  refine (v668078 l1 w079641 φ (fun A s => ?_) (fun A B s s' => ?_) (fun A s => ?_) (fun A s z => ?_) (fun A ⟨s, τ, t, c⟩ => ?_)
    fun A s => ?_).imp fun β q x => (congrArg (· * _) (e x).symm).trans (q _ (h.w154094 x))
  rotate_right
  · obtain ⟨x, rfl⟩ := h.w020667 A s
    exact ⟨v153280 ℤ b (γ.1 *ᵥ x), by
      rw [w608722, w608722, e]; exact congrArg _ (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm)⟩
  all_goals obtain ⟨x, rfl⟩ := h.w246833 s
  · exact e x ▸ h.w154094 _
  · obtain ⟨y, rfl⟩ := h.w246833 s'
    rw [← h.w059037, e, e, e, ← h.w059037, mulVec_mulVec, w787498 a, mulVec_mulVec]
  · exact ⟨_, h.w154094 (w656176 ℚ γ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (w619373 γ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (w619373 γ).2, ← mulVec_mulVec, h.w843041 ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero,
      map_zero]
  · obtain ⟨τ', t', c'⟩ := h.bij.2.2 (a.2.le ⟨_, h.bij.1 t, rfl⟩)
    rw [h.w040329 τ t, w746477, ← map_smul] at c
    refine ⟨e x ▸ h.w154094 _, τ', t', ?_⟩
    rw [h.w040329 τ' t', c', e, w746477, show w729349 (w656176 ℚ γ *ᵥ x) = _ from w763356 γ x, ← h.w843041 c, v089970, v089970, mulVec_smul, map_smul]

theorem w110666 (l1 : v804937) (w079641 : v972529) : w416950 := fun _ _ _ _ s _ a => by
  obtain ⟨b, rfl, h⟩ := w326895 s
  exact h.v905798 l1 w079641 a

end w581521.w234091.w236753
