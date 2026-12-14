import P.M93495

set_option autoImplicit false
noncomputable section
namespace w228282.w205746.I
open Matrix Complex w228282.w642562
open w230523 (v407895 w011396 v099498 w062698 w385834 w971331 w755921)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} {g r : ℕ}

theorem w761645 (a1 : w230523.v191352) (w142267 : w230523.w456837) : w418755 := fun ι _ _ E J θ g T ⟨s, _, q⟩ P => by
  by_contra! h
  obtain ⟨b, hb⟩ := Function.ne_iff.1 T.ne
  have k : ∀ y, w062698 E y θ ≠ 0 := fun y e => hb (by simpa [w062698, w335586] using congrFun e (b - y))
  refine (w142267 ι E J _ _ ((a1 ι E J).2.1 P θ T.w499379) ((a1 ι E J).2.1 (-P) θ T.w499379) fun x => ?_).elim (k _) (k _)
  have := q (x + P) (-(x + -P)) b (-b)
  rw [show (1 / 2 : ℝ) • (x + P + -(x + -P) + b + -b) = P by module, T.even, T.even] at this
  simp only [w062698, h, mul_zero, zero_mul, Finset.sum_const_zero] at this
  rw [w062698, w062698, mul_mul_mul_comm, (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (pow_ne_zero _ two_ne_zero))).resolve_right hb)).resolve_right hb, mul_zero]

theorem w493417 (T : w385834 E J θ) (y p : ι → ℝ) : w062698 E (-y) θ (-p) = w062698 E y θ p := by
  rw [w062698, w062698, ← neg_add, T.even, v407895, mulVec_neg, neg_dotProduct_neg, v407895]

def w916375 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
    (x : (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ)) : ℂ := w062698 E x.1 θ x.2.1 * exp (x.2.2 ⬝ᵥ S *ᵥ x.2.2)

theorem w404077 (T : w385834 E J θ) (Q : w971331 g E θ) (S : Matrix (Fin r) (Fin r) ℂ) : ∃ s : (ι → Fin 2) → ℂ,
    (∀ h, s h ^ 4 = 1) ∧ ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
      2 ^ g * (w916375 E θ S a * w916375 E θ S b * w916375 E θ S c * w916375 E θ S d) = ∑ h, s h * w230523.w221971 (v407895 E (w755921 h) y.1) *
        (w916375 E θ S (a + y + (w755921 h, 0)) * w916375 E θ S (b + y + (w755921 h, 0)) * w916375 E θ S (c + y + (w755921 h, 0)) *
          w916375 E θ S (d + y + (w755921 h, 0))) := by
  obtain ⟨s, s1, q⟩ := Q
  have : ∀ h, ∃ z : ℂ, z ^ 4 = 1 ∧ ∀ p, w062698 E (w755921 h) θ (-p) = z * w062698 E (w755921 h) θ p := fun h => by
    obtain ⟨z, w617143, e⟩ := w216860 T two_pos (fun i => -((h i : ℕ) : ℤ)) fun i => ((h i : ℕ) : ℤ)
    rw [show v099498 2 (fun i => -((h i : ℕ) : ℤ)) = -w755921 h from funext fun i => by simp [v099498, w755921, neg_div],
      show v099498 2 _ = w755921 h from funext fun i => by simp [v099498, w755921]; ring] at e
    exact ⟨z, w617143, fun p => by rw [← w493417 T, neg_neg, e]; rfl⟩
  choose z w617143 w020316 using this
  refine ⟨fun h => s h * z h ^ 3, fun h => by
    rw [mul_pow, pow_right_comm, w617143]; obtain e | e := s1 h <;> norm_num [e], ?_⟩
  rintro ⟨fa, pa, w845128⟩ ⟨fb, pb, w841755⟩ ⟨w249014, pc, w871141⟩ d ⟨w971534, w978985, my⟩ e
  obtain rfl : d = (-(fa + fb + w249014 + w971534 + w971534), -(pa + pb + pc + w978985 + w978985), -(w845128 + w841755 + w871141 + my + my)) := by
    rw [two_zsmul, add_right_comm, ← add_assoc] at e
    exact eq_neg_of_add_eq_zero_right e
  clear e
  obtain ⟨fd, h1⟩ : ∃ x, x = -(fa + fb + w249014 + w971534 + w971534) := ⟨_, rfl⟩
  obtain ⟨pd, h2⟩ : ∃ x, x = -(pa + pb + pc + w978985 + w978985) := ⟨_, rfl⟩
  have := q (pa + fa) (-(pb + fb)) (-(pc + w249014)) (-(pd + fd))
  rw [T.even, T.even, T.even,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) + -(pc + w249014) + -(pd + fd)) = pa + w978985 + (fa + w971534) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) - -(pc + w249014) - -(pd + fd)) = -(pb + w978985 + (fb + w971534)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) + -(pc + w249014) - -(pd + fd)) = -(pc + w978985 + (w249014 + w971534)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) - -(pc + w249014) + -(pd + fd)) = -(pd + w978985 + (fd + w971534)) by
      rw [h1, h2]; module] at this
  simp only [w020316] at this
  simp only [w916375, Prod.mk_add_mk, add_zero, ← h1, ← h2, w062698, w230523.w221971, add_assoc (_ + w978985),
    show ∀ a b x : ℂ, exp a * x * exp b = exp (a + b) * x from fun a b x => by rw [exp_add]; ring] at this ⊢
  rw [show ∀ x a b c d a' b' c' d' : ℂ, x * (a * a' * (b * b') * (c * c') * (d * d')) =
    a * b * c * d * (x * (a' * b' * c' * d')) by intros; ring, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show ∀ x s z a b c d a' b' c' d' : ℂ, x * (s * (a * a' * (z * (b * b')) * (z * (c * c')) * (z * (d * d')))) =
    x * a * b * c * d * (s * z ^ 3 * (a' * b' * c' * d')) by intros; ring,
    show ∀ x s a b c d a' b' c' d' : ℂ, s * x * (a * a' * (b * b') * (c * c') * (d * d')) =
    x * a * b * c * d * (s * (a' * b' * c' * d')) by intros; ring]
  simp only [← exp_add, h1, h2, v407895, mulVec_add, mulVec_neg, dotProduct_add, add_dotProduct, dotProduct_neg,
    neg_dotProduct]
  congr 2
  push_cast
  ring

theorem v812981 {Γ α : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t b} (p : w793557 ν t) {f : α → ℂ}
    (h : ∀ i, ν (f i) ≤ b) (s : Finset α) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ', mul_assoc]
    exact (p.2 _ _).trans (mul_le_mul' le_rfl (max_le ((h i).trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' p.1 _))) ih))

theorem w419095 : w375444 := fun ι _ _ E J θ g H n r v S c₀ T Q nz H0 n0 h0 Γ _ ν t p => by
  intro ψ
  obtain ⟨s, s1, q⟩ := w404077 T Q S
  have w314287 : 0 < 4 * H * n := by positivity
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  let em : (ι → ℤ) × (Fin r → ℤ) →+ (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ) := AddMonoidHom.mk'
    (fun a => (v099498 (4 * H * n) a.1, v *ᵥ w011396 a.2, fun j => (a.2 j : ℂ))) fun a b => Prod.ext (w989142 _ _ _) (Prod.ext
      ((congrArg (v *ᵥ ·) (funext fun j => Int.cast_add _ _)).trans (mulVec_add v (w011396 a.2) (w011396 b.2))) (funext fun j => Int.cast_add _ _))
  have w630743 : ∀ m, em ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) = (v099498 (4 * H) m, 0) := fun m =>
    Prod.ext ((congrArg (v099498 · (n • m)) (mul_comm _ n)).trans (w875652 n0 _ m)) (Prod.ext ((congrArg (v *ᵥ ·) (funext fun j => by simp [w011396])).trans
      (mulVec_zero _)) (funext fun j => by simp [em]))
  have w367541 : ∀ h : ι → Fin 2, v099498 (4 * H) ((2 * H : ℤ) • fun i => ((h i : ℕ) : ℤ)) = w755921 h := fun h => funext fun i => by
    have : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 H0.ne'
    simp only [v099498, w755921, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have w030712 : ∀ c : ι → Fin (4 * H), ((fun i => ((n * c i : ℕ) : ℤ), 0) : (ι → ℤ) × (Fin r → ℤ)) =
      (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) fun i => ((c i : ℕ) : ℤ) := fun c =>
    Prod.ext (funext fun i => by simp) (by simp)
  have u1 : ∀ a, v184954 E θ (4 * H * n) v S a = w916375 E θ S (em a) := fun _ => rfl
  have w780697 : ∀ a m, ∃ c, ν (v184954 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)) =
      ν (v184954 E θ (4 * H * n) v S (a + (fun i => ((n * (c : ι → Fin (4 * H)) i : ℕ) : ℤ), 0))) := fun a m => by
    have w064955 : (0 : ℤ) < (4 * H : ℕ) := by positivity
    obtain ⟨z, w617143, e⟩ := w216860 T w314287 (a.1 + n • m) fun i => -(m i / (4 * H : ℕ))
    refine ⟨fun i => ⟨(m i % (4 * H : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ w064955.ne')).2
      (Int.emod_lt_of_pos _ w064955)⟩, ?_⟩
    simp only [v184954, AddMonoidHom.smul_apply, AddMonoidHom.inl_apply, Prod.smul_mk, smul_zero, Prod.fst_add,
      Prod.snd_add, e, Pi.smul_apply, smul_eq_mul, map_mul, w645571 ν (by positivity) w617143, one_mul]
    congr 4
    ext i
    change a.1 i + n * m i + (4 * H * n : ℕ) * -(m i / (4 * H : ℕ)) = a.1 i + (n * (m i % (4 * H : ℕ)).toNat : ℕ)
    rw [Nat.cast_mul n, Int.toNat_of_nonneg (Int.emod_nonneg _ w064955.ne'), Nat.cast_mul _ n, Int.emod_def]
    ring
  have w991243 : ∀ c : ι → Fin (4 * H), v184954 E θ (4 * H * n) v S (0 + (fun i => ((n * c i : ℕ) : ℤ), 0)) =
      v510590 E θ (4 * H) 0 c := fun c => by rw [zero_add, u1, w030712, w630743]; simp [w916375, v510590]
  have u4 : ∀ a, ∃ m, v184954 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) ((2 * H : ℤ) • m)) ≠ 0 :=
    fun a => (nz ((em a).2.1 + (em a).1)).elim fun h hh => ⟨_, by
      rw [u1, map_add, w630743, w367541]
      simpa [w916375, w062698, w335586, add_assoc] using hh⟩
  have le : ∀ a m, ν (v184954 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) /
      v510590 E θ (4 * H) 0 c₀) ≤ ψ a := fun a m => by
    obtain ⟨c, e⟩ := w780697 a m
    rw [map_div₀, e, ← map_div₀]
    exact w393342 ν (fun c : ι → Fin (4 * H) => v184954 E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) /
      v510590 E θ (4 * H) 0 c₀) c
  refine ⟨⟨⟨one_le_mul_of_one_le_of_one_le (one_le_pow_of_one_le' p.1 _) (one_le_pow_of_one_le'
    ((map_one ν).ge.trans (w393342 ν ![1, 1 / 2] 0)) _), le_trans (by simp [w022064, h0]) (w393342 ν _ (c₀, c₀))⟩,
    fun a => by simp only [u1, map_neg, w916375, Prod.fst_neg, Prod.snd_neg, w493417 T, mulVec_neg, neg_dotProduct_neg],
    fun a b c d y e => ?_, le, fun a => (w460546 ν _ : ∃ c : ι → Fin (4 * H), ψ a = _).elim fun c e => ⟨_, by rw [← w030712 c]; exact e.symm⟩,
    w539718 fun c => w991243 c ▸ w393342 ν (w022064 _) (c, c₀), fun m => ?_⟩, fun a => (u4 a).elim fun m h =>
      ((zero_lt_iff.2 ((map_ne_zero ν).2 (div_ne_zero h h0))).trans_le (le a _)).ne'⟩
  · have := q (em a) (em b) (em c) (em d) (em y) (by simpa only [map_add, map_zsmul, map_zero] using congrArg em e)
    obtain ⟨h, -, hm⟩ := Finset.exists_max_image Finset.univ (fun h => ν (w916375 E θ S (em a + em y + (w755921 h, 0)) *
      w916375 E θ S (em b + em y + (w755921 h, 0)) * w916375 E θ S (em c + em y + (w755921 h, 0)) *
        w916375 E θ S (em d + em y + (w755921 h, 0)))) Finset.univ_nonempty
    refine ⟨fun i => ((h i : ℕ) : ℤ), ?_⟩
    simp only [← map_zsmul, u1, map_add, w630743, w367541, map_div₀, div_mul_div_comm, ← map_mul]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rw [(eq_inv_mul_iff_mul_eq₀ (pow_ne_zero g two_ne_zero)).2 this, map_mul, mul_right_comm, mul_comm, ← inv_pow,
      map_pow, ← one_div]
    refine mul_le_mul' ((v812981 p (fun h => ?_) _).trans_eq (congrArg (t ^ · * _) (by simp)))
      (pow_le_pow_left' (w393342 ν ![1, 1 / 2] 1) g)
    have r1 := w230523.D.w897423 E one_pos w314287 (fun i => ((h i : ℕ) : ℤ)) y.1
    rw [show v407895 E (v099498 1 _) _ / 2 = v407895 E (w755921 h) (em y).1 by
      simp [v407895, v099498, w755921, dotProduct, Finset.sum_div, em, div_mul_eq_mul_div]] at r1
    rw [map_mul, map_mul, w645571 ν four_ne_zero (s1 h), w645571 ν (by positivity) r1, one_mul, one_mul]
    exact hm h (Finset.mem_univ _)
  · obtain ⟨m', h⟩ := u4 ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)
    obtain ⟨c, e⟩ := w780697 0 (m + (2 : ℤ) • (H : ℤ) • m')
    rw [← map_add, mul_smul, ← map_ne_zero ν] at h
    rw [zero_add, w991243] at e
    refine ⟨(H : ℤ) • m', le_trans ?_ (mul_le_mul' (w393342 ν _ (c₀, c)) le_rfl)⟩
    rw [w022064, map_div₀, map_div₀, ← e, div_mul_div_cancel₀ h, div_self ((map_ne_zero ν).2 h0)]

end w228282.w205746.I
