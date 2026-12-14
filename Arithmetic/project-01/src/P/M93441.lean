import Mathlib
set_option autoImplicit false

namespace w341306.w805095
open IsDedekindDomain Matrix NumberField Module
open scoped nonZeroDivisors

section
variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {B : ℝ}

theorem v108557 {T : R} (hT : T ≠ 0) (v : HeightOneSpectrum R) :
    ∃ u : R, v.valuation K (algebraMap R K u) = 1 ∧ ∀ w : HeightOneSpectrum R, w ≠ v → w.valuation K (algebraMap R K u) ≤ w.valuation K (algebraMap R K T) := by
  classical
  have one : ∀ (w : HeightOneSpectrum R) (a : R), a ∉ w.asIdeal → w.valuation K (algebraMap R K a) = 1 := fun w a h =>
    (w.valuation_le_one a).eq_of_not_lt fun l => h ((w.valuation_lt_one_iff_mem a).1 l)
  have := v.isMaximal
  obtain ⟨Q, h1, h2⟩ := Ideal.eq_prime_pow_mul_coprime (mt Ideal.span_singleton_eq_bot.1 hT) v.asIdeal
  obtain ⟨u, u1, w780697⟩ := SetLike.not_le_iff_exists.1 fun l : Q ≤ v.asIdeal => v.isPrime.ne_top ((sup_eq_left.2 l).symm.trans h1)
  refine ⟨u, one v u w780697, fun w n => ?_⟩
  obtain ⟨p, p1, p2⟩ := SetLike.not_le_iff_exists.1 fun l : v.asIdeal ≤ w.asIdeal => n (HeightOneSpectrum.ext (this.eq_of_le w.isPrime.ne_top l).symm)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 (h2.ge (Ideal.mul_mem_mul (Ideal.pow_mem_pow p1 _) u1))
  have e := congrArg (fun x => w.valuation K (algebraMap R K x)) ha
  simp only [map_mul, map_pow, one w p p2, one_pow, one_mul] at e
  rw [e]
  exact mul_le_of_le_one_right' (w.valuation_le_one a)

omit [IsDedekindDomain R] in
theorem lead [IsDomain R] (hB : ∀ J : Ideal R, J ≠ ⊥ → ∃ x ∈ J, ∃ β : ℕ, 0 < β ∧ (β : ℝ) ≤ B ∧ ∀ z ∈ J, x ∣ β * z) (I : Submodule R K) {t : R} (ht : t ≠ 0)
    (h1 : algebraMap R K t ∈ I) (h2 : ∀ z ∈ I, ∃ a : R, algebraMap R K a = t • z) : ∃ x ∈ I, ∃ β : ℕ, 0 < β ∧ (β : ℝ) ≤ B ∧ ∀ z ∈ I, ∃ a : R, β • z = a • x := by
  obtain ⟨x, ⟨y, hy, e⟩, β, w277002, w747348, h⟩ := hB ((I.map (t • LinearMap.id)).comap (Algebra.linearMap R K)) ((Submodule.ne_bot_iff _).2
    ⟨t * t, ⟨_, h1, by simp [Algebra.smul_def]⟩, mul_ne_zero ht ht⟩)
  refine ⟨y, hy, β, w277002, w747348, fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := h2 z hz
  obtain ⟨c, hc⟩ := h a ⟨z, hz, ha.symm⟩
  have e' : t • y = algebraMap R K x := e
  have q := congrArg (algebraMap R K) hc
  rw [map_mul, map_mul, ha, ← e', map_natCast, Algebra.smul_def, Algebra.smul_def] at q
  refine ⟨c, mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht) ?_⟩
  rw [nsmul_eq_mul, Algebra.smul_def]
  linear_combination q

omit [IsDedekindDomain R] in
theorem w881442 [IsDomain R] (hB : ∀ J : Ideal R, J ≠ ⊥ → ∃ x ∈ J, ∃ β : ℕ, 0 < β ∧ (β : ℝ) ≤ B ∧ ∀ z ∈ J, x ∣ β * z) {n : ℕ} (Λ : Submodule R (Fin n → K)) {t : R} (ht : t ≠ 0)
    (h1 : ∀ j, Pi.single j (algebraMap R K t) ∈ Λ) (h2 : ∀ z ∈ Λ, ∀ i, ∃ a : R, algebraMap R K a = t • z i) :
    ∃ (y : Fin n → Fin n → K) (b : ℕ), (∀ k, y k ∈ Λ) ∧ 0 < b ∧ (b : ℝ) ≤ B ^ n ∧ ∀ x ∈ Λ, b • x ∈ Submodule.span R (Set.range y) := by
  have ex : ∀ k : Fin n, ∃ y ∈ Λ, (∀ i < k, y i = 0) ∧ ∃ β : ℕ, 0 < β ∧ (β : ℝ) ≤ B ∧ ∀ z ∈ Λ, (∀ i < k, z i = 0) → ∃ a : R, β • z k = a • y k := fun k => by
    obtain ⟨_, ⟨y, hy, rfl⟩, β, w277002, w747348, h⟩ := lead hB ((Λ ⊓ Submodule.pi (Set.Iio k) fun _ => ⊥).map (LinearMap.proj k)) ht
      ⟨_, ⟨h1 k, fun i hi => Pi.single_eq_of_ne (ne_of_lt hi) _⟩, Pi.single_eq_same _ _⟩ (by rintro _ ⟨z, hz, rfl⟩; exact h2 z hz.1 k)
    exact ⟨y, hy.1, hy.2, β, w277002, w747348, fun z a b => h _ ⟨z, ⟨a, b⟩, rfl⟩⟩
  choose y w223984 y2 β w277002 w747348 h using ex
  have ind : ∀ j ≤ n, ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ B ^ j ∧ ∀ x ∈ Λ, (∀ i : Fin n, i + j < n → x i = 0) → b • x ∈ Submodule.span R (Set.range y) := fun j hj => by
    induction j with
    | zero => exact ⟨1, one_pos, by simp, fun x _ z => by rw [show x = 0 from funext fun i => z i i.2, smul_zero]; exact Submodule.zero_mem _⟩
    | succ j ih =>
      obtain ⟨b, c0, c1, hb⟩ := ih (by omega)
      obtain ⟨k, hk⟩ : ∃ k : Fin n, k + (j + 1) = n := ⟨⟨n - (j + 1), by omega⟩, Nat.sub_add_cancel hj⟩
      refine ⟨b * β k, Nat.mul_pos c0 (w277002 k), ?_, fun x hx z => ?_⟩
      · rw [Nat.cast_mul, pow_succ]
        exact mul_le_mul c1 (w747348 k) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans c1)
      have z' : ∀ i < k, x i = 0 := fun i hi => z i (by have := Fin.lt_def.1 hi; omega)
      obtain ⟨a, ha⟩ := h k x hx z'
      have m := hb (β k • x - a • y k) (Λ.sub_mem (nsmul_mem hx _) (Λ.smul_mem a (w223984 k))) fun i hi => by
        rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
        rcases (show i ≤ k from Fin.le_def.2 (by omega)).eq_or_lt with e | l
        · rw [e, ha, sub_self]
        · rw [z' i l, y2 k i l, smul_zero, smul_zero, sub_self]
      rw [mul_nsmul', ← sub_add_cancel (β k • x) (a • y k), nsmul_add]
      exact Submodule.add_mem _ m (nsmul_mem (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self k))) _)
  obtain ⟨b, c0, c1, hb⟩ := ind n le_rfl
  exact ⟨y, b, w223984, c0, c1, fun x hx => hb x hx fun i hi => by omega⟩

theorem v569708 [CharZero K] (hB : ∀ J : Ideal R, J ≠ ⊥ → ∃ x ∈ J, ∃ β : ℕ, 0 < β ∧ (β : ℝ) ≤ B ∧ ∀ z ∈ J, x ∣ β * z) {n : ℕ} (S : Finset (HeightOneSpectrum R))
    (g : HeightOneSpectrum R → GL (Fin n) K) (hg : ∀ v ∉ S, g v = 1) : ∃ (γ : GL (Fin n) K) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ B ^ n ∧ ∀ (v : HeightOneSpectrum R) i j,
      v.valuation K (((g v)⁻¹ * γ).val i j) ≤ 1 ∧ v.valuation K ((b : K) * (γ⁻¹ * g v).val i j) ≤ 1 := by
  obtain ⟨t, t0, ht⟩ : ∃ t : R, t ≠ 0 ∧ ∀ (v w : HeightOneSpectrum R) i j, w.valuation K (algebraMap R K t * (g v).val i j) ≤ 1 ∧ w.valuation K (algebraMap R K t * (g v)⁻¹.val i j) ≤ 1 := by
    obtain ⟨t, h⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ fun p : Option S × Bool × Fin n × Fin n =>
      (cond p.2.1 (p.1.elim 1 fun v => g v) (p.1.elim 1 fun v => g v)⁻¹ : GL (Fin n) K).val p.2.2.1 p.2.2.2
    have k : ∀ (w : HeightOneSpectrum R) (x : K), IsLocalization.IsInteger R ((t : R) • x) → w.valuation K (algebraMap R K t * x) ≤ 1 := fun w x ⟨a, e⟩ => by
      rw [← Algebra.smul_def, ← e]
      exact w.valuation_le_one a
    refine ⟨t, nonZeroDivisors.coe_ne_zero t, fun v w i j => ?_⟩
    by_cases m : v ∈ S
    · exact ⟨k w _ (h (some ⟨v, m⟩, true, i, j)), k w _ (h (some ⟨v, m⟩, false, i, j))⟩
    · rw [hg v m]
      exact ⟨k w _ (h (none, true, i, j)), k w _ (h (none, false, i, j))⟩
  let Λ : Submodule R (Fin n → K) :=
    { carrier := {x | ∀ (v : HeightOneSpectrum R) i, v.valuation K (((g v)⁻¹.val *ᵥ x) i) ≤ 1}
      add_mem' := fun {x y} a b v i => by
        rw [mulVec_add]
        exact Valuation.map_add_le _ (a v i) (b v i)
      zero_mem' := fun v i => by simp
      smul_mem' := fun c x a v i => by
        rw [mulVec_smul, Pi.smul_apply, Algebra.smul_def, map_mul]
        exact mul_le_one' (v.valuation_le_one c) (a v i) }
  have h1 : ∀ j, Pi.single j (algebraMap R K t) ∈ Λ := fun j v i => by
    rw [show ((g v)⁻¹.val *ᵥ Pi.single j (algebraMap R K t)) i = algebraMap R K t * (g v)⁻¹.val i j from (dotProduct_single _ _ _).trans (mul_comm _ _)]
    exact (ht v v i j).2
  obtain ⟨y, b, w223984, w277002, w747348, hb⟩ := w881442 hB Λ t0 h1 fun z hz i => HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun v => by
    have e : z = (g v).val *ᵥ ((g v)⁻¹.val *ᵥ z) := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    rw [congrFun e i, Algebra.smul_def, mulVec, dotProduct, Finset.mul_sum]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [← mul_assoc, map_mul]
    exact mul_le_one' (ht v v i l).1 (hz v l)
  have hb' : ∀ x ∈ Λ, ∃ a : Fin n → R, (of fun i k => y k i) *ᵥ (fun k => algebraMap R K (a k)) = (b : K) • x := fun x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hb x hx)
    refine ⟨a, funext fun i => ?_⟩
    have e := congrFun ha i
    rw [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul] at e
    rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, Algebra.smul_def, mul_comm]
    rfl
  have n0 : (b : K) * algebraMap R K t ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 w277002.ne') ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 t0)
  choose a ha using fun j => hb' _ (h1 j)
  have inv : (of fun i k => y k i) * (((b : K) * algebraMap R K t)⁻¹ • of fun k j => algebraMap R K (a j k)) = 1 := by
    ext i j
    have e : ((of fun i k => y k i) * of fun k j => algebraMap R K (a j k) : Matrix (Fin n) (Fin n) K) i j = _ := congrFun (ha j) i
    rw [Matrix.mul_smul, Matrix.smul_apply, e, Pi.smul_apply, one_apply, Pi.single_apply]
    split_ifs
    · exact inv_mul_cancel₀ n0
    · rw [smul_zero, smul_zero]
  obtain ⟨γ, hγ⟩ : ∃ γ : GL (Fin n) K, γ.val = of fun i k => y k i := ⟨⟨_, _, inv, mul_eq_one_comm.1 inv⟩, rfl⟩
  refine ⟨γ, b, w277002, w747348, fun v i j => ⟨?_, ?_⟩⟩
  · rw [Units.val_mul, hγ]
    exact w223984 j v i
  obtain ⟨u, u1, w780697⟩ := v108557 (K := K) (mul_ne_zero t0 t0) v
  obtain ⟨c, hc⟩ := hb' (algebraMap R K u • fun l => (g v).val l j) fun w l => by
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    by_cases e : w = v
    · have q : ((g v)⁻¹.val *ᵥ fun l => (g v).val l j) l = (1 : Matrix (Fin n) (Fin n) K) l j := congrFun (congrFun (g v).inv_mul l) j
      rw [e, u1, one_mul, q, one_apply]
      split_ifs <;> simp
    · refine (mul_le_mul' (w780697 w e) le_rfl).trans ?_
      rw [← map_mul, mulVec, dotProduct, Finset.mul_sum]
      refine Valuation.map_sum_le _ fun m _ => ?_
      rw [map_mul (algebraMap R K), mul_mul_mul_comm, map_mul]
      exact mul_le_one' (ht w w l m).2 (ht v w m j).1
  have e := congrFun (congrArg (γ⁻¹.val *ᵥ ·) hc) i
  simp only [← hγ] at e
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec, smul_comm, mulVec_smul, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at e
  have l : v.valuation K (algebraMap R K (c i)) ≤ 1 := v.valuation_le_one (c i)
  have e' : algebraMap R K (c i) = algebraMap R K u * ((b : K) * (γ⁻¹ * g v).val i j) := e
  rwa [e', map_mul, u1, one_mul] at l
end

theorem v952775 {s r : ℕ} {D : ℝ} (hs : s ≤ r) (d1 : 1 ≤ D) : (4 / Real.pi) ^ s * ((r.factorial : ℝ) / (r : ℝ) ^ r * √D) ≤ 2 ^ r * D :=
  mul_le_mul ((pow_le_pow_left₀ (by positivity) ((div_le_iff₀ Real.pi_pos).2 (show (4 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])) _).trans (pow_le_pow_right₀ one_le_two hs))
    ((mul_le_of_le_one_left (Real.sqrt_nonneg _) (div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_le_pow _) (by positivity))).trans
      (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)) (by positivity) (by positivity)

theorem w410811 (K : Type) [Field K] [NumberField K] (J : Ideal (𝓞 K)) (w513829 : J ≠ ⊥) :
    ∃ x ∈ J, ∃ β : ℕ, 0 < β ∧ (β : ℝ) ≤ 2 ^ finrank ℚ K * |(discr K : ℝ)| ∧ ∀ z ∈ J, x ∣ β * z := by
  obtain ⟨J', rfl⟩ : ∃ J' : (Ideal (𝓞 K))⁰, J'.1 = J := ⟨⟨J, mem_nonZeroDivisors_of_ne_zero w513829⟩, rfl⟩
  obtain ⟨I, h1, h2⟩ := exists_ideal_in_class_of_norm_le (ClassGroup.mk0 J')⁻¹
  obtain ⟨x, -, e⟩ := ClassGroup.mk0_eq_mk0_inv_iff.1 h1
  have e' : I.1 * J'.1 = Ideal.span {x} := e
  have d1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have c := InfinitePlace.card_add_two_mul_card_eq_rank K
  have m1 : x ∈ I.1 * J'.1 := by
    rw [e']
    exact Ideal.mem_span_singleton_self x
  refine ⟨x, (Ideal.mul_le_inf (I := I.1) (J := J'.1) m1).2, Ideal.absNorm I.1, Ideal.absNorm_pos_of_nonZeroDivisors I, h2.trans (v952775 (by omega) d1), fun z hz => ?_⟩
  rw [← Ideal.mem_span_singleton, ← e']
  exact Ideal.mul_mem_mul (Ideal.absNorm_mem I.1) hz

theorem bound (n r : ℕ) {D : ℝ} (h : 1 ≤ D) : (2 ^ r * D) ^ n ≤ ((2 ^ r) ^ n + n : ℕ) * D ^ ((2 ^ r) ^ n + n) := by
  rw [mul_pow]
  exact mul_le_mul (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) (pow_le_pow_right₀ h (Nat.le_add_left _ _)) (by positivity) (by positivity)

end w341306.w805095
