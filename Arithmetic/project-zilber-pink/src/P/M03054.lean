import P.M43593

set_option autoImplicit false
noncomputable section
namespace w581521.Top.w959494
open Polynomial Finset Filter

variable {K N : Type} [Field K] [Field N] {ν : AbsoluteValue K ℝ} {r : ℕ} {a b u : K} {δ : ℝ}
def v879687 (ν : AbsoluteValue K ℝ) (f : N →+* K) : AbsoluteValue N ℝ where
  toFun x := ν (f x)
  map_mul' x y := by rw [map_mul, map_mul]
  nonneg' x := ν.nonneg _
  eq_zero' x := ν.eq_zero.trans (map_eq_zero f)
  add_le' x y := by simpa only [map_add] using ν.add_le (f x) (f y)
theorem w555455 (f : N →+* K) (x : N) : v879687 ν f x = ν (f x) := rfl
variable (w173738 : IsNonarchimedean ν)
include w173738
theorem w588229 (f : N →+* K) : IsNonarchimedean (v879687 ν f) := fun x y => by simpa only [w555455, map_add] using w173738 (f x) (f y)
theorem w042047 (h : ν a < δ) (k : ν b < δ) : ν (a + b) < δ := (w173738 a b).trans_lt (max_lt h k)
theorem w175868 (h : ν a < δ) (k : ν b < δ) : ν (a - b) < δ := sub_eq_add_neg a b ▸ w042047 w173738 h ((ν.map_neg b).trans_lt k)
theorem v568535 (h : ν a ≤ δ) (k : ν b ≤ δ) : ν (a - b) ≤ δ :=
  sub_eq_add_neg a b ▸ (w173738 a (-b)).trans (max_le h ((ν.map_neg b).trans_le k))
theorem w494963 (t : ℕ) : ν t ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.cast_succ]; exact (w173738 _ _).trans (max_le ih ν.map_one.le)
theorem w033074 (t : ℤ) : ν t ≤ 1 := by
  obtain ⟨s, rfl | rfl⟩ := Int.eq_nat_or_neg t <;> simpa using w494963 w173738 s
theorem v791575 (p : r.Prime) (h : ν r < 1) {t : ℤ} (c : ¬ (r : ℤ) ∣ t) : ν t = 1 := by
  obtain ⟨s, w, e⟩ := (Nat.prime_iff_prime_int.1 p).coprime_iff_not_dvd.2 c
  refine (w033074 w173738 t).eq_of_not_lt fun l => ?_
  have k : ∀ (s : ℤ) (x : K), ν x < 1 → ν (s * x) < 1 := fun s x l =>
    map_mul ν _ _ ▸ (mul_le_of_le_one_left (ν.nonneg x) (w033074 w173738 s)).trans_lt l
  have := w042047 w173738 (k s r h) (k w t l)
  rw [show (s : K) * r + w * t = 1 by exact_mod_cast congrArg (Int.cast : ℤ → K) e, map_one] at this
  exact this.false
theorem v547905 (h : ν u < 1) : ν (1 + u) = 1 := ((w173738 1 u).trans (max_le ν.map_one.le h.le)).eq_of_not_lt fun l => by
  have := w175868 w173738 l h
  rw [add_sub_cancel_right, map_one] at this
  exact this.false

theorem v989340 {F : Type} [Field F] [Algebra F K] [CharZero K] [FiniteDimensional F K] [IsGalois F K] (w575353 : r ≠ 0) (h : ν r < 1)
    (fx : ∀ σ : K ≃ₐ[F] K, (∀ x, ν (σ x) = ν x) → σ a = a) (e : 0 < δ) : ∃ b : F, ν (a - algebraMap F K b) < δ := by
  classical
  let w := fun σ : K ≃ₐ[F] K => v879687 ν (σ : K →+* K)
  have wr : ∀ σ, w σ r = ν r := fun σ => congrArg ν (map_natCast _ r)
  have rk : (r : K) ≠ 0 := Nat.cast_ne_zero.2 w575353
  obtain ⟨s, s1, hs⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv (ι := Set.range w) (v := Subtype.val)
    (by rintro ⟨_, σ, rfl⟩; exact ⟨r, rk, (wr σ).trans_ne h.ne⟩) (by
      rintro ⟨_, σ, rfl⟩ ⟨_, τ, rfl⟩ ne q
      obtain ⟨c, -, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 q
      have := congrFun hc r
      simp only [wr] at this
      obtain rfl := (Real.rpow_right_inj (ν.pos rk) h.ne).1 (this.trans (Real.rpow_one _).symm)
      exact ne (Subtype.ext (AbsoluteValue.ext fun x => (Real.rpow_one _).symm.trans (congrFun hc x)))) ⟨_, 1, rfl⟩
  replace s1 : 1 < ν s := s1
  have s0 : s ≠ 0 := ν.pos_iff.1 (one_pos.trans s1)
  let P := fun σ : K ≃ₐ[F] K => ∀ x, ν (σ x) = ν x
  let q := fun σ => if P σ then s⁻¹ else σ s
  have w087246 : ∀ σ, ν (q σ) < 1 := fun σ => by
    by_cases c : P σ
    · simp only [q, if_pos c, map_inv₀]; exact inv_lt_one_of_one_lt₀ s1
    · simp only [q, if_neg c]
      exact hs ⟨_, σ, rfl⟩ fun z => c fun x => congrArg (fun v : Set.range w => v.1 x) z
  have d0 : ((univ.filter P).card : K) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨1, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩)
  have e' := mul_pos e (ν.pos d0)
  obtain ⟨k, w450000, hk⟩ := ((eventually_ne_atTop 0).and (eventually_all.2 fun σ : K ≃ₐ[F] K =>
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (ν.nonneg _) (w087246 σ)).mul_const (ν (σ a))).eventually_lt_const
      ((zero_mul _).trans_lt e'))).exists
  have o : ∀ σ, ν (1 + q σ ^ k) = 1 := fun σ => v547905 w173738 (map_pow ν _ _ ▸ pow_lt_one₀ (ν.nonneg _) (w087246 σ) w450000)
  have t : ∀ σ, ν ((if P σ then a else 0) - σ (s ^ k / (1 + s ^ k) * a)) = ν (q σ) ^ k * ν (σ a) := fun σ => by
    have o := o σ
    by_cases c : P σ
    · simp only [q, if_pos c] at o ⊢
      have z : 1 + s⁻¹ ^ k ≠ 0 := ν.ne_zero_iff.1 (o.trans_ne one_ne_zero)
      have y : s ^ k / (1 + s ^ k) = 1 - s⁻¹ ^ k / (1 + s⁻¹ ^ k) := by
        rw [one_sub_div z, add_sub_cancel_right, ← mul_div_mul_left 1 _ (pow_ne_zero k s0), mul_add, ← mul_pow,
          mul_inv_cancel₀ s0, one_pow, mul_one, add_comm]
      rw [y, sub_mul, one_mul, map_sub σ, fx σ c, sub_sub_cancel, c, map_mul, map_div₀, o, div_one, map_pow]
    · simp only [q, if_neg c] at o ⊢
      rw [zero_sub, ν.map_neg, map_mul σ, map_div₀ σ, map_add σ, map_one σ, map_pow σ, map_mul, map_div₀, o, div_one, map_pow]
  refine ⟨Algebra.trace F K (s ^ k / (1 + s ^ k) * a) / (univ.filter P).card, lt_of_mul_lt_mul_right ?_ (ν.pos d0).le⟩
  rw [← map_mul, map_div₀, map_natCast, sub_mul, div_mul_cancel₀ _ d0, trace_eq_sum_automorphisms, mul_comm a, ← nsmul_eq_mul,
    ← sum_const, sum_filter, ← sum_sub_distrib]
  exact sum_induction _ (fun x => ν x < _) (fun _ _ => w042047 w173738) (ν.map_zero.trans_lt e') fun σ _ => (t σ).trans_lt (hk σ)

theorem w050328 (p : r.Prime) (h : ν r < 1) (σ : K →+* K) (iso : ∀ x, ν (σ x) = ν x) {f : ℤ[X]} (w097175 : f.Monic)
    (d : f.natDegree < r) (ha : aeval a f = 0) (fb : σ b = b) : ν (σ a - a) ≤ ν (σ a - a - b) := le_of_not_gt fun l => by
  obtain ⟨x, hx⟩ : ∃ x, x = σ a - a := ⟨_, rfl⟩
  rw [← hx] at l
  have l1 : ν (σ x - x) < ν x := by
    have := w175868 w173738 ((iso _).trans_lt l) l
    rwa [map_sub σ, fb, sub_sub_sub_cancel_right] at this
  have I : ∀ i : ℕ, aeval (σ^[i] a) f = 0 ∧ ν (σ^[i] a - a - i * x) < ν x := fun i => by
    induction i with
    | zero => exact ⟨ha, by simpa using (ν.nonneg _).trans_lt l⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(aeval_algHom_apply σ.toIntAlgHom _ f).trans (by rw [ih.1, map_zero]), ?_⟩
      have := w042047 w173738 ((iso _).trans_lt ih.2) (((map_mul ν (i : K) _).trans_le
        (mul_le_of_le_one_left (ν.nonneg _) (w494963 w173738 i))).trans_lt l1)
      rw [map_sub σ, map_sub σ, map_mul σ, map_natCast, eq_add_of_sub_eq hx.symm] at this
      exact (congrArg ν (by push_cast; ring)).trans_lt this
  refine (w097175.map (algebraMap ℤ K)).ne_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin r => σ^[i] a)
    (fun i j (e : σ^[i] a = σ^[j] a) => by_contra fun ne => ?_) (fun i => (eval_map_algebraMap _ _).trans (I i).1)
    (by rw [w097175.natDegree_map, Fintype.card_fin]; exact d))
  have := w175868 w173738 (I j).2 (I i).2
  rw [e, sub_sub_sub_cancel_left, ← sub_mul, map_mul, show ((i : ℕ) : K) - (j : ℕ) = (((i : ℕ) - (j : ℕ) : ℤ) : K) by push_cast; rfl,
    v791575 w173738 p h fun c => ne (Fin.ext (by have := Int.eq_zero_of_abs_lt_dvd c (abs_lt.2 (by omega)); omega)), one_mul] at this
  exact this.false

end w581521.Top.w959494
