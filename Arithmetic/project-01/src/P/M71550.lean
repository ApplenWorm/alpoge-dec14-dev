import P.M42181
import P.M08941

namespace w826873

open RealInnerProductSpace Module Matrix

def w991189 (t : ℕ) : ℕ := (t.factorial * (t * t + 1) ^ t).factorial

def w190135 (t : ℕ) : ℕ := (2 * t * (t + 2) ^ t + 1) ^ t

def w532063 (t : ℕ) : ℕ := 2 * w190135 t * (w190135 t).factorial

def w332908 (t : ℕ) : ℕ :=
  t.factorial * (w532063 t * (t * (w991189 t * (w532063 t * (t + 2) ^ t) * (t + 2) ^ t)) + 1) ^ t

private theorem w536565 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_contra! c
  nlinarith

namespace v415492

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : v415492 R V} {t : ℕ}

variable (F) in
def w179268 (t : ℕ) : Prop := ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ AddSubgroup.closure {b | ‖F.embed b‖ ≤ t}

theorem v846831 : v604456 F.embed := fun a ha => by
  obtain ⟨z, hz⟩ := F.integral a a
  have h0 : 0 < ‖F.embed a‖ := norm_pos_iff.2 ((map_ne_zero_iff _ F.injective).2 ha)
  rw [real_inner_self_eq_norm_sq] at hz
  have h1 : 0 < z := Int.cast_pos.1 (hz ▸ pow_pos h0 2)
  rw [← one_le_sq_iff₀ h0.le, hz]
  exact_mod_cast h1

theorem w179268.v509008 (h : F.w179268 t) (f : R →+ V) {W : Submodule ℝ V} (hf : ∀ b, ‖F.embed b‖ ≤ t → f b ∈ W) (a : R) :
    f a ∈ W := by
  obtain ⟨n, n₀, hn⟩ := h a
  have e : f (n • a) ∈ W := (AddSubgroup.closure_le (W.toAddSubgroup.comap f)).2 hf hn
  rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, W.smul_mem_iff (Nat.cast_ne_zero.2 n₀)] at e

variable [FiniteDimensional ℝ V]

theorem w179268.w326537 (h : F.w179268 t) (ht : finrank ℝ V ≤ t) (φ : R →+ ℤ) :
    ∃ χ, ∀ a, ⟪F.embed a, F.embed χ⟫ = w991189 t * φ a := by
  classical
  obtain ⟨κ, b, -, hs, hi⟩ := exists_linearIndependent' ℝ fun b : {b // ‖F.embed b‖ ≤ t} => F.embed b
  have := hi.finite
  have := Fintype.ofFinite κ
  have basis : w654520 F.embed (fun k => (b k).1) t :=
    ⟨hi, h.v509008 _ fun c hc => hs.ge (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩), fun k => (b k).2⟩
  obtain ⟨c, hc, -⟩ := basis.w887413 v846831 le_rfl
  choose g hg using F.integral
  obtain ⟨G, hG⟩ := w976084 (G := of fun i j => g (b i) (b j)) (X := t * t)
    (fun e => det_gram_ne_zero_iff_linearIndependent.2 hi <| by
      rw [← Int.cast_eq_zero (α := ℝ), Int.cast_det] at e
      exact (congrArg det (Matrix.ext fun i j => hg _ _)).trans e)
    (fun i j => by
      rw [← Int.cast_le (R := ℝ), Int.cast_abs, of_apply, ← hg]
      push_cast
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (b i).2 (b j).2 (norm_nonneg _) t.cast_nonneg))
    (hi.fintype_card_le_finrank.trans ht)
  refine ⟨∑ j, ((fun i => φ (b i)) ᵥ* G) j • (b j).1, fun a => ?_⟩
  generalize hχ : F.embed (∑ j, ((fun i => φ (b i)) ᵥ* G) j • (b j).1) = χ
  have on : ∀ m, ⟪F.embed (b m), χ⟫ = w991189 t * φ (b m) := fun m => by
    have e := congrFun (vecMul_vecMul (fun i => φ (b i)) G (of fun i j => g (b i) (b j))) m
    rw [hG, vecMul_smul, vecMul_one, Pi.smul_apply, nsmul_eq_mul] at e
    rw [← Int.cast_natCast (w991189 t), ← Int.cast_mul, w991189, ← e, ← hχ, real_inner_comm, map_sum,
      sum_inner, vecMul, dotProduct, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hg, Int.cast_mul, of_apply]
  generalize (2 * Fintype.card κ * t + 1) ^ Fintype.card κ = n at hc
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) ?_
  rw [← real_inner_smul_left, Nat.cast_smul_eq_nsmul, ← map_nsmul, mul_left_comm, ← Int.cast_natCast n.factorial,
    ← Int.cast_mul, ← nsmul_eq_mul n.factorial, ← map_nsmul, hc, map_sum, map_sum, sum_inner, Int.cast_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, on, smul_eq_mul, Int.cast_mul,
      mul_left_comm]

theorem w179268.v059528 (h : F.w179268 t) (ht : finrank ℝ V ≤ t) (M : Submodule R R) :
    ∃ (r n : ℕ) (x : Fin r → M) (c : M →+ Fin r → ℤ), r ≤ t ∧ n ≠ 0 ∧ Function.Injective c ∧
      (∀ k, c (x k) = Pi.single k (n : ℤ)) ∧
        ∀ (a : R) k l, |(c (a • x k) l : ℝ)| ≤ w532063 t * (t + 2) ^ t * ‖F.embed a‖ := by
  obtain ⟨ι, r, x, hr, hA, hι, basis⟩ := w748934 (A := fun (a : R) (m : M) => a • m) (B := F.action)
    (fun a => ⟨_, F.w873740 a⟩) ht
    (fun W hW a v w573381 => h.v509008 ((LinearMap.applyₗ v).toAddMonoidHom.comp F.action) (fun b hb => hW b
      (fun u => (F.w084997 b u).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) v w573381) a)
    (ι := F.embed.comp M.subtype.toAddMonoidHom) (fun a m => F.w600998 a m)
    fun m hm => v846831 _ (mt Submodule.coe_eq_zero.1 hm)
  obtain ⟨c, c1, c2, w915672⟩ := basis.w887413 hι (K := w190135 t) <| by
    rw [Fintype.card_fin, w190135]
    gcongr
    omega
  refine ⟨r, _, x, c, hr, Nat.factorial_ne_zero _, (injective_iff_map_eq_zero c).2 fun m hm => ?_, c2, fun a k l => ?_⟩
  · by_contra m₀
    have e := congrArg ι (c1 m)
    simp only [hm, Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, map_nsmul] at e
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at e
    have := hι m m₀
    rw [e, norm_zero] at this
    linarith
  · refine (w915672 _ l).trans ?_
    rw [hA, mul_assoc (w532063 t : ℝ), mul_comm _ ‖F.embed a‖]
    refine mul_le_mul_of_nonneg_left ((F.w084997 _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast basis.short k) (norm_nonneg _)

theorem w179268.w303876 (h : F.w179268 t) (ht : finrank ℝ V ≤ t) {e : R} (he : e * e = e) :
    ∃ (r : ℕ) (x : Fin r → R) (w : R), (∀ k, x k * e = x k) ∧
      w * ∑ k, F.adjoint (x k) * x k = (w332908 t).factorial • e := by
  let M : Submodule R R := LinearMap.eqLocus (LinearMap.toSpanSingleton R R e) LinearMap.id
  let u : M := ⟨e, he⟩
  have hu : ∀ m : M, (m : R) • u = m := fun m => Subtype.ext m.2
  obtain ⟨r, n, x, c, hr, n₀, hc, c1, c2⟩ := h.v059528 ht M
  choose χ hχ using fun l => h.w326537 ht
    (((Pi.evalAddMonoidHom _ l).comp c).comp (LinearMap.toSpanSingleton R M u).toAddMonoidHom)
  replace hχ : ∀ l (m : M), ⟪F.embed m, F.embed (χ l)⟫ = w991189 t * c m l := fun l m =>
    (hχ l m).trans (congrArg (fun y => (w991189 t : ℝ) * c y l) (hu m))
  set s : M := ∑ k, F.adjoint (x k) • x k with hs
  have expand : ∀ a : R, a • s = ∑ k, (a * F.adjoint (x k)) • x k := fun a => by
    simp only [hs, Finset.smul_sum, mul_smul]
  have linear : ∀ z : Fin r → ℤ, c ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => c (χ l • s) := fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ w991189 t * (w532063 t * (t + 2) ^ t) :=
    fun l k => by
      refine w536565 (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.w830272, mul_assoc (w991189 t : ℝ)]
      exact (hχ l (_ • x k)).trans_le (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (c2 _ k l)) (Nat.cast_nonneg _))
  obtain ⟨G, hG⟩ := w976084 (G := of fun l => c (χ l • s))
    (X := w532063 t * (t * (w991189 t * (w532063 t * (t + 2) ^ t) * (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m, F.embed (∑ l, z l • χ l)⟫ = w991189 t * (z ⬝ᵥ c m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul, mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum, sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.w830272 (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.w830272, inner_self_eq_zero.1 (p k (Finset.mem_univ k)), inner_zero_right, c1,
        dotProduct_single] at q
      simpa [w991189, Nat.factorial_ne_zero, n₀] using q)
    (fun l k => by
      rw [← Int.cast_le (R := ℝ), of_apply, expand, map_sum, Finset.sum_apply]
      push_cast
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (c2 _ i k).trans (mul_le_mul_of_nonneg_left (short l i) (by positivity)))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)).trans_eq ?_
      ring)
    ((Fintype.card_fin r).trans_le hr)
  refine ⟨r, fun k => x k, ∑ l, (c u ᵥ* G) l • χ l, fun k => (x k).2, ?_⟩
  have key : (∑ l, (c u ᵥ* G) l • χ l) • s = (w332908 t).factorial • u := hc <| by
    rw [linear, vecMul_vecMul, hG, vecMul_smul, vecMul_one, map_nsmul, w332908]
  simpa only [hs, Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul, AddSubmonoidClass.coe_nsmul]
    using congrArg Subtype.val key

end v415492

end w826873
