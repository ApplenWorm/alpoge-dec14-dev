import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.Int.Star
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import P.M19748
import P.M14940
import P.M66612

section

namespace w826873

open RealInnerProductSpace Module Matrix

theorem w536565 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_contra! c
  nlinarith

namespace v415492

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : v415492 R V}
    {t : ℕ}

variable (F) in
def w179268 (t : ℕ) : Prop :=
  ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ AddSubgroup.closure {b | ‖F.embed b‖ ≤ t}

theorem v846831 : v604456 F.embed := fun a ha => by
  obtain ⟨z, hz⟩ := F.integral a a
  have h0 : 0 < ‖F.embed a‖ := norm_pos_iff.2 ((map_ne_zero_iff _ F.injective).2 ha)
  rw [real_inner_self_eq_norm_sq] at hz
  have h1 : 0 < z := Int.cast_pos.1 (hz ▸ pow_pos h0 2)
  rw [← one_le_sq_iff₀ h0.le, hz]
  exact_mod_cast h1

theorem w179268.v509008 (h : F.w179268 t) (f : R →+ V) {W : Submodule ℝ V} (hf : ∀ b, ‖F.embed b‖ ≤ t →
    f b ∈ W) (a : R) :
    f a ∈ W := by
  obtain ⟨n, n₀, hn⟩ := h a
  have e : f (n • a) ∈ W := (AddSubgroup.closure_le (W.toAddSubgroup.comap f)).2 hf hn
  rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, W.smul_mem_iff (Nat.cast_ne_zero.2 n₀)] at e

variable [FiniteDimensional ℝ V]

theorem w179268.w326537 (h : F.w179268 t) (ht : finrank ℝ V ≤ t) (φ : R →+ ℤ) :
    ∃ χ, ∀ a, ⟪F.embed a, F.embed χ⟫ = w991189 t * φ a := by
  classical
  obtain ⟨κ, b, -, hs, hi⟩ :=
    exists_linearIndependent' ℝ fun b : {b // ‖F.embed b‖ ≤ t} => F.embed b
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
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (b i).2 (b j).2
        (norm_nonneg _) t.cast_nonneg))
    (hi.fintype_card_le_finrank.trans ht)
  refine ⟨∑ j, ((fun i => φ (b i)) ᵥ* G) j • (b j).1, fun a => ?_⟩
  generalize hχ : F.embed (∑ j, ((fun i => φ (b i)) ᵥ* G) j • (b j).1) = χ
  have on : ∀ m, ⟪F.embed (b m), χ⟫ = w991189 t * φ (b m) := fun m => by
    have e := congrFun (vecMul_vecMul (fun i => φ (b i)) G (of fun i j => g (b i) (b j))) m
    rw [hG, vecMul_smul, vecMul_one, Pi.smul_apply, nsmul_eq_mul] at e
    rw [← Int.cast_natCast (w991189 t), ← Int.cast_mul, w991189, ← e, ← hχ,
      real_inner_comm, map_sum,
      sum_inner, vecMul, dotProduct, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hg, Int.cast_mul, of_apply]
  generalize (2 * Fintype.card κ * t + 1) ^ Fintype.card κ = n at hc
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) ?_
  rw [← real_inner_smul_left, Nat.cast_smul_eq_nsmul, ← map_nsmul, mul_left_comm,
    ← Int.cast_natCast n.factorial,
    ← Int.cast_mul, ← nsmul_eq_mul n.factorial, ← map_nsmul, hc, map_sum, map_sum, sum_inner,
      Int.cast_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, on, smul_eq_mul,
      Int.cast_mul,
      mul_left_comm]

theorem w179268.v059528 (h : F.w179268 t) (ht : finrank ℝ V ≤ t) (M : Submodule R R) :
    ∃ (r n : ℕ) (x : Fin r → M) (c : M →+ Fin r → ℤ), r ≤ t ∧ n ≠ 0 ∧ Function.Injective c ∧
      (∀ k, c (x k) = Pi.single k (n : ℤ)) ∧
        ∀ (a : R) k l, |(c (a • x k) l : ℝ)| ≤ w532063 t * (t + 2) ^ t * ‖F.embed a‖ := by
  obtain ⟨ι, r, x, hr, hA, hι, basis⟩ :=
    w748934 (A := fun (a : R) (m : M) => a • m) (B := F.action)
    (fun a => ⟨_, F.w873740 a⟩) ht
    (fun W hW a v w573381 => h.v509008 ((LinearMap.applyₗ v).toAddMonoidHom.comp F.action) (fun b hb => hW b
      (fun u => (F.w084997 b u).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) v w573381) a)
    (ι := F.embed.comp M.subtype.toAddMonoidHom) (fun a m => F.w600998 a m)
    fun m hm => v846831 _ (mt Submodule.coe_eq_zero.1 hm)
  obtain ⟨c, c1, c2, w915672⟩ := basis.w887413 hι (K := w190135 t) <| by
    rw [Fintype.card_fin, w190135]
    gcongr
    omega
  refine ⟨r, _, x, c, hr, Nat.factorial_ne_zero _, (injective_iff_map_eq_zero c).2 fun m hm => ?_,
    c2, fun a k l => ?_⟩
  · by_contra m₀
    have e := congrArg ι (c1 m)
    simp only [hm, Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, map_nsmul] at e
    rw [← Nat.cast_smul_eq_nsmul ℝ,
      smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at e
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
  have linear : ∀ z : Fin r → ℤ, c ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => c (χ l • s) :=
    fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ w991189 t * (w532063 t *
    (t + 2) ^ t) :=
    fun l k => by
      refine w536565 (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.w830272, mul_assoc (w991189 t : ℝ)]
      exact (hχ l (_ • x k)).trans_le (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (c2 _ k l))
        (Nat.cast_nonneg _))
  obtain ⟨G, hG⟩ := w976084 (G := of fun l => c (χ l • s))
    (X := w532063 t * (t * (w991189 t * (w532063 t * (t + 2) ^ t) *
      (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m,
        F.embed (∑ l, z l • χ l)⟫ = w991189 t * (z ⬝ᵥ c m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul,
            mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum,
        sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.w830272 (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.w830272, inner_self_eq_zero.1 (p k (Finset.mem_univ k)),
        inner_zero_right, c1,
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

end

namespace w826873

open RealInnerProductSpace Module

variable {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {t d : ℕ}

private theorem w671897 {ι : M →+ V} (hι : v604456 ι) {r ρ : ℕ} {x : Fin r → M}
    (hx : ∀ k, ‖ι (x k)‖ ≤ ρ) {W : Submodule ℝ V} (hW : W = Submodule.span ℝ (Set.range fun k =>
      ι (x k)))
    (out : ∃ m, ι m ∉ W) : ∃ (ι' : M →+ V) (y : M), (∀ m, ‖ι' m‖ ≤ ‖ι m‖) ∧ v604456 ι' ∧
      (∀ k, ι' (x k) = ι (x k)) ∧ ι' y ∉ W ∧ ‖ι' y‖ ≤ r * ρ + 2 := by
  classical
  have ex : ∃ n : ℕ, ∃ y, ι y ∉ W ∧ ‖v092244 W ((1 / 2) ^ n) (ι y)‖ ≤ r * ρ + 2 := by
    obtain ⟨y, hy, hn⟩ := w223090 hx hW out
    have h0 : 0 < ‖ι y - W.starProjection (ι y)‖ + 1 := by positivity
    obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, y, hy, (norm_add_le _ _).trans (add_le_add hn ?_)⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [← one_div, lt_div_iff₀ h0] at h
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  obtain ⟨y, hy, hn⟩ := Nat.find_spec ex
  refine ⟨AddMonoidHom.mk' (fun m => v092244 W ((1 / 2) ^ Nat.find ex) (ι m)) fun a b => by
    rw [map_add, w004086],
    y, fun m => ?_, fun m hm => ?_, fun k => w296855 _ (hW ▸ Submodule.subset_span ⟨k, rfl⟩),
    fun h => hy (w555681 (by positivity) h), hn⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h := w485782 W 1 (ι m)
    rw [w028607, one_pow, one_mul] at h
    rw [AddMonoidHom.mk'_apply, w485782, h]
    exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by norm_num)))) _
  · rw [AddMonoidHom.mk'_apply]
    by_cases w209920 : ι m ∈ W
    · rw [w296855 _ w209920]; exact hι m hm
    rcases hk : Nat.find ex with _ | k
    · rw [pow_zero, w028607]; exact hι m hm
    · have h2 : r * ρ + 2 < ‖v092244 W ((1 / 2) ^ k) (ι m)‖ :=
        lt_of_not_ge fun h => Nat.find_min ex (m := k) (by omega) ⟨m, w209920, h⟩
      have h3 := w731900 W ((1 / 2) ^ k) (ι m)
      have h4 : (0 : ℝ) ≤ r * ρ := by positivity
      rw [pow_succ]
      linarith

theorem w606717 (ht : finrank ℝ V ≤ t) {ι : M →+ V} (hι : v604456 ι) :
    ∃ (ι' : M →+ V) (r : ℕ) (x : Fin r → M), r ≤ t ∧ (∀ m, ‖ι' m‖ ≤ ‖ι m‖) ∧ v604456 ι' ∧
      w654520 ι' x ((t + 2) ^ t) := by
  by_contra H
  have key : ∀ r ≤ t + 1, ∃ (ι' : M →+ V) (x : Fin r → M), (∀ m, ‖ι' m‖ ≤ ‖ι m‖) ∧ v604456 ι' ∧
      (LinearIndependent ℝ fun k => ι' (x k)) ∧ ∀ k, ‖ι' (x k)‖ ≤ ((t + 2) ^ r : ℕ) := by
    intro r
    induction r with
    | zero =>
      exact fun _ => ⟨ι, Fin.elim0, fun _ => le_rfl, hι, linearIndependent_empty_type, fun k =>
        k.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨ι', x, h1, h2, h3, h4⟩ := ih (by omega)
      obtain ⟨j, y, w456038, w475049, w303567, w824431, w353047⟩ := w671897 h2 h4 rfl (by
        by_contra! h
        exact H ⟨ι', r, x, by omega, h1, h2, h3, h, fun k => (h4 k).trans
          (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))⟩)
      have e : (fun k => j ((Fin.cons y x : Fin (r + 1) → M) k)) = Fin.cons (j y) fun k =>
        ι' (x k) :=
        funext (Fin.cases rfl w303567)
      refine ⟨j, Fin.cons y x, fun m => (w456038 m).trans (h1 m), w475049,
        e ▸ linearIndependent_finCons.2 ⟨h3, w824431⟩,
        Fin.cases (w353047.trans ?_) fun k => ?_⟩
      · have := Nat.one_le_pow r (t + 2) (by omega)
        have := Nat.mul_le_mul_right ((t + 2) ^ r) (show r ≤ t by omega)
        exact_mod_cast (by rw [pow_succ']; linarith : r * (t + 2) ^ r + 2 ≤ (t + 2) ^ (r + 1))
      · rw [Fin.cons_succ, w303567]
        exact (h4 k).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨ι', x, -, -, h, -⟩ := key (t + 1) le_rfl
  have := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

open Matrix in
theorem w664799 (ht : finrank ℝ V ≤ t) {ι : M →+ V} (hι : v604456 ι) (d₀ : d ≠ 0)
    (dual : ∀ φ : M →+ ℤ, ∃ χ, ∀ m, ⟪ι m, ι χ⟫ = d * φ m) (m : M) :
    ∃ n : ℕ, n ≠ 0 ∧ n • m ∈ AddSubgroup.closure {b | ‖ι b‖ ≤ (d * w532063 t : ℕ)} := by
  obtain ⟨j, r, x, hr, le, hj, basis⟩ := w606717 ht hι
  obtain ⟨c, c1, c2, w915672⟩ := basis.w887413 hj (K := w190135 t) <| by
    rw [Fintype.card_fin, w190135]
    gcongr
    omega
  have inj : Function.Injective c :=
    (injective_iff_map_eq_zero c).2 fun m hm => by_contra fun m₀ => by
    have e := congrArg j (c1 m)
    simp only [hm, Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, map_nsmul] at e
    rw [← Nat.cast_smul_eq_nsmul ℝ,
      smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at e
    exact (hj m m₀).not_gt (by simp [e])
  choose χ hχ using fun l => dual ((Pi.evalAddMonoidHom _ l).comp c)
  replace hχ : ∀ l m, ⟪ι m, ι (χ l)⟫ = d * c m l := hχ
  have linear : ∀ z : Fin r → ℤ, c (∑ l, z l • χ l) = z ᵥ* of fun l => c (χ l) := fun z => by
    simp only [map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have det : (of fun l => c (χ l)).det ≠ 0 := fun e => by
    obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
    refine z₀ (funext fun k => ?_)
    have q : ⟪ι (x k), ι (∑ l, z l • χ l)⟫ = d * (z ⬝ᵥ c (x k) : ℤ) := by
      rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul,
          mul_left_comm]
    rw [(map_eq_zero_iff c inj).1 ((linear z).trans hz), map_zero, inner_zero_right, c2,
      dotProduct_single] at q
    simpa [d₀, Nat.factorial_ne_zero] using q
  obtain ⟨G, hG⟩ := w976084 det (X := ∑ p : Fin r × Fin r, (c (χ p.1) p.2).natAbs)
    (fun i k => by
      rw [Int.abs_eq_natAbs, Nat.cast_le]
      exact Finset.single_le_sum (f := fun p : Fin r × Fin r => (c (χ p.1) p.2).natAbs) (fun _ _ =>
        Nat.zero_le _)
        (Finset.mem_univ (i, k))) le_rfl
  have key := linear (c m ᵥ* G)
  rw [vecMul_vecMul, hG, vecMul_smul, vecMul_one, ← map_nsmul] at key
  refine ⟨_, Nat.factorial_ne_zero _, inj key ▸ sum_mem fun l _ =>
    zsmul_mem (AddSubgroup.subset_closure ?_) _⟩
  refine w536565 (Nat.cast_nonneg _) ?_
  rw [← real_inner_self_eq_norm_sq, hχ, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((w915672 _ l).trans
    (mul_le_mul_of_nonneg_left (le _) (Nat.cast_nonneg _)))) (Nat.cast_nonneg _)

end w826873

namespace w826873

open RealInnerProductSpace Module Matrix

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
  {F : v415492 R V} {t c : ℕ}

theorem w637368 : Computable w532063 := by
  unfold w532063 w190135
  fun_prop

theorem w688893 : Computable w382235 := by
  have h := w637368
  unfold w382235 w991189
  fun_prop

theorem v415492.w179268.w460251 (h : F.w179268 t) (ht : finrank ℝ V ≤ t)
    (c₀ : c ≠ 0) (hc : c ≤ t)
    {e : R} (he : e * e = c • e) : ∃ (r : ℕ) (x : Fin r → R) (w : R), (∀ k, x k * e = c • x k) ∧
      w * ∑ k, F.adjoint (x k) * x k = (w382235 t).factorial • e := by
  let M : Submodule R R := LinearMap.eqLocus (LinearMap.toSpanSingleton R R e) (c • LinearMap.id)
  let u : M := ⟨e, he⟩
  have hu : ∀ m : M, (m : R) • u = c • m := fun m => Subtype.ext m.2
  obtain ⟨r, n, x, y, hr, n₀, hy, w223984, y2⟩ := h.v059528 ht M
  choose χ hχ using fun l => h.w326537 ht
    (((Pi.evalAddMonoidHom _ l).comp y).comp (LinearMap.toSpanSingleton R M u).toAddMonoidHom)
  replace hχ : ∀ l (m : M), ⟪F.embed m, F.embed (χ l)⟫ = w991189 t * c * y m l := fun l m =>
    (hχ l m).trans ((congrArg (fun z => (w991189 t : ℝ) * y z l) (hu m)).trans (by
      simp [mul_assoc]))
  set s : M := ∑ k, F.adjoint (x k) • x k with hs
  have expand : ∀ a : R, a • s = ∑ k, (a * F.adjoint (x k)) • x k := fun a => by
    simp only [hs, Finset.smul_sum, mul_smul]
  have linear : ∀ z : Fin r → ℤ, y ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => y (χ l • s) :=
    fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ w991189 t * t * (w532063 t *
    (t + 2) ^ t) :=
    fun l k => by
      refine w536565 (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.w830272, mul_assoc (w991189 t * t : ℝ)]
      exact (hχ l (_ • x k)).trans_le ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (y2 _ k l))
        (by positivity)).trans (by gcongr))
  obtain ⟨G, hG⟩ := w976084 (G := of fun l => y (χ l • s))
    (X := w532063 t * (t * (w991189 t * t * (w532063 t * (t + 2) ^ t) *
      (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m, F.embed (∑ l, z l • χ l)⟫ = w991189 t * c *
        (z ⬝ᵥ y m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul,
            mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum,
        sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.w830272 (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.w830272, inner_self_eq_zero.1 (p k (Finset.mem_univ k)),
        inner_zero_right, w223984,
        dotProduct_single] at q
      simpa [w991189, Nat.factorial_ne_zero, n₀, c₀] using q)
    (fun l k => by
      rw [← Int.cast_le (R := ℝ), of_apply, expand, map_sum, Finset.sum_apply]
      push_cast
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (y2 _ i k).trans (mul_le_mul_of_nonneg_left (short l i) (by positivity)))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)).trans_eq ?_
      ring)
    ((Fintype.card_fin r).trans_le hr)
  refine ⟨r, fun k => x k, ∑ l, (y u ᵥ* G) l • χ l, fun k => (x k).2, ?_⟩
  have key : (∑ l, (y u ᵥ* G) l • χ l) • s = (w382235 t).factorial • u := hy <| by
    rw [linear, vecMul_vecMul, hG, vecMul_smul, vecMul_one, map_nsmul, w382235]
  simpa only [hs, Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul, AddSubmonoidClass.coe_nsmul]
    using congrArg Subtype.val key

end w826873
