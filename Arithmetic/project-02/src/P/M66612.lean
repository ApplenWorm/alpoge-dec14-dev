import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

namespace w826873

open RealInnerProductSpace

structure v415492 (R V : Type) [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  embed : R →+ V
  action : R →+ V →ₗ[ℝ] V
  adjoint : R → R
  w600998 : ∀ a b, embed (a * b) = action a (embed b)
  w873740 : ∀ a u v, ⟪action a u, v⟫ = ⟪u, action (adjoint a) v⟫
  w830272 : ∀ a b x, ⟪embed (a * x), embed b⟫ = ⟪embed a, embed (b * adjoint x)⟫
  w084997 : ∀ a v, ‖action a v‖ ≤ ‖embed a‖ * ‖v‖
  integral : ∀ a b, ∃ z : ℤ, ⟪embed a, embed b⟫ = z
  injective : Function.Injective embed

def v604456 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] (ι : M →+ V) : Prop :=
  ∀ m ≠ 0, 1 ≤ ‖ι m‖

structure w654520 {M V κ : Type} [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ι : M →+ V) (x : κ → M)
    (ρ : ℕ) : Prop where
  independent : LinearIndependent ℝ fun k => ι (x k)
  w223354 : ∀ m, ι m ∈ Submodule.span ℝ (Set.range fun k => ι (x k))
  short : ∀ k, ‖ι (x k)‖ ≤ ρ

end w826873

namespace w826873

open RealInnerProductSpace Module

variable {M V σ : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
  {A : σ → M → M} {B : σ → V →ₗ[ℝ] V}

noncomputable def v092244 (W : Submodule ℝ V) (s : ℝ) (v : V) : V :=
  W.starProjection v + s • (v - W.starProjection v)

theorem w004086 (W : Submodule ℝ V) (s : ℝ) (u v : V) :
    v092244 W s (u + v) = v092244 W s u + v092244 W s v := by
  simp only [v092244, map_add]; module

theorem w028607 (W : Submodule ℝ V) (v : V) : v092244 W 1 v = v := by
  simp [v092244]

theorem w296855 {W : Submodule ℝ V} (s : ℝ) {v : V} (h : v ∈ W) : v092244 W s v = v := by
  simp [v092244, Submodule.starProjection_eq_self_iff.2 h]

theorem w555681 {W : Submodule ℝ V} {s : ℝ} (hs : s ≠ 0) {v : V} (h : v092244 W s v ∈ W) :
    v ∈ W := by
  have hP := W.starProjection_apply_mem v
  have h1 := (W.smul_mem_iff hs).1 ((W.add_mem_iff_right hP).1 h)
  simpa using W.add_mem h1 hP

theorem w485782 (W : Submodule ℝ V) (s : ℝ) (v : V) :
    ‖v092244 W s v‖ ^ 2 = ‖W.starProjection v‖ ^ 2 + s ^ 2 * ‖v - W.starProjection v‖ ^ 2 := by
  have h := W.starProjection_inner_eq_zero v _ (W.starProjection_apply_mem v)
  rw [v092244, norm_add_sq_real, real_inner_smul_right, real_inner_comm, h, norm_smul, mul_pow,
    Real.norm_eq_abs,
    sq_abs]
  ring

theorem w731900 (W : Submodule ℝ V) (s : ℝ) (v : V) :
    ‖v092244 W s v‖ ≤ 2 * ‖v092244 W (s * (1 / 2)) v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, w485782, w485782]
  nlinarith [sq_nonneg ‖W.starProjection v‖]

theorem w087145 (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u, B a' v⟫) {W : Submodule ℝ V}
    (w050415 : ∀ a, ∀ v ∈ W, B a v ∈ W) (s : ℝ) (a : σ) (v : V) :
      v092244 W s (B a v) = B a (v092244 W s v) := by
  obtain ⟨a', ha⟩ := adjoint a
  have h : W.starProjection (B a v) = B a (W.starProjection v) :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (w050415 a _ (W.starProjection_apply_mem v))
      fun w hw => by
      rw [← map_sub, ha]
      exact W.starProjection_inner_eq_zero v _ (w050415 a' w hw)
  simp only [v092244, h, map_add, map_smul, map_sub]

theorem w223090 {ι : M →+ V} {r ρ : ℕ} {x : Fin r → M} (hx : ∀ k, ‖ι (x k)‖ ≤ ρ)
    {W : Submodule ℝ V} (hW : W = Submodule.span ℝ (Set.range fun k => ι (x k))) (out : ∃ m,
      ι m ∉ W) :
    ∃ y, ι y ∉ W ∧ ‖W.starProjection (ι y)‖ ≤ r * ρ := by
  obtain ⟨m, hm⟩ := out
  have hk : ∀ k, ι (x k) ∈ W := fun k => hW ▸ Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hW ▸ W.starProjection_apply_mem (ι m) :
    W.starProjection (ι m) ∈ Submodule.span ℝ (Set.range fun k => ι (x k)))
  have e : ι (∑ k, ⌊c k⌋ • x k) = ∑ k, (⌊c k⌋ : ℝ) • ι (x k) := by
    simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  have hs : ∑ k, (⌊c k⌋ : ℝ) • ι (x k) ∈ W := W.sum_mem fun k _ => W.smul_mem _ (hk k)
  refine ⟨m - ∑ k, ⌊c k⌋ • x k, fun h => hm ?_, ?_⟩
  · rw [map_sub, e] at h
    simpa using W.add_mem h hs
  · rw [map_sub, e, map_sub, Submodule.starProjection_eq_self_iff.2 hs, ← hc,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun k _ => ?_).trans (by
      simp))
    rw [← sub_smul, norm_smul, Int.self_sub_floor, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans (hx k)

theorem w045468 (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u, B a' v⟫) {ι : M →+ V}
    (hA : ∀ a m, ι (A a m) = B a (ι m)) (hι : v604456 ι) {r ρ : ℕ} {x : Fin r → M} (hx : ∀ k,
      ‖ι (x k)‖ ≤ ρ)
    {W : Submodule ℝ V} (hW : W = Submodule.span ℝ (Set.range fun k => ι (x k))) (w050415 : ∀ a,
      ∀ v ∈ W, B a v ∈ W)
    (out : ∃ m, ι m ∉ W) : ∃ (ι' : M →+ V) (y : M), (∀ a m, ι' (A a m) = B a (ι' m)) ∧
      v604456 ι' ∧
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
    y, fun a m => ?_, fun m hm => ?_, fun k => w296855 _ (hW ▸ Submodule.subset_span ⟨k,
      rfl⟩),
    fun h => hy (w555681 (by positivity) h), hn⟩
  · simp only [AddMonoidHom.mk'_apply, hA, w087145 adjoint w050415]
  · rw [AddMonoidHom.mk'_apply]
    by_cases w209920 : ι m ∈ W
    · rw [w296855 _ w209920]; exact hι m hm
    rcases hk : Nat.find ex with _ | k
    · rw [pow_zero, w028607]; exact hι m hm
    · have h1 := Nat.find_min ex (m := k) (by omega)
      have h2 : r * ρ + 2 < ‖v092244 W ((1 / 2) ^ k) (ι m)‖ := lt_of_not_ge fun h => h1 ⟨m, w209920, h⟩
      have h3 := w731900 W ((1 / 2) ^ k) (ι m)
      have h4 : (0 : ℝ) ≤ r * ρ := by positivity
      rw [pow_succ]
      linarith

private theorem w056366 (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u, B a' v⟫) {t : ℕ}
    (generate : ∀ W : Submodule ℝ V, (∀ a, (∀ v, ‖B a v‖ ≤ t * ‖v‖) → ∀ v ∈ W, B a v ∈ W) → ∀ a,
      ∀ v ∈ W, B a v ∈ W)
    {ι : M →+ V} (hA : ∀ a m, ι (A a m) = B a (ι m)) (hι : v604456 ι) {r ρ : ℕ} (hr : r ≤ t)
      (hρ : 1 ≤ ρ)
    {x : Fin r → M} (hx : ∀ k, ‖ι (x k)‖ ≤ ρ)
    (out : ∃ m, ι m ∉ Submodule.span ℝ (Set.range fun k => ι (x k))) :
    ∃ (ι' : M →+ V) (y : M), (∀ a m, ι' (A a m) = B a (ι' m)) ∧ v604456 ι' ∧
      (∀ k, ι' (x k) = ι (x k)) ∧
      ι' y ∉ Submodule.span ℝ (Set.range fun k => ι (x k)) ∧ ‖ι' y‖ ≤ (t + 2) * ρ := by
  have hr' : (r : ℝ) ≤ t := by exact_mod_cast hr
  have w694965 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  by_cases h : ∀ a, (∀ v, ‖B a v‖ ≤ t * ‖v‖) → ∀ k,
    B a (ι (x k)) ∈ Submodule.span ℝ (Set.range fun k => ι (x k))
  · obtain ⟨ι', y, h1, h2, h3, h4, h5⟩ := w045468 adjoint hA hι hx rfl
      (generate _ fun a ha v w573381 => Submodule.mem_comap.1 (Submodule.span_le.2
        (Set.range_subset_iff.2 fun k => Submodule.mem_comap.2 (h a ha k)) w573381)) out
    exact ⟨ι', y, h1, h2, h3, h4, h5.trans (by nlinarith)⟩
  · push Not at h
    obtain ⟨a, ha, k, hk⟩ := h
    refine ⟨ι, A a (x k), hA, hι, fun _ => rfl, hA a _ ▸ hk, ?_⟩
    rw [hA]
    refine (ha _).trans ((mul_le_mul_of_nonneg_left (hx k) (Nat.cast_nonneg t)).trans ?_)
    nlinarith

theorem w748934 (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u,
    B a' v⟫) {t : ℕ} (ht : finrank ℝ V ≤ t)
    (generate : ∀ W : Submodule ℝ V, (∀ a, (∀ v, ‖B a v‖ ≤ t * ‖v‖) → ∀ v ∈ W, B a v ∈ W) → ∀ a,
      ∀ v ∈ W, B a v ∈ W)
    {ι : M →+ V} (hA : ∀ a m, ι (A a m) = B a (ι m)) (hι : v604456 ι) :
    ∃ (ι' : M →+ V) (r : ℕ) (x : Fin r → M), r ≤ t ∧ (∀ a m, ι' (A a m) = B a (ι' m)) ∧
      v604456 ι' ∧
      w654520 ι' x ((t + 2) ^ t) := by
  by_contra H
  have key : ∀ r ≤ t + 1, ∃ (ι' : M →+ V) (x : Fin r → M), (∀ a m, ι' (A a m) = B a (ι' m)) ∧
    v604456 ι' ∧
      (LinearIndependent ℝ fun k => ι' (x k)) ∧ ∀ k, ‖ι' (x k)‖ ≤ ((t + 2) ^ r : ℕ) := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨ι, Fin.elim0, hA, hι, linearIndependent_empty_type, fun k => k.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨ι', x, h1, h2, h3, h4⟩ := ih (by omega)
      have out : ∃ m, ι' m ∉ Submodule.span ℝ (Set.range fun k => ι' (x k)) := by
        by_contra h
        push Not at h
        exact H ⟨ι', r, x, by omega, h1, h2, h3, h, fun k => (h4 k).trans
          (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))⟩
      obtain ⟨j, y, w456038, w475049, w303567, w824431, w353047⟩ :=
        w056366 adjoint generate h1 h2 (by omega) (Nat.one_le_pow _ _ (by omega)) h4 out
      have e : (fun k => j ((Fin.cons y x : Fin (r + 1) → M) k)) = Fin.cons (j y) fun k =>
        ι' (x k) := by
        funext k
        refine Fin.cases rfl (fun k => w303567 k) k
      refine ⟨j, Fin.cons y x, w456038, w475049, e ▸ linearIndependent_finCons.2 ⟨h3, w824431⟩, fun k => ?_⟩
      refine Fin.cases (w353047.trans_eq (by push_cast; ring)) (fun k => ?_) k
      rw [Fin.cons_succ, w303567]
      exact (h4 k).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨ι', x, -, -, h, -⟩ := key (t + 1) le_rfl
  have := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

end w826873

namespace w826873

variable {M V κ : Type} [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ]
    [DecidableEq κ]

omit [DecidableEq κ] in
theorem w439657 (a : κ → ℝ) {Q : ℕ} (Q₀ : Q ≠ 0) :
    ∃ q : ℕ, q ≠ 0 ∧ q ≤ Q ^ Fintype.card κ ∧ ∃ z : κ → ℤ, ∀ k, |q * a k - z k| < 1 / Q := by
  classical
  have w828684 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero Q₀)
  have key : ∀ p q : ℕ, p < q → q < Q ^ Fintype.card κ + 1 →
      (∀ k, ⌊Q * Int.fract (p * a k)⌋ = ⌊Q * Int.fract (q * a k)⌋) →
      ∃ q : ℕ, q ≠ 0 ∧ q ≤ Q ^ Fintype.card κ ∧ ∃ z : κ → ℤ, ∀ k, |q * a k - z k| < 1 / Q :=
    fun p q hpq hq e => ⟨q - p, by omega, by omega, fun k => ⌊q * a k⌋ - ⌊p * a k⌋, fun k => by
      have := Int.abs_sub_lt_one_of_floor_eq_floor (e k).symm
      rw [← mul_sub, abs_mul, abs_of_pos w828684, ← lt_div_iff₀' w828684] at this
      convert this using 2
      rw [Nat.cast_sub hpq.le, Int.fract, Int.fract]
      push_cast
      ring⟩
  obtain ⟨p, hp, q, hq, w713276, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (Q ^ Fintype.card κ + 1)) (t := Fintype.piFinset fun _ : κ =>
      Finset.Ico (0 : ℤ) Q)
    (f := fun (q : ℕ) k => ⌊Q * Int.fract (q * a k)⌋) (by simp) fun q _ => by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Ico]
      exact fun k => ⟨Int.floor_nonneg.2 (mul_nonneg w828684.le (Int.fract_nonneg _)),
        Int.floor_lt.2 (by simpa using mul_lt_of_lt_one_right w828684 (Int.fract_lt_one _))⟩
  rcases lt_or_gt_of_ne w713276 with h | h
  · exact key p q h (Finset.mem_range.1 hq) (congrFun e)
  · exact key q p h (Finset.mem_range.1 hp) (congrFun e.symm)

omit [DecidableEq κ] in
theorem w654520.w409602 {ι : M →+ V} {x : κ → M} {ρ K : ℕ} (h : w654520 ι x ρ)
    (hK : (2 * Fintype.card κ * ρ + 1) ^ Fintype.card κ ≤ K) (a : κ → ℝ) :
    ∃ q : ℕ, q ≠ 0 ∧ q ≤ K ∧ ∃ z : κ → ℤ, (∀ k, |q * a k - z k| < 1) ∧
      ‖(q : ℝ) • ∑ k, a k • ι (x k) - ι (∑ k, z k • x k)‖ ≤ 1 / 2 := by
  obtain ⟨q, q0, hq, z, hz⟩ := w439657 a (Nat.succ_ne_zero (2 * Fintype.card κ * ρ))
  push_cast at hz
  have p0 : (0 : ℝ) ≤ Fintype.card κ * ρ := by positivity
  refine ⟨q, q0, hq.trans hK, z, fun k => (hz k).trans_le ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · have e : (q : ℝ) • ∑ k, a k • ι (x k) - ι (∑ k, z k • x k) = ∑ k,
      (q * a k - z k) • ι (x k) := by
      simp only [map_sum, map_zsmul, Finset.smul_sum, sub_smul, mul_smul, Int.cast_smul_eq_zsmul,
        Finset.sum_sub_distrib]
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (1 / (2 * Fintype.card κ * ρ + 1) * ρ : ℝ) fun k _ => ?_).trans ?_)
    · rw [norm_smul]
      exact mul_le_mul (hz k).le (h.short k) (norm_nonneg _) (by positivity)
    · rw [nsmul_eq_mul, Finset.card_univ, one_div_mul_eq_div, ← mul_div_assoc,
        div_le_iff₀ (by positivity)]
      linarith

omit [DecidableEq κ] in
theorem w654520.w548407 {ι : M →+ V} {x : κ → M} {ρ : ℕ} (h : w654520 ι x ρ)
    {z z' : κ → ℤ}
    (e : ∑ k, z k • x k = ∑ k, z' k • x k) : z = z' := by
  have := congrArg ι e
  simp only [map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at this
  funext k
  exact_mod_cast Fintype.linearIndependent_iffₛ.1 h.independent _ _ this k

omit [DecidableEq κ] in
theorem w654520.v434802 {ι : M →+ V} {x : κ → M} {ρ K : ℕ} (h : w654520 ι x ρ)
    (hι : v604456 ι)
    (hK : (2 * Fintype.card κ * ρ + 1) ^ Fintype.card κ ≤ K) (a : κ → ℝ) (k : κ) :
    |a k| ≤ 2 * K * ‖∑ j, a j • ι (x j)‖ := by
  rcases eq_or_ne (a k) 0 with h0 | h0
  · rw [h0, abs_zero]
    positivity
  obtain ⟨q, q0, hq, z, hz, hn⟩ := h.w409602 hK fun j => (a k)⁻¹ * a j
  have z0 : ∑ j, z j • x j ≠ 0 := fun e => by
    have h1 := hz k
    rw [h.w548407 (z := z) (z' := 0) (by simpa using e), inv_mul_cancel₀ h0] at h1
    simp [q0] at h1
  have h1 := hι _ z0
  have h2 := norm_sub_norm_le (ι (∑ j, z j • x j)) ((q : ℝ) • ∑ j, ((a k)⁻¹ * a j) • ι (x j))
  rw [norm_sub_rev] at h2
  simp only [mul_smul, ← Finset.smul_sum] at h2 hn
  rw [norm_smul, norm_smul, norm_inv, Real.norm_natCast, Real.norm_eq_abs] at h2
  have h3 : 1 / 2 ≤ q * (|a k|⁻¹ * ‖∑ j, a j • ι (x j)‖) := by linarith
  rw [mul_left_comm, le_inv_mul_iff₀ (abs_pos.2 h0)] at h3
  have h4 : (q : ℝ) ≤ K := by exact_mod_cast hq
  nlinarith [norm_nonneg (∑ j, a j • ι (x j))]

theorem w654520.w887413 {ι : M →+ V} {x : κ → M} {ρ K : ℕ} (h : w654520 ι x ρ)
    (hι : v604456 ι)
    (hK : (2 * Fintype.card κ * ρ + 1) ^ Fintype.card κ ≤ K) : ∃ c : M →+ κ → ℤ,
      (∀ m, K.factorial • m = ∑ k, c m k • x k) ∧ (∀ k, c (x k) = Pi.single k (K.factorial : ℤ)) ∧
        ∀ m k, |(c m k : ℝ)| ≤ (2 * K * K.factorial : ℕ) * ‖ι m‖ := by
  have ex : ∀ m, ∃ c : κ → ℤ, K.factorial • m = ∑ k, c k • x k := fun m => by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h.w223354 m)
    obtain ⟨q, q0, hq, z, -, hn⟩ := h.w409602 hK a
    rw [ha, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_sub] at hn
    have e : q • m = ∑ k, z k • x k := sub_eq_zero.1 (by_contra fun w713276 => by linarith [hι _ w713276])
    obtain ⟨r, hr⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero q0) hq
    refine ⟨fun k => r * z k, ?_⟩
    rw [hr, mul_comm, mul_smul, e, Finset.smul_sum]
    simp [mul_smul]
  choose c hc using ex
  refine ⟨AddMonoidHom.mk' c fun m m' => h.w548407 ?_, hc, fun k => h.w548407 ?_,
    fun m k => ?_⟩
  · simp [← hc, add_smul, Finset.sum_add_distrib]
  · simp [← hc, Pi.single_apply]
  · have h1 := h.v434802 hι hK (fun k => (c m k : ℝ)) k
    have h2 := congrArg ι (hc m)
    simp only [map_sum, map_zsmul, map_nsmul, ← Int.cast_smul_eq_zsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ] at h2
    rw [← h2, norm_smul, Real.norm_natCast, ← mul_assoc] at h1
    exact_mod_cast h1

theorem w976084 {G : Matrix κ κ ℤ} (hG : G.det ≠ 0) {X t : ℕ} (hX : ∀ i j,
    |G i j| ≤ X)
    (ht : Fintype.card κ ≤ t) :
      ∃ G' : Matrix κ κ ℤ, G' * G = (t.factorial * (X + 1) ^ t).factorial • 1 := by
  have h1 : |G.det| ≤ (Fintype.card κ).factorial • (X : ℤ) ^ Fintype.card κ :=
    Matrix.det_le (abv := AbsoluteValue.abs) hX
  have h2 : G.det.natAbs ≤ t.factorial * (X + 1) ^ t := by
    refine le_trans ?_ (Nat.mul_le_mul (Nat.factorial_le ht)
      ((Nat.pow_le_pow_left X.le_succ _).trans (Nat.pow_le_pow_right X.succ_pos ht)))
    zify
    simpa using h1
  obtain ⟨r, hr⟩ := Int.natAbs_dvd.1
    (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 hG) h2))
  refine ⟨r • G.adjugate, ?_⟩
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, ← hr, natCast_zsmul]

end w826873

namespace w826873

open RealInnerProductSpace Matrix

theorem w867373 (n : Type) [Fintype n] : ∃ e : Matrix n n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (n × n),
    (∀ A B, ⟪e A, e B⟫ = (A * Bᵀ).trace) ∧ ∀ A B, ‖e (A * B)‖ ≤ ‖e A‖ * ‖e B‖ := by
  let e : Matrix n n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (n × n) :=
    { toFun := fun A => WithLp.toLp 2 fun p => A p.1 p.2
      invFun := fun v => Matrix.of fun i j => v (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he (A : Matrix n n ℝ) (p : n × n) : e A p = A p.1 p.2 := rfl
  refine ⟨e, fun A B => ?_, fun A B => ?_⟩
  · simp [PiLp.inner_apply, he, trace, mul_apply, Fintype.sum_prod_type, mul_comm]
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
    simp only [EuclideanSpace.real_norm_sq_eq, he, Fintype.sum_prod_type, mul_apply]
    rw [Finset.sum_comm (f := fun i j => B i j ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _

open scoped MatrixOrder in
theorem w919438 {R n : Type} [Ring R] [Fintype n] [DecidableEq n] (r : R →+* Matrix n n ℤ)
    (hr : Function.Injective r) {P : Matrix n n ℝ} (hP : P.PosDef) (adj : R → R)
    (h : ∀ a, P * (r (adj a)).map ((↑) : ℤ → ℝ) = ((r a).map ((↑) : ℤ → ℝ))ᵀ * P) :
    ∃ F : v415492 R (EuclideanSpace ℝ (n × n)), F.adjoint = adj ∧
      ∀ a b, ⟪F.embed a, F.embed b⟫ = (r a * r (adj b)).trace := by
  obtain ⟨e, inner, norm⟩ := w867373 n
  obtain ⟨U, hU, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hP.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨V, hUV, hVU⟩ := isUnit_iff_exists.1 hU
  let c : Matrix n n ℤ →+* Matrix n n ℝ := (Int.castRingHom ℝ).mapMatrix
  replace h (a : R) : Uᵀ * U * c (r (adj a)) = (c (r a))ᵀ * (Uᵀ * U) := h a
  let ρ : R →+ Matrix n n ℝ := .mk' (fun a => U * c (r a) * V) fun a b => by
    simp only [map_add, mul_add, add_mul]
  have hρ (a : R) : ρ a = U * c (r a) * V := rfl
  have mul (a b : R) : ρ (a * b) = ρ a * ρ b := by
    simp only [hρ, map_mul, mul_assoc]
    rw [← mul_assoc V, hVU, one_mul]
  have star (a : R) : ρ (adj a) = (ρ a)ᵀ := by
    have : Vᵀ * (Uᵀ * U * c (r (adj a))) * V = Vᵀ * ((c (r a))ᵀ * (Uᵀ * U)) * V := by rw [h]
    simp only [mul_assoc, hUV, mul_one] at this
    rw [← mul_assoc Vᵀ Uᵀ, ← transpose_mul, hUV, transpose_one, one_mul] at this
    simp only [hρ, mul_assoc, this, transpose_mul]
  have value (a b : R) : ⟪e (ρ a), e (ρ b)⟫ = (r a * r (adj b)).trace := by
    rw [inner, ← star, ← mul, hρ, trace_mul_cycle, hVU, one_mul, map_mul]
    exact (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
  refine ⟨⟨e.toAddEquiv.toAddMonoidHom.comp ρ,
    .mk' (fun a => e.conj (LinearMap.mulLeft ℝ (ρ a))) fun a b => ?_, adj,
    fun a b => ?_, fun a u v => ?_, fun a b x => ?_, fun a v => ?_, fun a b => ⟨_, value a b⟩,
    e.injective.comp fun a b hab => hr (map_injective (Int.cast_injective (α := ℝ)) ?_)⟩, rfl,
      value⟩
  · ext1 v
    simp [add_mul]
  · simp [mul]
  · obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    simp only [AddMonoidHom.mk'_apply, LinearEquiv.conj_apply_apply, e.symm_apply_apply,
      LinearMap.mulLeft_apply, inner,
      star, transpose_mul, transpose_transpose]
    rw [mul_assoc, trace_mul_comm, mul_assoc]
  · change ⟪e (ρ (a * x)), e (ρ b)⟫ = ⟪e (ρ a), e (ρ (b * adj x))⟫
    simp only [inner, mul, star, transpose_mul, transpose_transpose, mul_assoc]
  · obtain ⟨v, rfl⟩ := e.surjective v
    simpa using norm (ρ a) v
  · exact hU.mul_left_cancel ((IsUnit.of_mul_eq_one U hVU).mul_right_cancel hab)

end w826873
