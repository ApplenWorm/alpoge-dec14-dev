import P.M02967
import P.M87253

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : w209440 k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}
  {β : ℂ} {ι : Type} [Fintype ι] {e : ι → ℕ} {σ : ι → ℂ → ℂ × ℂ} {r : ℝ}


private theorem w267399.w667717 (hE : w267399 u Δ β e σ r) {z : ℂ × ℂ} (hz : z ∈ u.w482450 univ) : z.1 ≠ β := by
  intro h
  obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, -⟩ := hE.unique z ⟨h ▸ mem_ball_self hE.pos, hz.2⟩
  exact pow_ne_zero _ hs.1 (add_eq_left.1 ((hE.mem i s hs).2.symm.trans h))

private theorem w190298 {F : ℂ → ℂ} {n : ℕ} (hF : v028199.w038964 F n) :
    ∃ c : ℝ, ∃ ρ > 0, ∀ s ∈ w940834 n ρ, ‖F s‖ ≤ c * ‖s‖ ^ n := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨c, δ ^ n, pow_pos hδ n, fun s hs => ?_⟩
  simpa using h (by simpa using lt_of_pow_lt_pow_left₀ n hδ.le hs.2) hs.1

private theorem w267399.v983619 (hE : w267399 u Δ β e σ r) {h : ℂ × ℂ → ℂ}
    (hh : ∀ i, v028199.w038964 (fun s => h (σ i s)) (e i)) :
    ∃ ρ > 0, ∃ M, ∀ z ∈ u.w482450 (ball β ρ), ‖h z * (z.1 - β)⁻¹‖ ≤ M := by
  choose c ρ hρ hc using fun i => w190298 (hh i)
  have w000881 : ∀ᶠ t in 𝓝 (0 : ℝ), t < r ∧ ∀ i, t < ρ i :=
    (eventually_lt_nhds hE.pos).and (eventually_all.2 fun i => eventually_lt_nhds (hρ i))
  obtain ⟨t, ⟨w592256, w537519⟩, ht⟩ := ((w000881.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨t, ht, ∑ i, |c i|, fun z hz => ?_⟩
  obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, -⟩ := hE.unique z ⟨ball_subset_ball w592256.le hz.1, hz.2⟩
  have hn : ‖(σ i s).1 - β‖ = ‖s‖ ^ e i := by rw [(hE.mem i s hs).2, add_sub_cancel_left, norm_pow]
  have hlt : ‖s‖ ^ e i < t := hn ▸ mem_ball_iff_norm.1 hz.1
  rw [norm_mul, norm_inv, hn, mul_inv_le_iff₀ (pow_pos (norm_pos_iff.2 hs.1) _)]
  refine (hc i s ⟨hs.1, hlt.trans (w537519 i)⟩).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity))
  exact Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem w267399.v916542 (hE : w267399 u Δ β e σ r) (H : w147075 φ f b u Δ x) (hM : w110100)
    {y : B} (hy : ∀ i, v028199.w038964 (fun s => x (σ i s) y) (e i)) : ∃ y', y = (φ - algebraMap ℂ B β) * y' := by
  obtain ⟨w724196, w633072, w963259, -, hinv, -⟩ := hM 1 _ _ H.w946033
  obtain ⟨w245098, w700477⟩ := (H.regular fun z => x z y).1 ⟨y, fun _ _ => rfl⟩
  have w745081 : (w349048 u Δ).w418478 fun z => z.1 - β :=
    w963259 _ _ (w724196 (MvPolynomial.X 0 - MvPolynomial.C β)) fun z _ => by
      rw [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      rfl
  have hreg : v024771 u Δ fun z => x z y * (z.1 - β)⁻¹ := by
    refine ⟨(w633072 _ _ w245098 (hinv _ w745081 fun z hz => sub_ne_zero.2 (hE.w667717 hz))).2, fun β' => ?_⟩
    rcases eq_or_ne β' β with rfl | w713276
    · exact hE.v983619 (h := fun z => x z y) hy
    obtain ⟨ρ, hρ, M, w755716⟩ := w700477 β'
    have hd : 0 < ‖β' - β‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 w713276))
    refine ⟨min ρ (‖β' - β‖ / 2), lt_min hρ hd, M * (‖β' - β‖ / 2)⁻¹, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (mem_ball_iff_norm.1 hz.1)
    have h₃ := w755716 z ⟨mem_ball_iff_norm.2 h₁, hz.2⟩
    have h₄ : ‖β' - β‖ ≤ ‖z.1 - β‖ + ‖z.1 - β'‖ := by
      simpa using norm_sub_le (z.1 - β) (z.1 - β')
    rw [norm_mul, norm_inv]
    exact mul_le_mul h₃ (inv_anti₀ hd (by linarith)) (by positivity) ((norm_nonneg _).trans h₃)
  obtain ⟨y', hy'⟩ := (H.regular _).2 hreg
  refine ⟨y', sub_eq_zero.1 (H.v500185 fun z hz => ?_)⟩
  have w713276 := sub_ne_zero.2 (hE.w667717 hz)
  rw [map_sub, map_mul, map_sub, AlgHom.commutes, (H.point z hz).1, ← hy' z hz, Algebra.algebraMap_self_apply,
    mul_left_comm, mul_inv_cancel₀ w713276, mul_one, sub_self]

theorem w267399.v500185 (hE : w267399 u Δ β e σ r) (H : w147075 φ f b u Δ x) (hM : w110100)
    {c : Fin k → ℂ} (hc : ∀ i, v028199.w038964 (fun s => ∑ a, c a * x (σ i s) (b a)) (e i)) : c = 0 := by
  obtain ⟨y', hy'⟩ := hE.v916542 H hM (y := ∑ a, aeval φ (C (c a)) * b a) fun i => by
    simpa only [map_sum, map_mul, w801214, eval_C] using hc i
  obtain ⟨q, hq, -⟩ := H.basis y'
  have h : (fun a => C (c a)) = fun a => (X - C β) * q a := H.basis.w092355 (by
    rw [hy', hq, Finset.mul_sum]
    simp only [map_mul, map_sub, aeval_X, aeval_C, mul_assoc])
  funext a
  simpa using congrArg (eval β) (congrFun h a)

end w439130.w705092.w742786
