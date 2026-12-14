import P.M98022
import P.M00880

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : w209440 k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}
  {β : ℂ} {ι : Type} [Fintype ι] {e : ι → ℕ} {σ : ι → ℂ → ℂ × ℂ} {r : ℝ}


theorem w267399.w944110 (hE : w267399 u Δ β e σ r) (H : w147075 φ f b u Δ x)
    (hM : w110100) (i : ι) : ∃ y, Tendsto (fun s => x (σ i s) y) (𝓝[≠] 0) (𝓝 1) ∧
      ∀ j ≠ i, Tendsto (fun s => x (σ j s) y) (𝓝[≠] 0) (𝓝 0) := by
  classical
  choose G hG w860779 using fun j a => hE.v475013 H j (b a)
  let J : (Fin k → ℂ) →ₗ[ℂ] ((Σ j, Fin (e j)) → ℂ) :=
    Matrix.mulVecLin (Matrix.of fun p a => iteratedDeriv p.2 (G p.1 a) 0)
  have w513829 : ∀ c p, J c p = iteratedDeriv p.2 (fun s => ∑ a, c a * G p.1 a s) 0 := fun c p => by
    rw [iteratedDeriv_fun_sum fun a _ => contDiffAt_const.mul (hG p.1 a).contDiffAt]
    simp [J, Matrix.mulVec, dotProduct, mul_comm]
  have han : ∀ (c : Fin k → ℂ) j, AnalyticAt ℂ (fun s => ∑ a, c a * G j a s) 0 := fun c j =>
    Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul (hG j a)
  have heq : ∀ (c : Fin k → ℂ) j, (fun s => ∑ a, c a * G j a s) =ᶠ[𝓝[≠] 0]
      fun s => ∑ a, c a * x (σ j s) (b a) := fun c j => by
    filter_upwards [eventually_all.2 (w860779 j)] with s hs
    simp only [hs]
  have hinj : Function.Injective J := (injective_iff_map_eq_zero J).2 fun c hc =>
    hE.v500185 H hM fun j => w416717 (han c j) (heq c j) fun m hm => by
      rw [← w513829 c ⟨j, m, hm⟩, hc, Pi.zero_apply]
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hE.sum])).1 hinj
    (Pi.single ⟨i, 0, hE.index_pos i⟩ 1)
  have hlim : ∀ j, Tendsto (fun s => x (σ j s) (∑ a, c a • b a)) (𝓝[≠] 0) (𝓝 (J c ⟨j, 0, hE.index_pos j⟩)) := by
    intro j
    rw [w513829, iteratedDeriv_zero]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact ((han c j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq c j)
  refine ⟨∑ a, c a • b a, by simpa [hc] using hlim i, fun j hj => ?_⟩
  have := hlim j
  rwa [hc, Pi.single_eq_of_ne fun h => hj (congrArg Sigma.fst h)] at this

private theorem w940809 {F : ℂ → ℂ} (hF : v028199.w038964 F (1 : ℕ)) {m n : ℕ} (h : m ≤ n) :
    v028199.w038964 (fun s => F s ^ n) m := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨|c| ^ n, ?_⟩
  filter_upwards [hc, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)] with s hs h1
  rw [zpow_natCast, pow_one] at hs
  rw [norm_pow, zpow_natCast]
  calc ‖F s‖ ^ n ≤ (|c| * ‖s‖) ^ n := by
        gcongr
        exact hs.trans (by gcongr; exact le_abs_self c)
    _ ≤ |c| ^ n * ‖s‖ ^ m := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg s) (mem_closedBall_zero_iff.1 h1) h) (by positivity)

theorem w267399.w567692 (hE : w267399 u Δ β e σ r) (H : w147075 φ f b u Δ x) (hM : w110100) :
    (w715738 φ β).ncard = Fintype.card ι := by
  choose p hp hlim using hE.v607141 H
  have hinj : Function.Injective p := fun i j hij => by_contra fun w713276 => by
    obtain ⟨y, h1, h0⟩ := hE.w944110 H hM i
    exact one_ne_zero ((tendsto_nhds_unique h1 (hlim i y)).trans
      (hij ▸ tendsto_nhds_unique (hlim j y) (h0 j (Ne.symm w713276))))
  have hrange : range p = w715738 φ β := by
    refine (range_subset_iff.2 hp).antisymm fun q hq => by_contra fun w713276 => ?_
    obtain ⟨y, h1, h0⟩ := w898936 (finite_range p) w713276
    obtain ⟨y', hy'⟩ := hE.v916542 H hM (y := y ^ k) fun i => by
      obtain ⟨G, hG, w860779⟩ := hE.v475013 H i y
      have w736210 : G 0 = 0 := (tendsto_nhds_unique
        ((hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' w860779) (hlim i y)).trans (h0 _ ⟨i, rfl⟩)
      simp only [map_pow]
      exact w940809 (w416717 hG w860779 (n := 1) fun m hm => by
        rwa [Nat.lt_one_iff.1 hm, iteratedDeriv_zero])
        (hE.sum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have := congrArg q hy'
    rw [map_pow, h1, one_pow, map_mul, map_sub, AlgHom.commutes, show q φ = β from hq] at this
    simp at this
  rw [← hrange, ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

end w439130.w705092.w742786
