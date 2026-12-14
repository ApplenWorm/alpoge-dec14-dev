import P.M94713

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology w341306 Filter
namespace w675311
namespace w792351
variable {N c : ℕ} {J : Type} {G : J → w704041 N} {z : Fin N → ℂ}

theorem w684590 (h : ∀ j, eval z (G j) = 0) {f : w704041 N} (hf : f ∈ gen G) : eval z f = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval z))).2 (Set.range_subset_iff.2 h) hf
theorem w305471 {f : w704041 N} (h : eval z f ≠ 0) : ∀ᶠ w in 𝓝 z, eval w f ≠ 0 := (continuous_eval f).continuousAt.eventually_ne h
theorem w199476 (ι : Fin c → J) : gen (G ∘ ι) ≤ gen G := Ideal.span_mono (Set.range_comp_subset_range ι G)

theorem v964276 (w269440 : w230632) (w942729 : w802996 c G) (hz : z ∈ v439092 G) (f g : w704041 N) {y : (Fin N → ℂ) → ℂ} (w464246 : AnalyticAt ℂ y z)
    (e : ∀ᶠ w in 𝓝[v439092 G] z, eval w f = eval w g * y w) : ∃ u f' : w704041 N, eval z u ≠ 0 ∧ u * f - f' * g ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := w942729 ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => w684590 hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨u, f', a, b⟩ := w269440 N c (G ∘ ι) κ z f g y (fun i => hz.2 _) n.2 w464246 (by
    filter_upwards [eventually_nhdsWithin_iff.1 e, w305471 n.1, eventually_ne_nhds hz.1] with w a b d k
    exact a ⟨d, fun j => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (w684590 k (m j)))).resolve_left b⟩)
  exact ⟨u, f', a, w199476 ι b⟩

theorem v113605 (lp : w504069) (w942729 : w802996 c G) (hz : z ∈ v439092 G) :
    ∃ (P : Ideal (w704041 N)) (h : w704041 N), P.IsPrime ∧ gen G ≤ P ∧ eval z h ≠ 0 ∧ ∀ f ∈ P, h * f ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := w942729 ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => w684590 hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨P, pr, hP⟩ := lp N c ℂ (G ∘ ι) κ z (fun i => hz.2 _) n.2
  obtain ⟨S, hS⟩ : P.FG := IsNoetherian.noetherian P
  choose! t t0 ht using fun f => (hP f).1
  have s : ∀ f ∈ S, f ∈ P := fun f hf => hS ▸ Ideal.subset_span hf
  refine ⟨P, ∏ f ∈ S, t f, pr, Ideal.span_le.2 (Set.range_subset_iff.2 fun j => (hP _).2 ⟨h, n.1, m j⟩), ?_, fun f hf => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f hf => t0 f (s f hf)
  · refine (Ideal.span_le (I := Submodule.comap (LinearMap.mulLeft (w704041 N) (∏ f ∈ S, t f)) (gen G))).2 (fun g hg => ?_) (hS.ge hf)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem t hg
    show (∏ f ∈ S, t f) * g ∈ gen G
    rw [hq, mul_right_comm]
    exact Ideal.mul_mem_right _ _ (w199476 ι (ht g (s g hg)))
end w792351
open w792351

theorem w554557 : w274341 → w504069 → w230632 → v806492 → w143681 := by
  intro _ lp w269440 w470490 N c k J _ G y B w942729 ho w236842 x hx
  obtain ⟨P, h, pr, le, h0, hh⟩ := v113605 lp w942729 hx
  have vp : ∀ w ∈ v439092 G, eval w h ≠ 0 → ∀ f ∈ P, eval w f = 0 := fun w hw n f hf =>
    (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (w684590 hw.2 (hh f hf)))).resolve_left n
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
  have sub : ∀ w, (∀ f ∈ P, eval w f = 0) → eval w (X l : w704041 N) ≠ 0 → w ∈ v439092 G := fun w a b =>
    ⟨fun e => b (by rw [e, eval_X]; rfl), fun j => a _ (le (Ideal.subset_span ⟨j, rfl⟩))⟩
  obtain ⟨f, g, w586492, fg⟩ := w470490 N P (X l) y B k pr (fun m => hl ((eval_X l).symm.trans (vp x hx h0 _ m)))
    (fun w hw => (ho w (sub w hw.1 hw.2)).imp fun _ a => ⟨a.1, a.2.filter_mono (nhdsWithin_mono _ fun v w573381 => sub v w573381.1 w573381.2)⟩)
    fun w a b => w236842 w (sub w a b)
  obtain ⟨y₀, a₀, e₀⟩ := ho x hx
  obtain ⟨u, f', u0, m⟩ := v964276 w269440 w942729 hx f g a₀ (by
    filter_upwards [e₀, mem_nhdsWithin_of_mem_nhds (w305471 h0), self_mem_nhdsWithin] with w a b d
    rw [← a, fg w (vp w d b)])
  refine ⟨h * u, h * f', by rw [map_mul]; exact mul_ne_zero h0 u0, fun z hz => ?_⟩
  rw [map_mul, map_mul, mul_assoc]
  by_cases n : eval z h = 0
  · rw [n, zero_mul, zero_mul]
  refine congrArg _ (by_contra fun ne => ?_)
  obtain ⟨y₁, a₁, e₁⟩ := ho z hz
  have w130284 : ContinuousAt (fun w => eval w f' - eval w u * y₁ w) z :=
    (continuous_eval f').continuousAt.sub ((continuous_eval u).continuousAt.mul a₁.continuousAt)
  obtain ⟨u', f'', w479562, m'⟩ := v964276 w269440 w942729 hz g 0 a₁ (by
    filter_upwards [e₁, mem_nhdsWithin_of_mem_nhds (w305471 n), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (w130284.eventually_ne (y := 0) (by rw [← e₁.self_of_nhdsWithin hz]; exact sub_ne_zero.2 ne))] with w a b d e
    have k := w684590 d.2 m
    rw [map_sub, map_mul, map_mul, fg w (vp w d b), a] at k
    rw [map_zero, zero_mul]
    exact (mul_eq_zero.1 (show eval w g * (eval w f' - eval w u * y₁ w) = 0 by linear_combination -k)).resolve_right e)
  rw [mul_zero, sub_zero] at m'
  exact w479562 (vp z hz n _ ((pr.mem_or_mem (le m')).resolve_right w586492))

end w675311
