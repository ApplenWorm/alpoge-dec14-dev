import P.M18148
import P.M15953
import P.M55107
import P.M54736
import P.M27597
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology w341306 MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace w675311
open w476904 w409229

theorem w011270 : v119115 → w605869 → w742713 → w727392 → v381901 → w568716 → v992012 := by
  intro _ w302158 sl co w414245 w942729 k E _ _ _ _ p m A₀ τ δ₀ δ₁ y hb hr hδ c
  obtain ⟨B₁, c₁, w971503, hs⟩ := w302158 k E p m A₀ τ δ₀ δ₁ y hb hr hδ
  obtain ⟨C, hC⟩ := w942729 p
  refine ⟨(c₁ + c) * (2 * p) + 2, ?_⟩
  rintro Δ A h δ σ J J' _ _ u u' θ ϑ ν G G' P B₀ w024994 hA w107538 S ⟨B', c', hsup⟩ ⟨M, hM⟩ w265582
  refine ⟨(1 + p) * (|C| * M * (B₁ * (1 + |B₀| * 2 ^ c)) ^ (2 * p) * 2 ^ ((c₁ + c) * (2 * p) + 2)), fun φ => ?_⟩
  obtain ⟨R, w316332⟩ : ∃ R, R = 1 + ‖fun i => φ (Subalgebra.inclusion h (y i))‖ := ⟨_, rfl⟩
  have w588463 : 1 ≤ R := w316332 ▸ le_add_of_nonneg_right (norm_nonneg _)
  have w542467 : ∀ i, ‖φ (Subalgebra.inclusion h (y i))‖ ≤ R := fun i => w316332 ▸
    (norm_le_pi_norm (fun i => φ (Subalgebra.inclusion h (y i))) i).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨Φ₀, s₀, e₀, n₀⟩ := hs (φ.comp (Subalgebra.inclusion h)) R w588463 w542467
  obtain ⟨un, Φ, s₁, e₁⟩ := (sl k E p m A₀ τ δ₀ δ₁ y hb hr hδ _ Φ₀ s₀).2 Δ A h w024994 hA
  obtain ⟨w575353, r1, r2⟩ := w570589 (B₀ := B₀) c₁ c w971503 w588463
  have d0 : aeval (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) Δ ≠ 0 := (un φ φ).1
  generalize (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) = w₀ at s₀ e₀ n₀ s₁ e₁ d0
  have w534402 : ∀ w : Fin p → ℂ, eval w (map (algebraMap k ℂ) Δ) = aeval w Δ := fun w => eval_map _ w Δ
  obtain ⟨V, w951878⟩ : ∃ V, V = {w ∈ Metric.ball w₀ (B₁ * (1 + |B₀| * 2 ^ c) * R ^ (c₁ + c))⁻¹ |
    eval w (map (algebraMap k ℂ) Δ) ≠ 0} := ⟨_, rfl⟩
  have w018320 : IsOpen V := w951878 ▸ Metric.isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have sub : ∀ w ∈ V, w ∈ Metric.ball w₀ (B₁ * R ^ c₁)⁻¹ ∧ aeval w Δ ≠ 0 := fun w a => by
    rw [w951878] at a
    exact ⟨Metric.ball_subset_ball r1 a.1, w534402 w ▸ a.2⟩
  have m₀ : w₀ ∈ V := w951878 ▸ ⟨Metric.mem_ball_self w575353, (w534402 w₀).symm ▸ d0⟩
  have sV : w166675 (fun i => Subalgebra.inclusion h (τ i)) V Φ :=
    ⟨w018320, fun a => (s₁.2.1 a).mono sub, fun w a => s₁.2.2 w (sub w a)⟩
  have w607904 : Φ w₀ = φ := (un _ _).2 ((e₁ w₀ (sub _ m₀).1 d0).trans e₀)
  have lo : ∀ w ∈ V, R / 2 ≤ 1 + ∑ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ^ 2 ∧
      ∀ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ≤ 2 * R := fun w a => w316332 ▸ low fun i => by
    have t := n₀ w (sub w a).1 i
    rw [← e₁ w (sub w a).1 (sub w a).2] at t
    exact t
  obtain ⟨w321856, e'⟩ := w793227 (p := p) co S w018320 sV.2.1
  have e : ∀ w ∈ V, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), v858917 ϑ (fun w => w910061 (Φ w : A →+* ℂ) G')
      (fun w => P.w910061 (Φ w : A →+* ℂ)) w v = w737743 ϑ δ G' P (Φ w) v := fun w a j v =>
    e' δ w j v v fun i x => w107538 V Φ sV w a x (v i)
  have h1 := hC (fun w => ‖w737743 ϑ δ G' P (Φ w) ![]‖ ^ 2) w₀ _ _
    (ν (w910061 (Φ w₀ : A →+* ℂ) G') (P.w910061 (Φ w₀ : A →+* ℂ)) * (B' * (2 * R) ^ c') ^ 2) _ w575353 r2 ((w534402 w₀).symm ▸ d0) fun w a b => by
      have w383109 : w ∈ V := w951878 ▸ ⟨a, b⟩
      have n0 := norm_pos_iff.2 (w476904.v164908 co S δ (Φ w))
      refine ⟨?_, by positivity, ?_, fun z => ?_⟩
      · obtain ⟨n, T, w130284, -, w499379⟩ := S.iter.w499379 p _ _ _ _ w321856 w w383109
        obtain ⟨η, w089015, eη⟩ := w499379 0 ![]
        refine ((v990159 w130284 w089015.continuousAt).pow 2).congr ?_
        filter_upwards [eη, w018320.mem_nhds w383109] with w' a b
        exact congrArg (fun t => ‖t‖ ^ 2) (a.symm.trans (e w' b _ _))
      · rw [← e w w383109, v714144 (f := fun w => ν (w910061 (Φ w : A →+* ℂ) G') (P.w910061 (Φ w : A →+* ℂ))) (w951878 ▸ w414245 p w₀ _ _)
          (S.iter.const p _ _ _ _ w321856) m₀ w383109]
        refine S.iter.sup p _ _ _ _ w321856 w w383109 _ fun x w382937 β h0 t ht => ?_
        have o := (w660725 G' _ x).2 w382937
        have w918091 : eval₂ (Φ w : A →+* ℂ) x (P.h β) ≠ 0 := eval_map (Φ w : A →+* ℂ) x (P.h β) ▸ h0
        simp only [w362726] at ht
        have q := hsup (Φ w) (2 * R) (by linarith) (lo w w383109).2 x o β w918091 t fun i =>
          ⟨fun a => (w646946 (((S.patch.w715738 ℂ _ x o).2 β w918091).1 i) _).1 ((ht i).1 a), (ht i).2⟩
        simpa only [w689945.w910061, eval_map] using q
      · have w694113 : ∀ᶠ s : ℂ in 𝓝 0, w + s • z ∈ V :=
          (by fun_prop : ContinuousAt (fun s : ℂ => w + s • z) 0).eventually_mem (w018320.mem_nhds (by simpa using w383109))
        refine w409229.v479243 (S.iter.first p _ _ _ _ w321856 w w383109 (e w w383109 _ _ ▸ w476904.v164908 co S δ (Φ w)) z)
          (w694113.mono fun s a => by rw [e _ a]) (neg_le_neg ?_)
        rw [e w w383109, e w w383109, div_le_iff₀ (by positivity), ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (w265582 (Φ w) (2 * R) z (by linarith) (lo w w383109).2) 2
  rw [← w951878, w607904] at h1
  refine v952775 (sq_nonneg _) (by positivity) w588463 h1 ?_ ?_
  · obtain ⟨D, x, β, hD, hm⟩ := S.iter.mass p _ _ _ _ w321856 ((S.ne φ).elim fun _ h => h.elim fun β _ => ⟨β⟩)
    refine le_trans ?_ (hM V Φ D x β sV fun i => ⟨(hD i).1, fun z a => ?_⟩)
    swap
    · obtain ⟨a1, a2, a3, w560602, w531508⟩ := (hD i).2 z a
      exact ⟨a1, a2, eval_map (Φ z.1 : A →+* ℂ) (x i z) (P.h (β i)) ▸ a3, w560602.mono fun _ b => (w660725 G' _ _).2 b, w531508⟩
    have t := w322785 D (fun i z => ‖(P.w910061 (Φ z.1 : A →+* ℂ)).v489398 (RingHom.id ℂ) (β i) (x i z)
      fun a => fderiv ℂ (x i) z (0, Pi.single a 1)‖ₑ ^ 2) (fun i => (hD i).1) fun i z a => by
        obtain ⟨a1, a2, a3, -⟩ := (hD i).2 z a
        have b := (((w675311.w776185.w283619 σ J J' p _ _ _ _ w321856 z.1 a1 (x i z) (β i)).2.2 a3).2
          fun a => fderiv ℂ (x i) z (0, Pi.single a 1)).continuousAt
        have b' : ContinuousAt (fun z => ((x i z, z.1), fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) z :=
          (a2.continuousAt.prodMk continuousAt_fst).prodMk (continuousAt_pi.2 fun a =>
            a2.fderiv.continuousAt.clm_apply continuousAt_const)
        exact ((ENNReal.continuous_pow 2).continuousAt.comp (ContinuousAt.comp (f := fun z => ((x i z, z.1),
          fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) b b').enorm).continuousWithinAt
    refine (mul_le_mul_left (((setLIntegral_mono' w018320.measurableSet fun w a => e w a _ _ ▸ hm w a).trans
      (setLIntegral_le_lintegral _ _)).trans_eq t) _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hD i).1 fun z a => ?_
    rw [w008630]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (lo _ ((hD i).2 z a).1).1 _)) _
  · have t : ∑ i, ‖φ (Subalgebra.inclusion h (τ i))‖ ^ 2 ≤ ∑ _i : Fin p, R ^ 2 := Finset.sum_le_sum fun i _ => by
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      rw [← (Subtype.ext hl : y l = τ i)]
      exact pow_le_pow_left₀ (norm_nonneg _) (w542467 l) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
    nlinarith [one_le_pow₀ (n := 2) w588463]

end w675311
