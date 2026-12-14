import P.M44600

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace w675311.w776185
open w341306.w776185

theorem w486187 : w623878 → w750898 → w108405 → w790365 → w480528 → w468015 := by
  intro h w138154 ol am w517237 n V _ _ _ G
  obtain ⟨C, hC⟩ := ol n V G
  refine ⟨max C 1, le_max_right _ _, fun Z X K ψ F r b l a hψ hb hl => ?_⟩
  obtain ⟨ht, w745081, hc, -⟩ := w138154 n V G Z X ψ F hψ
  obtain ⟨hk, hd⟩ := am n Z X ψ F hψ
  haveI := K.w907786.1
  have hu : Continuous fun q : ℝ × Z.M => ‖F q.2‖ ^ 2 / (X.g (ψ q.2)).det.re *
      ((pull (v797047 ψ q.2) (X.g (ψ q.2)) + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re) :=
    (hc.comp continuous_snd).mul hd
  have h1 := (w419764.v054060 K.μ hu).const_mul (C * (((n : ℝ) * a) ^ 2) ^ l.length)
  have h2 : w142498 (K.v500975 b (l.map Prod.fst) fun z => F z * (v511422 (v797047 ψ z)).det) ≤
      C * (((n : ℝ) * a) ^ 2) ^ l.length * ∫ x, ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (v797047 ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re) ∂K.μ := by
    refine ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    have e0 : 0 < ε := hε
    obtain ⟨⟨K'⟩, hK⟩ := h.w254642 n V G (Z.v382633 _ (hk ε e0))
    obtain ⟨-, b', hb'⟩ := hK K'
    obtain ⟨r1, r2⟩ := w517237 n V G Z K _ (hk ε e0) K'
    have s1 := r2 r _ b b' (l.map Prod.fst) _ hb hb' ht fun μ hμ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hμ
      obtain ⟨⟨-, w, hw⟩, h3, -⟩ := hl q hq
      refine ⟨fun x => ?_, h3⟩
      obtain ⟨c, c', W, W', h4, -⟩ := hw x
      exact ⟨c, W, h4⟩
    have s2 := hC (Z.v382633 _ (hk ε e0)) X K' ψ F hψ (fun z w => by
      show w671236 (X.g (ψ z)) (v797047 (Z := Z) ψ z w) ≤ w671236 (pull (v797047 (Z := Z) ψ z) (X.g (ψ z)) + (ε : ℂ) • Z.g z) w
      rw [w419764.w978021, (((h.w400965 n).1 _ (w745081 z)).2.2.2.2.2 _).2.1]
      exact le_add_of_nonneg_right (mul_nonneg e0.le (w419764.w146308 (Z.pos z).posSemidef w))) _ b' hb' l a
      fun q hq => ⟨(hl q hq).1, (hl q hq).2.2⟩
    refine s1.trans ?_
    rw [← r1 _ hc]
    refine le_trans (le_of_eq ?_) s2
    unfold v827334.v500975
    rw [List.map_map]
    rfl
  obtain ⟨-, t1, -, t2, w823203⟩ := h.w774718 n V G Z K _ ht
  obtain ⟨-, -, -, -, -, -, -, m1, -, -, w066881⟩ := h.w399263 K.S K.P ((h.w254642 n V G Z).2 K).1 r b hb
  have h3 : w142498 (K.v500975 b [] fun z => F z * (v511422 (v797047 ψ z)).det) = ∫ x, ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (v797047 ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re) ∂K.μ := by
    unfold v827334.v500975
    rw [List.map_nil, List.prod_nil, Matrix.one_mulVec, (m1 _).2.1 (w066881 _ t1 t2), Completion.norm_coe, w823203]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    obtain ⟨a1, -, -, -, -, a2⟩ := (h.w400965 n).1 _ (w745081 x)
    have a3 := ((h.w400965 n).2.1 _ (X.pos (ψ x))).1.ne'
    have w560602 := ((h.w400965 n).2.1 _ (Z.pos x)).1.ne'
    show ‖F x * (v511422 (v797047 ψ x)).det‖ ^ 2 / (Z.g x).det.re = ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (v797047 ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re)
    rw [Complex.ofReal_zero, zero_smul, add_zero, (a2 _).2.2.1, Complex.re_ofReal_mul, a1, norm_mul]
    field_simp
  rw [← h3] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ?_)
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

end w675311.w776185
