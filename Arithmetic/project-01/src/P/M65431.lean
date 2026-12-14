import P.M62199
import P.M27264

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

theorem w130405.w033662 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V) (L : w175199) (a : ℂ)
    (X Y : E n →L[ℝ] E n) : G.w076561 (a • X + Y) = a • G.w076561 X + G.w076561 Y := by
  unfold w451715.w076561
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : w833574 j ∘L v034485 (a • X + Y) = a • (w833574 j ∘L v034485 X) + w833574 j ∘L v034485 Y := by
    rw [((L n).2.2 a X Y).1]
    exact w130405.w314679 j a _ _
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem w130405.w706911 (h : v285448) {n : ℕ} (Z : w990568 n) {μ μ' : Z.M → E n →L[ℝ] E n} (h1 : w645109 μ) (h2 : w645109 μ') (a : ℂ) :
    w645109 (a • μ + μ') := fun x => by
  obtain ⟨c, W, hW⟩ := h1 x
  obtain ⟨c', W', hW'⟩ := h2 x
  obtain ⟨U, l⟩ : ∃ U, v113175 μ' c U x := ⟨_, (h.w525505 n Z c' c x hW'.1 hW.1 hW'.2.1 hW.2.1).1 μ' W' hW'⟩
  refine ⟨c, a • W + U, hW.1, hW.2.1, ?_⟩
  filter_upwards [hW.2.2, l.2.2, c.open_target.mem_nhds (c.map_source hW.2.1)] with y p q t
  have e1 : w225892 (a • μ + μ') c y = a • w225892 μ c y + w225892 μ' c y :=
    w130405.w238708 ((h.w400965 n).1 _ (((h.D1 n Z).1 c hW.1).2 y t).2).2.1 a (μ (c.symm y)) (μ' (c.symm y)) (toP c y)
  refine ⟨(w130405.v248192 p.1 q.1 a).1, ?_⟩
  rw [e1, (w130405.v248192 p.1 q.1 a).2, ((h.w400965 n).2.2 a (w225892 μ c y) _).1, ((h.w400965 n).2.2 a (fderiv ℝ W y) _).1, p.2, q.2]

theorem w757205 : w623878 → w012867 := fun h n V _ _ _ G Z K r b hb μ μ' h1 h2 => by
  have act : ∀ ν : Z.M → E n →L[ℝ] E n, w645109 ν → ∀ s x, K.ι (K.w076561 ν s) x = G.w076561 (ν x) (K.ι s x) :=
    fun ν k => (h.K1 n V G Z K ν k).1
  have lin : ∀ ν ν' : Z.M → E n →L[ℝ] E n, w645109 ν → w645109 ν' → ∀ a : ℂ, K.w076561 (a • ν + ν') = a • K.w076561 ν + K.w076561 ν' :=
    fun ν ν' w456038 w475049 a => (h.w655658 n V G Z K).2.1 _ _ fun s x => by
      have e : G.w076561 (a • ν x + ν' x) (K.ι s x) = a • G.w076561 (ν x) (K.ι s x) + G.w076561 (ν' x) (K.ι s x) :=
        congrArg (fun T : V →L[ℂ] V => T (K.ι s x)) (w130405.w033662 G h.w400965 a (ν x) (ν' x))
      show K.ι (a • K.w076561 ν s + K.w076561 ν' s) x = G.w076561 (a • ν x + ν' x) (K.ι s x)
      rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, act ν w456038, act ν' w475049]
  obtain ⟨-, -, -, -, -, -, -, -, w069654, w976532, -⟩ := h.w399263 K.S K.P ((h.w254642 n V G Z).2 K).1 r b hb
  refine ⟨fun a => ⟨w130405.w706911 h.tov285448 Z h1 h2 a, lin μ μ' h1 h2 a⟩, fun w246440 => ?_, fun c c0 hc => ?_⟩
  · rw [w130405.w301269] at w246440
    have := (w976532 K.P.w199037 (by simp)).2.1 _ ((h.K1 n V G Z K _ (w130405.w706911 h.tov285448 Z h2 h1 (-1))).2.2.2.2.2 w246440)
    rw [lin μ' μ h2 h1, map_add, map_smul, neg_one_smul, neg_add_eq_zero] at this
    exact this.symm
  · have n0 : (0 : ℝ) ≤ n * c := mul_nonneg (Nat.cast_nonneg n) c0
    have w183657 : ‖K.w076561 μ‖ ≤ n * c := ContinuousLinearMap.opNorm_le_bound _ n0 fun s =>
      (h.w119529 n V G Z K).2.1 s _ _ n0 fun x => by
        obtain ⟨d0, de, -⟩ := (h.w400965 n).2.1 _ (Z.pos x)
        unfold w225675
        rw [act μ h1]
        exact w130405.v485831 d0 de n0 (h.w167404 n V G (Z.g x) (μ x) c (Z.pos x) (hc x) (K.ι s x))
    have e := ((h.M0 r).2 (w718061 b (K.w076561 μ)) 1).2.2.2.1
    rw [Matrix.mul_one] at e
    rw [e]
    refine (Finset.sum_le_sum (g := fun _ => ((n : ℝ) * c) ^ 2) fun j _ => (w069654 _ _).trans ?_).trans (by simp)
    have e1 : w142498 (fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j) = 1 := w130405.v345744 j
    rw [e1, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) w183657 2

end w675311.w776185
