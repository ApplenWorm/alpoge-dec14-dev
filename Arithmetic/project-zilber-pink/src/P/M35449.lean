module

public import P.M10802
import P.M46329
import P.M43079
import P.M11041
import P.M07387

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w877358
variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w879141 {y y' : w560912 𝔏} (hy : (Set.range y.step).Finite)
    (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.w199037 (y.step a)) (v.T.w247121 (g * q) (v.w199037 (y'.step (a - g))))).toReal ≤
      dist (v.w893878 (q • y)) (v.w893878 (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have key := w706244.w879141 v (w560912.w534226 hy q) (w560912.w534226 hy' q)
    (q * a) (φ := g * q) (mul_nonneg hg q.2)
  rwa [w560912.w927538 hq, w560912.w927538 hq, mul_div_cancel_left₀ _ hq',
    show (q : ℝ) * a - g * q = q * (a - g) by ring, mul_div_cancel_left₀ _ hq'] at key

end w357961.w877358

namespace w357961.w075803
open w903466 w919496

namespace v232698
variable {R : w913560} {S : v232698 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.w599178}

private theorem w728708 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) :
    ∑ ℓ ∈ v928440 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ v928440 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have hL : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have w573381 : ∀ ℓ ∈ v928440 m, (0 : ℝ) < m.factorization ℓ := fun ℓ h => v996350.w987527 ⟨ℓ, h⟩
  have hl : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
  have hsum : ∑ ℓ ∈ v928440 m, Real.log ℓ * m.factorization ℓ = Real.log m := by
    have h1 := v996350.w296429 hm
    rw [Finset.sum_coe_sort (v928440 m) (fun ℓ => v996350.w021575 m ℓ * m.factorization ℓ)] at h1
    simp only [v996350.w021575, div_mul_eq_mul_div, ← Finset.sum_div] at h1
    exact (div_eq_one_iff_eq hL.ne').1 h1
  calc ∑ ℓ ∈ v928440 m, Real.log ℓ * d ℓ
      = ∑ ℓ ∈ v928440 m, √(Real.log ℓ * m.factorization ℓ) *
          (√(Real.log ℓ / m.factorization ℓ) * d ℓ) := by
        refine Finset.sum_congr rfl fun ℓ h => ?_
        have e : Real.log ℓ * m.factorization ℓ * (Real.log ℓ / m.factorization ℓ) =
            Real.log ℓ * Real.log ℓ := by field_simp [(w573381 ℓ h).ne']
        rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hl ℓ) (w573381 ℓ h).le), e,
          Real.sqrt_mul_self (hl ℓ)]
    _ ≤ √(∑ ℓ ∈ v928440 m, √(Real.log ℓ * m.factorization ℓ) ^ 2) *
          √(∑ ℓ ∈ v928440 m, (√(Real.log ℓ / m.factorization ℓ) * d ℓ) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(Real.log m) * √(∑ ℓ ∈ v928440 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) := by
        rw [← hsum]
        congr 2 <;> refine Finset.sum_congr rfl fun ℓ h => ?_
        · exact Real.sq_sqrt (mul_nonneg (hl ℓ) (w573381 ℓ h).le)
        · rw [mul_pow, Real.sq_sqrt (div_nonneg (hl ℓ) (w573381 ℓ h).le)]
    _ = _ := by
        rw [Real.sqrt_div' _ hL.le, mul_div_assoc', eq_div_iff (Real.sqrt_pos.2 hL).ne',
          mul_right_comm, Real.mul_self_sqrt hL.le]

private theorem w719118 (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.w862484 m φ (w.w219048.step a) (w'.w219048.step (a - φ)) ≤ ∑ ℓ ∈ v928440 m, Real.log ℓ *
      dist ((S.A.pl ℓ).v885041 ((m.factorization ℓ : ℝ≥0) • w))
        ((S.A.pl ℓ).v885041 ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ h => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have w573381 : (m.factorization ℓ : ℝ≥0) ≠ 0 := by
    exact_mod_cast (v996350.w987527 ⟨ℓ, h⟩).ne'
  have hc : (Set.range w.w219048.step).Finite := w560912.w083121 hw _
  have hc' : (Set.range w'.w219048.step).Finite := w560912.w083121 hw' _
  have key := (S.A.pl ℓ).w879141 hc hc' w573381 a hφ
  rw [S.A.w922226, S.A.w922226, w877358.v885041, w877358.v885041, w560912.w500733, w560912.w500733]
  simpa only [NNReal.coe_natCast] using key

private theorem v208099.w142834 {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.v319415.ν (.fin u) x = S.v319415.ν (.fin u) x') (h : S.v208099 y x.1) (h' : S.v208099 y' x'.1)
    (b : ℝ) : S.v725453 u g (fun i => (y i).w219048.step (b * S.lam i))
      (fun i => (y' i).w219048.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  have fl := S.w797018 hu
  obtain ⟨hb, hx⟩ := fl.w284144 x y h
  obtain ⟨hb', hx'⟩ := fl.w284144 x' y' h'
  have hw := fl.w832431 _ _ hb hb'
  rw [← hx, ← hx', show (S.v485645 (.fin u)).ν x = (S.v485645 (.fin u)).ν x' from e, dist_self,
    zero_pow two_ne_zero] at hw
  set W := S.w506045 u (fun j ℓ => (S.A.pl ℓ).v885041 (((u j).factorization ℓ : ℝ≥0) • y j))
    (fun j ℓ => (S.A.pl ℓ).v885041 (((u j).factorization ℓ : ℝ≥0) • y' j)) with hW
  obtain ⟨C, hC⟩ := hu.2.1
  have hlim := hw.sqrt.const_mul (max C 0)
  rw [Real.sqrt_zero, mul_zero] at hlim
  refine le_of_tendsto_of_tendsto (S.w666804 hu hg _ _) hlim ?_
  filter_upwards [hu.1, hC, w352097.w388164 R, w352097.w582702 S]
    with i h2 w690237 w513829 hl
  have h2 : 2 ≤ u i := h2
  have hL : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have w605702 : (0 : ℝ) < S.lam i := by linarith
  have w274997 : Real.log (u i) ≤ max C 0 * R.J i := by
    have w219420 : (u i : ℝ) ≤ Real.exp (C * R.J i) := by simpa [v921748.u, w220534] using w690237
    refine ((Real.log_le_iff_le_exp (by positivity)).2 w219420).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  set d : Nat.Primes → ℝ := fun ℓ => dist ((S.A.pl ℓ).v885041 (((u i).factorization ℓ : ℝ≥0) • y i))
    ((S.A.pl ℓ).v885041 (((u i).factorization ℓ : ℝ≥0) • y' i))
  have key := (w719118 (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i)
    (φ := g * S.lam i)
    (mul_nonneg hg (Nat.cast_nonneg _))).trans (w728708 h2 d)
  have hX : √((∑ ℓ ∈ v928440 (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i)) =
      S.lam i * √(W i) := by
    have e2 : (∑ ℓ ∈ v928440 (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i) =
        (S.lam i : ℝ) ^ 2 * W i := by
      rw [hW, v232698.w506045]
      field_simp
      rfl
    rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq w605702.le]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ Real.log (u i) * (S.lam i * √(W i)) := hX ▸ key
    _ ≤ max C 0 * R.J i * (S.lam i * √(W i)) := by gcongr
    _ = _ := by ring

private theorem v208099.w213975 (h : S.v208099 y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).v463997) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have hlim := tendsto_const_nhds (x := b) |>.add h.1.mean.tendsto_div_nhds_zero
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [w352097.w582702 S] with i hl
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem w723408 {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.v319415.ν (.fin u) x = S.v319415.ν (.fin u) x') (h : S.v500975 T ≤ (S.v602423 x).step β)
    (h' : (S.v602423 x').step (β - g) ≤ S.v500975 T') : S.v725453 u g T T' ≤ 0 := by
  have hR := S.w851747 x
  have hR' := S.w851747 x'
  have w652651 : ∀ {V V' : S.w599178}, S.v500975 V ≤ S.v500975 V' → S.v725453 u g V V' ≤ 0 := fun hV =>
    (w417895 hu hg _ _).trans (by rw [w644840 hV, mul_zero])
  have key : ∀ b < β, S.v725453 u g T T' ≤
      (v921748.fin u).depth R * g * (val ((S.v602423 x').step (b - g)) - val ((S.v602423 x').step (β - g))) := by
    intro b hb
    have eY' : (fun i => (S.rep x' i).w219048.step (b * S.lam i - g * S.lam i)) =
        fun i => (S.rep x' i).step ((b - g) * S.lam i - -(S.rep x' i).v463997) := by
      funext i; simp [w560912.w219048, sub_mul]
    have hY : S.v500975 T ≤ S.v500975 fun i => (S.rep x i).w219048.step (b * S.lam i) := by
      exact h.trans (hR.w641944 (hR.w213975 b) hb)
    have hY' : S.v500975 (fun i => (S.rep x' i).w219048.step (b * S.lam i - g * S.lam i)) ≤
        S.v500975 (S.v651521 ((S.v602423 x').step (b - g))) := by
      rw [eY', w718080]; exact hR'.w239747 (hR'.w213975 (b - g)) le_rfl
    have hE : (S.v602423 x').step (β - g) ≤ (S.v602423 x').step (b - g) := (S.v602423 x').anti (by linarith)
    have h12 : S.v725453 u g (S.v651521 ((S.v602423 x').step (b - g))) (S.v651521 ((S.v602423 x').step (β - g))) ≤
        (v921748.fin u).depth R * g *
          (val ((S.v602423 x').step (b - g)) - val ((S.v602423 x').step (β - g))) := by
      refine (w417895 hu hg _ _).trans_eq ?_
      rw [w718080, w718080, rel, inf_eq_right.2 hE]
    have w791868 : S.v725453 u g (S.v651521 ((S.v602423 x').step (β - g))) T' ≤ 0 := w652651 (by rwa [w718080])
    linarith [w770105 hu hg T (fun i => (S.rep x i).w219048.step (b * S.lam i)) T', w652651 hY,
      w770105 hu hg (fun i => (S.rep x i).w219048.step (b * S.lam i))
        (fun i => (S.rep x' i).w219048.step (b * S.lam i - g * S.lam i)) T',
      v208099.w142834 hu hg e hR hR' b, w652651 hY',
      w770105 hu hg (fun i => (S.rep x' i).w219048.step (b * S.lam i - g * S.lam i))
        (S.v651521 ((S.v602423 x').step (b - g))) T',
      w770105 hu hg (S.v651521 ((S.v602423 x').step (b - g))) (S.v651521 ((S.v602423 x').step (β - g))) T']
  have hsub : Tendsto (fun b => b - g) (𝓝[<] β) (𝓝[<] (β - g)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right g).tendsto β).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun b hb => sub_lt_sub_right hb g)
  have ht := (((w560912.w945007 (S.v602423 x') (β - g)).comp hsub).sub_const
    (val ((S.v602423 x').step (β - g)))).const_mul ((v921748.fin u).depth R * g)
  rw [sub_self, mul_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall key)

end v232698
end w357961.w075803
