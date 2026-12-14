module
public import P.M53369
public import P.M26432
public import P.M80717

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace w357961.w080701.w072085
open w904492 w322504 w903466
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w916549 (x : M.F) : dist (x.v933416 1) x = √M.v296260 := by
  have h := v758105 (x.v933416 1) x
  rw [← w206583, ← w206583, w560912.w129695, w560912.w744319, w560912.w129695,
      w560912.w669734] at h
  rw [← Real.sqrt_sq dist_nonneg, h, w322504.w948958]
  congr 1
  ring

theorem w499979 (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (w381057 R z) z ≤ √M.v296260 + 1 := by
  filter_upwards [(w560912.w829514 z).eventually (gt_mem_nhds one_pos)] with R hR
  have h₁ : dist (w381057 R z) (z.v311397 R) ≤ √M.v296260 := by
    rw [w381057, dist_comm]
    exact (w560912.w756577 one_pos (z.v311397 R)).trans_eq (one_mul _)
  linarith [dist_triangle (w381057 R z) (z.v311397 R) z, dist_comm z (z.v311397 R)]

theorem w203308 {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (w225675 x ^ 2 - w225675 y ^ 2) / 2 ≤ 4 * c * (w225675 z + 2 * c) := by
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h0 : ∀ w : M.F, 0 ≤ w225675 w := fun w => dist_nonneg
  have hx' : w225675 x ≤ w225675 z + c := by unfold w225675; linarith [dist_triangle x z 0]
  have hy' : w225675 z - 3 * c ≤ w225675 y := by unfold w225675; linarith [dist_triangle z y 0, dist_comm y z]
  have hsq := pow_le_pow_left₀ (h0 x) hx' 2
  rcases le_or_gt (w225675 z) (3 * c) with h | h
  · nlinarith [h0 z, sq_nonneg (w225675 y), mul_nonneg (h0 z) (sub_nonneg.2 h)]
  · nlinarith [h0 z, pow_le_pow_left₀ (by linarith) hy' 2]

namespace w342987
variable (S : w342987 M)

theorem w154854 {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    w553964 (S.G.v494659 H ⊓ S.w856118 θ H) ≤ w553964 (S.L₀.step (H * S.h)) - w553964 (S.L₀.step (H * S.h + θ)) := by
  rw [S.ge, w856118]
  have hBA : S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) := S.L₀.anti (by linarith)
  have h0 : S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ)) ⊓ S.L₀.step (H * S.h + θ) = ⊥ :=
    eq_bot_iff.2
        ((inf_le_inf_right _ inf_le_right).trans
        (by rw [inf_comm]; exact (S.compl _).inf_eq_bot.le))
  have hm := w863387 (S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ))) (S.L₀.step (H * S.h + θ))
  rw [h0, w629957] at hm
  linarith [w367611.monotone (sup_le inf_le_left hBA : _ ⊓ S.L'.step (-(H * S.h + θ)) ⊔ _ ≤ _)]

theorem w304471 (hh : 0 < S.h) (ha : ∀ a, S.L₀.v008408 {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → w553964 (w839332 S.G (S.w856118 θ) N) ≤ ε := by
  have w208376 : (0 : ℝ) < ε / 3 := by linarith
  obtain ⟨n, hn₀, hn'⟩ := (((w560912.w221226 S.L₀).eventually (gt_mem_nhds w208376)).and
    ((w560912.w221226 S.L').eventually (gt_mem_nhds w208376))).exists
  obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) / S.h)
  have w807147 : (n : ℝ) ≤ N * S.h := by rwa [div_le_iff₀ hh] at hN
  refine ⟨N, ?_⟩
  let f : ℝ → ℝ := fun θ =>
    ∑ i ∈ Finset.Ico (-(N : ℤ)) N, (w553964 (S.L₀.step (i * S.h)) - w553964 (S.L₀.step (i * S.h + θ)))
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have : Tendsto f (𝓝 0) (𝓝 (∑ i ∈ Finset.Ico (-(N : ℤ)) N,
        (w553964 (S.L₀.step (i * S.h)) - w553964 (S.L₀.step (i * S.h + 0))))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.sub ?_
      have hθ : Tendsto (fun θ : ℝ => (i : ℝ) * S.h + θ) (𝓝 0) (𝓝 ((i : ℝ) * S.h)) := by
        simpa using (continuous_id.const_add ((i : ℝ) * S.h)).tendsto (0 : ℝ)
      rw [add_zero]
      exact (w560912.w844834 S.L₀ (ha (i * S.h))).tendsto.comp hθ
    simpa using this
  filter_upwards [hf.eventually (gt_mem_nhds w208376)] with θ hθ hθ₀
  have hsum : ∑ i ∈ Finset.Ico (-(N : ℤ)) N, w553964 (S.G.v494659 i ⊓ S.w856118 θ i) ≤ f θ :=
    Finset.sum_le_sum fun i _ => S.w154854 hθ₀ i
  have h₁ : w553964 (S.G.v494659 N) ≤ w553964 (S.L₀.step n) := by
    rw [S.ge]; exact w367611.monotone (S.L₀.anti (by push_cast; linarith))
  have h₂ : w553964 (S.G.v269580 (-N)) ≤ w553964 (S.L'.step n) := by
    rw [S.lt]; exact w367611.monotone (S.L'.anti (by push_cast; linarith))
  change w553964 (S.L₀.step n) < ε / 3 at hn₀
  change w553964 (S.L'.step n) < ε / 3 at hn'
  linarith [w784530 S.G (w856118 := S.w856118 θ) (T := N)]

variable [Infinite K]

def v414455 (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : w527648 M, dist (T.v319415.v565840.v892529 v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem w986617 (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.v414455 v Λ → ∀ᶠ R in atTop,
    (w225675 (S.w501155 hΛ R).x₁ ^ 2 - w225675 ((S.w501155 hΛ R).v319415.v565840.v892529 v) ^ 2) / 2 ≤ E * Λ := by
  have hm : 0 ≤ √M.v296260 := Real.sqrt_nonneg _
  refine ⟨4 * (2 * √M.v296260 + 1) * (w225675 S.L₁ + 2 * (2 * √M.v296260 + 1)), fun Λ hΛ w424689 hfix => ?_⟩
  filter_upwards [w499979 (Λ • S.L₀), w499979 (Λ • S.L₁),
    w499979 ((Λ • S.L').v933416 1)] with R h₀ h₁ h'
  have hf := hfix (S.w501155 hΛ R)
  have e₀ : (S.w501155 hΛ R).x₀ = w381057 R (Λ • S.L₀) := rfl
  have e₁ : (S.w501155 hΛ R).x₁ = w381057 R (Λ • S.L₁) := rfl
  have e' : (S.w501155 hΛ R).x' = w381057 R ((Λ • S.L').v933416 1) := rfl
  rw [e₀, e₁, e'] at hf
  have ht := dist_triangle (w381057 R ((Λ • S.L').v933416 1)) ((Λ • S.L').v933416 1) (Λ • S.L')
  have ha := w916549 (Λ • S.L')
  have hx : dist (S.w501155 hΛ R).x₁ (Λ • S.L₁) ≤ 2 * √M.v296260 + 1 := by rw [e₁]; linarith
  have hy : dist ((S.w501155 hΛ R).v319415.v565840.v892529 v) (Λ • S.L₁) ≤ 3 * (2 * √M.v296260 + 1) := by linarith
  have w827815 : (1 : ℝ) ≤ Λ := by exact_mod_cast w424689
  refine (w203308 hx hy).trans ?_
  rw [w889675]
  nlinarith
      [mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg (2 * √M.v296260 + 1))) (sub_nonneg.2 w827815),
    (dist_nonneg : 0 ≤ w225675 S.L₁)]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem w762159 {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (w573381 : v ≠ 0) (hfix : ∀ e, S.v414455 v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    w919496.rel ((S.L₁.step β).v945542 (S.G.v688623 (w615494 K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ w553964 (w839332 S.G (S.w856118 (1 / p ^ (j + a))) N) := by
  have hp : p.Prime := Fact.out
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨E, hE⟩ := S.w986617 v
  obtain ⟨J, w513829⟩ : ∃ J, n < p ^ J := ⟨n, Nat.lt_pow_self hp.one_lt⟩
  have key : ∀ m : ℕ, w919496.rel ((S.L₁.step β).v945542 (S.G.v688623 (w615494 K (-1) (-1) n)) : M.Sub
      Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤
        w553964 (w839332 S.G (S.w856118 (1 / p ^ (j + a))) N) + max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by
    intro m
    have hΛ : (p : ℝ≥0) ^ (j + a + m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hE _ hΛ (one_le_pow₀
        (by exact_mod_cast hp.one_lt.le)) (hfix _))
    set k := R₀ + N.natAbs + (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^
        (a + m) * n
      with hk
    have w942730 : k ≤ p ^ (a + m) * (p ^ J * k) :=
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos)).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
    have hQ : ((p ^ (a + m) : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * S.h := by
      rw [hh]
      push_cast
      field_simp
      ring
    have hW : ((p ^ m : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * (1 / p ^ (j + a)) := by
      push_cast
      field_simp
      ring
    have hN : ((p ^ (a + m) : ℕ) : ℤ) * N ≤ ((p ^ (a + m) * (p ^ J * k) : ℕ) : ℤ) := by
      have : N.natAbs ≤ p ^ J * k :=
        (by omega : N.natAbs ≤ k).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
      rw [Nat.cast_mul (p ^ (a + m))]
      exact mul_le_mul_of_nonneg_left (Int.le_natAbs.trans (by exact_mod_cast this)) (by positivity)
    have hβ : (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^ (a + m) * n ≤
        p ^ (a + m) * (p ^ J * k) := by omega
    have hrel := S.w687889 p hΛ hQ hW (pow_pos hp.pos m) (Nat.pow_le_pow_right hp.pos
        (by omega)) w513829 rfl hN
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast hβ) w573381
    have w841737 := hR₀ (p ^ (a + m) * (p ^ J * k)) (by omega)
    have h₂ : E * (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) / ((p ^ m : ℕ) : ℝ) ^ 2 ≤
        max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m :=
      calc _ = E * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by push_cast; field_simp; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    linarith [div_le_div_of_nonneg_right w841737 (by positivity : (0 : ℝ) ≤ ((p ^ m : ℕ) : ℝ) ^ 2)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (max E 0 * (p : ℝ) ^ (j + a) / ε)
  have w527694 : (m : ℝ) < (p : ℝ) ^ m := by exact_mod_cast Nat.lt_pow_self hp.one_lt
  have hle : max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m ≤ ε := by
    rw [div_le_iff₀ (pow_pos hp₀ m)]
    rw [div_lt_iff₀ hε] at hm
    nlinarith [mul_lt_mul_of_pos_left w527694 hε]
  linarith [key m]

theorem w161648 {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.v008408 {a} = 0) {v : K × K} (w573381 : v ≠ 0)
    (hfix : ∀ e, S.v414455 v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).v945542 (S.G.v688623 (w615494 K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : p.Prime := Fact.out
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have w723326 : ∀ a : ℕ, 0 < 1 / (p : ℝ) ^ (j + a) := fun a => one_div_pos.2
      (pow_pos (by linarith) _)
  have hh₀ : 0 < S.h := by simpa [hh] using w723326 0
  have hθ : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hp₁).comp (tendsto_atTop_mono (Nat.le_add_left · j) tendsto_id))
  refine w919496.w427529 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.w304471 hh₀ ha (half_pos hε)
  have hleft : Tendsto (fun a : ℕ => β - n * S.h - 1 / (p : ℝ) ^ (j + a)) atTop
      (𝓝[<] (β - n * S.h)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds (x := β - n * S.h)).sub hθ,
      Eventually.of_forall fun a => by simpa using w723326 a⟩
  have w107972 := (w560912.w945007 S.L₁ _).comp hleft
  obtain ⟨a, ha₁, ha₂⟩ := ((hθ.eventually hN).and
    (w107972.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))))).exists
  have w592079 : w553964 (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) < w553964 (S.L₁.step (β - n * S.h)) + ε /
      2 := ha₂
  have w112245 : S.L₁.step (β - n * S.h) ≤ S.L₁.step (β - n * S.h - 1 / p ^ (j + a)) :=
    S.L₁.anti (by linarith [w723326 a])
  have w424931 : w919496.rel (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h)) =
      w553964 (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) - w553964 (S.L₁.step (β - n * S.h)) := by
    rw [w919496.w759258, sup_eq_left.2 w112245]
    rfl
  have w631905 := w919496.w668624 (((S.L₁.step β).v945542 (S.G.v688623 (w615494 K (-1) (-1) n)) : M.Sub
      Unit))
    (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h))
  linarith [S.w762159 p hh w573381 hfix n a β N, ha₁ (w723326 a).le]

end w342987
end w357961.w080701.w072085
