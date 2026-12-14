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
  rw [← Real.sqrt_sq dist_nonneg, v758105, ← w206583, ← w206583, w560912.w129695, w560912.w744319,
    w560912.w129695, w560912.w669734]
  congr 1
  rw [show w357961.v296260 (M.Sub Unit) = M.v296260 from rfl]
  ring

theorem w499979 (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (w381057 R z) z ≤ √M.v296260 + 1 := by
  filter_upwards [(w560912.w829514 z).eventually_le_const one_pos] with R hR
  refine (dist_triangle_left _ _ (z.v311397 R)).trans (add_le_add ?_ (by rwa [dist_comm]))
  exact (w560912.w756577 one_pos _).trans_eq (one_mul _)

theorem w203308 {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (w225675 x ^ 2 - w225675 y ^ 2) / 2 ≤ 4 * c * (w225675 z + 2 * c) := by
  have h₁ : w225675 x ≤ dist x z + w225675 z := dist_triangle x z 0
  have h₂ : w225675 y ≤ dist y z + w225675 z := dist_triangle y z 0
  have h₃ : w225675 z ≤ dist y z + w225675 y := dist_comm y z ▸ dist_triangle z y 0
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h₄ : (w225675 x - w225675 y) * (w225675 x + w225675 y) ≤ 4 * c * (2 * w225675 z + 4 * c) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (w603083 x) (w603083 y)) (by positivity)
  linarith

namespace w342987
variable (S : w342987 M)

theorem w154854 {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    w553964 (S.G.v494659 H ⊓ S.w856118 θ H) ≤ w553964 (S.L₀.step (H * S.h)) - w553964 (S.L₀.step (H * S.h + θ)) := by
  have h := w863387 (S.G.v494659 H ⊓ S.w856118 θ H) (S.L₀.step (H * S.h + θ))
  have bot : S.G.v494659 H ⊓ S.w856118 θ H ⊓ S.L₀.step (H * S.h + θ) = ⊥ := by
    rw [inf_assoc, inf_comm (S.w856118 θ H), w856118, (S.compl _).inf_eq_bot, inf_bot_eq]
  have le : S.G.v494659 H ⊓ S.w856118 θ H ⊔ S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) :=
    sup_le (inf_le_left.trans (S.ge H).le) (S.L₀.anti (by linarith))
  rw [bot, w629957] at h
  linarith [w168669 le]

theorem w304471 (hh : 0 < S.h) (ha : ∀ a, S.L₀.v008408 {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → w553964 (w839332 S.G (S.w856118 θ) N) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₀, h'⟩ := (((w560912.w221226 S.L₀).eventually_le_const h3).and
    ((w560912.w221226 S.L').eventually_le_const h3)).exists
  obtain ⟨N, hN⟩ := exists_nat_ge (n / S.h)
  have hN : (n : ℝ) ≤ N * S.h := (div_le_iff₀ hh).1 hN
  have lim : Tendsto (fun θ : ℝ => ∑ H ∈ Finset.Ico (-N : ℤ) N,
      (w553964 (S.L₀.step (H * S.h)) - w553964 (S.L₀.step (H * S.h + θ)))) (𝓝 0) (𝓝 (∑ _H ∈ Finset.Ico (-N : ℤ) N, 0)) := by
    refine tendsto_finsetSum _ fun H _ => ?_
    have : Tendsto (fun θ : ℝ => H * S.h + θ) (𝓝 0) (𝓝 (H * S.h)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (H * S.h)
    have := ((S.L₀.w844834 (ha _)).tendsto.comp this).const_sub (val (S.L₀.step (H * S.h)))
    rwa [sub_self] at this
  rw [Finset.sum_const_zero] at lim
  refine ⟨N, (lim.eventually_le_const h3).mono fun θ hθ h => (w784530 _).trans ?_⟩
  have t₀ : w553964 (S.G.v494659 N) ≤ ε / 3 := by
    rw [S.ge]; exact (w168669 (S.L₀.anti (by simpa using hN))).trans h₀
  have t' : w553964 (S.G.v269580 (-N)) ≤ ε / 3 := by
    rw [S.lt]; exact (w168669 (S.L'.anti (by simpa using hN))).trans h'
  linarith [Finset.sum_le_sum fun H (_ : H ∈ Finset.Ico (-N : ℤ) N) => S.w154854 h H]

variable [Infinite K]

def v414455 (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : w527648 M, dist (T.v319415.v565840.v892529 v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem w986617 (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.v414455 v Λ → ∀ᶠ R in atTop,
    (w225675 (S.w501155 hΛ R).x₁ ^ 2 - w225675 ((S.w501155 hΛ R).v319415.v565840.v892529 v) ^ 2) / 2 ≤ E * Λ := by
  set c : ℝ := 2 * √M.v296260 + 1 with hc
  have μ := Real.sqrt_nonneg M.v296260
  refine ⟨4 * c * (w225675 S.L₁ + 2 * c), fun Λ hΛ h₁ hfix => ?_⟩
  filter_upwards [w499979 (Λ • S.L₀), w499979 (Λ • S.L₁),
    w499979 ((Λ • S.L').v933416 1)] with R d₀ d₁ d'
  have d'' := dist_triangle (w381057 R ((Λ • S.L').v933416 1)) ((Λ • S.L').v933416 1) (Λ • S.L')
  rw [w916549] at d''
  have hx : dist (S.w501155 hΛ R).x₁ (Λ • S.L₁) ≤ c := d₁.trans (by linarith)
  have hy : dist ((S.w501155 hΛ R).v319415.v565840.v892529 v) (Λ • S.L₁) ≤ 3 * c :=
    (hfix _).trans ((add_le_add (add_le_add d₀ d₁) d'').trans (by linarith))
  refine (w203308 hx hy).trans ?_
  have : (1 : ℝ) ≤ Λ := h₁
  rw [w889675, mul_assoc (4 * c)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem w762159 {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (w573381 : v ≠ 0) (hfix : ∀ e, S.v414455 v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    w919496.rel ((S.L₁.step β).v945542 (S.G.v688623 (w615494 K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ w553964 (w839332 S.G (S.w856118 (1 / p ^ (j + a))) N) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨E, hE⟩ := S.w986617 v
  have lim : Tendsto (fun b : ℕ => E * p ^ (j + a) / (p : ℝ) ^ b + w553964 (w839332 S.G (S.w856118 (1 / p ^ (j + a))) N)) atTop
      (𝓝 (0 + _)) := ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + b) ≠ 0 := by positivity
  have mul : Tendsto (fun k : ℕ => p ^ (a + b) * (p ^ n * k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int : ∀ c : ℤ, ∀ᶠ R : ℕ in atTop, c ≤ R := fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k, hk, hN, hβ⟩ := (mul.eventually ((hE _ hΛ (one_le_pow₀ (by exact_mod_cast hp.le)) (hfix _)).and
    ((int ((p ^ (a + b) : ℕ) * N)).and (int (|⌊((p : ℝ≥0) ^ (j + a + b) : ℝ≥0) * β⌋| + 2 * (p ^ b : ℕ) +
      (p ^ (a + b) * n : ℕ)))))).exists
  refine (S.w687889 p hΛ (θ := 1 / p ^ (j + a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ w573381).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring

theorem w161648 {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.v008408 {a} = 0) {v : K × K} (w573381 : v ≠ 0)
    (hfix : ∀ e, S.v414455 v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).v945542 (S.G.v688623 (w615494 K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β - n * S.h)]
  refine le_iInf₂ fun γ hγ => w919496.w427529 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.w304471 (by rw [hh]; positivity) ha hε
  obtain ⟨a, h₁, h₂⟩ := ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (w919496.w895721 _ (S.L₁.anti (by linarith))).trans
    ((S.w762159 p hh w573381 hfix n a β N).trans (h₁ (by positivity)))

end w342987
end w357961.w080701.w072085
