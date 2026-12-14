module
public import P.M93831
import P.M76596
import P.M52725
import P.M26091
import P.M74183
import P.M68071
import P.M28661

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

namespace w493711

theorem w114523 {x : ℝ} (hx : 10 ^ 6 ≤ x) : x ≤ ∑ P ∈ w139362 x (4 * x), Real.log P := by
  classical
  have hmem : ∀ P : Nat.Primes, P ∈ w139362 x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ w791921 (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := w791921 (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : ∑ P ∈ w139362 x (4 * x), Real.log P =
      ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  rw [heq]
  exact w883580.w367841.w997750 hx

theorem v457704 {x y : ℝ} (hy : 0 ≤ y) {P : Nat.Primes} (hP : P ∈ w139362 x y) : (P : ℝ) ≤ y := by
  have h1 : P ∈ w791921 y := (Finset.mem_filter.mp hP).1
  have h2 : (P : ℕ) < ⌊y⌋₊ + 1 :=
    Finset.mem_range.mp ((Finset.mem_subtype (p := Nat.Prime) (a := P)).mp h1)
  have h3 : (P : ℕ) ≤ ⌊y⌋₊ := by omega
  have h4 : ((P : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h3
  exact h4.trans (Nat.floor_le hy)

theorem w188049 {Ps : Finset Nat.Primes} (f : Nat.Primes → ℝ) (X Y : ℝ)
    (hL : 0 < ∑ P ∈ Ps, Real.log P)
    (h : -X - (∑ P ∈ Ps, Real.log P) * Y ≤ ∑ P ∈ Ps, Real.log P * f P) :
    ∃ P ∈ Ps, -X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y ≤ f P := by
  by_contra w713276
  push_neg at w713276
  have hne' : Ps.Nonempty := by
    rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
    · rw [h0, Finset.sum_empty] at hL
      exact absurd hL (lt_irrefl 0)
    · exact h0
  have hlt : ∑ P ∈ Ps, Real.log P * f P <
      ∑ P ∈ Ps, Real.log P * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) :=
    Finset.sum_lt_sum_of_nonempty hne' fun P hP =>
      mul_lt_mul_of_pos_left (w713276 P hP) (Real.log_pos (by exact_mod_cast P.2.one_lt))
  rw [← Finset.sum_mul] at hlt
  have hinv := mul_inv_cancel₀ hL.ne'
  have e : (∑ P ∈ Ps, Real.log P) * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) =
      -X - (∑ P ∈ Ps, Real.log P) * Y := by
    linear_combination (-X) * hinv
  linarith

theorem w766787 (w : w178017) {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (N : ℕ) (J : ∀ α, w.w514595 sc (q α) (a α)) (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1))
    (hX : w369767 fun ω k => X k ω) (g : w328301) :
    w.w726261 P (w.w300709 N J fun k => w205776 g (X k)) (w.v017853 N t Ω P A fun k => w205776 g (X k)) =
      w.w726261 P (w.w300709 N J X) (w.v017853 N t Ω P A X) := by
  have hU : ∀ k, w369767 (X k) := ((w834876 (E := X)).mp hX).1
  have w363308 : w.w300709 N J (fun k => w205776 g (X k)) = g • w.w300709 N J X := by
    unfold w178017.w300709 w178017.v377735
    rw [w093033]
    refine congrArg (w381257 Finset.univ) (funext fun k => ?_)
    exact ((J k.1).eqv g (X k) (hU k)).symm
  have w132038 : w.v017853 N t Ω P A (fun k => w205776 g (X k)) = g • w.v017853 N t Ω P A X := by
    unfold w178017.v017853
    rw [w093033]
    refine congrArg (w381257 _) (funext fun k => ?_)
    have hl : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) :=
      Loc.comp (hU k).1 (fun v : ZMod (q k.1) => ((v.val : ZMod (P : ℕ)), v.val / Ω k.1))
    rw [smul_comm g t.toNNReal, w700113 g hl]
    rfl
  have e1 := w.A.w504797 P g (w.v017853 N t Ω P A X) (w.w300709 N J X) ((w.A.pl P).v885041 (w.v017853 N t Ω P A X))
  unfold w178017.w726261
  rw [w363308, w132038, w058570.v050755, w058570.v050755, e1.1, e1.2]

end w493711

theorem w968504 {T : ℝ} (hT : 4 * 10 ^ 6 ≤ T) (E : Finset Nat.Primes)
    (hE : (E.card : ℝ) * Real.log T ≤ T / 8) :
    T / 8 ≤ ∑ P ∈ w139362 (T / 4) T \ E, Real.log P := by
  classical
  have hx : (10 : ℝ) ^ 6 ≤ T / 4 := by linarith
  have w749115 := w493711.w114523 hx
  rw [show 4 * (T / 4) = T by ring] at w749115
  have w404670 : 0 ≤ T := by linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (w139362 (T / 4) T) (fun P => P ∈ E)
    fun P : Nat.Primes => Real.log P
  have w660186 : ∑ P ∈ (w139362 (T / 4) T).filter (fun P => P ∈ E), Real.log P ≤ (E.card : ℝ) * Real.log T := by
    calc ∑ P ∈ (w139362 (T / 4) T).filter (fun P => P ∈ E), Real.log P
        ≤ ∑ P ∈ (w139362 (T / 4) T).filter (fun P => P ∈ E), Real.log T :=
          Finset.sum_le_sum fun P hP => Real.log_le_log (by exact_mod_cast P.2.pos)
            (w493711.v457704 w404670 (Finset.mem_filter.mp hP).1)
      _ = (((w139362 (T / 4) T).filter (fun P => P ∈ E)).card : ℝ) * Real.log T := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (E.card : ℝ) * Real.log T := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
          exact_mod_cast Finset.card_le_card fun P hP => (Finset.mem_filter.mp hP).2
  rw [Finset.sdiff_eq_filter]
  linarith

theorem w618676 (hH : w416668) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      Ps ⊆ w139362 (sc.T / 4) sc.T → sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P →
    ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1), w369767 (fun ω k => X k ω) →
      N * ∑ α ∈ A, w942090 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
        w.w726261 P (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω P A X) := by
  obtain ⟨c₂, c₀, w378092⟩ := w495518 hH
  refine ⟨max c₀ (c₂ + 3), ?_⟩
  intro c' hc' w hI sc g S z hM σ hσ w274796 N a q Ω hq hF J A Ps hPs w749115
  have hc0 : c₀ ≤ c' := le_trans (le_max_left _ _) hc'
  have w009678 : c₂ + 3 ≤ c' := le_trans (le_max_right _ _) hc'
  have hz : (100 : ℝ) ≤ z := hM.w297860
  have hS : (100 : ℝ) ≤ S := hz.trans hM.w687568
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hβ : 0 < g.β := g.w751549
  have w166467 : S ^ c₂ * S ^ 3 ≤ sc.T := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hS1 w009678).trans hM.w247389
  have w240912 : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h3 : S ^ 3 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    have w715732 : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) hS 3
    have e : (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
    linarith [hM.w247389]
  have w735590 : 0 < sc.T := by linarith
  have w262360 : 0 < ∑ P ∈ Ps, Real.log P := by linarith
  by_cases hex : ∃ X₀ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1), w369767 fun ω k => X₀ k ω
  swap
  · push_neg at hex
    obtain ⟨P, hP⟩ : Ps.Nonempty := by
      rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
      · rw [h0, Finset.sum_empty] at w262360
        exact absurd w262360 (lt_irrefl 0)
      · exact h0
    exact ⟨P, hP, fun X hX => absurd hX (hex X)⟩
  obtain ⟨X₀, w640087⟩ := hex
  have hrange : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T := by
    intro P hP
    have hmem := hPs hP
    have h1 : sc.T / 4 ≤ (P : ℝ) := (Finset.mem_filter.mp hmem).2
    have h2 := w493711.v457704 w735590.le hmem
    have h3 := hM.w419725
    constructor <;> linarith
  have hl := w378092 c' hc0 w hI sc g S z hM σ N a q Ω hF J A Ps hrange X₀ w640087
  obtain ⟨w290106, hMr⟩ : ∃ w290106 : ℝ, w290106 = ((Fintype.card σ * N : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hMr] at hl ⊢
  obtain ⟨P, hP, w022361⟩ := w493711.w188049 (Ps := Ps)
    (fun P => w.w726261 P (w.w300709 N J X₀) (w.v017853 N (w887499 sc g) Ω P A X₀) -
      N * ∑ α ∈ A, (w942090 sc.n (a α) - g.β / z ^ 2))
    (2 * w290106 * g.β * S ^ c₂) (w290106 * g.β / S ^ 3) w262360 (by refine le_trans (le_of_eq ?_) hl; ring)
  refine ⟨P, hP, fun X hX => ?_⟩
  obtain ⟨gg, hgg⟩ := w369767.conj w640087 hX
  have w522222 : X = fun k => w205776 gg (X₀ k) := by
    funext k ω
    exact (congrFun (congrFun hgg ω) k).symm
  subst w522222
  rw [w493711.w766787 w N J (w887499 sc g) Ω P A X₀ w640087 gg]
  have hu : 0 ≤ w290106 * g.β := mul_nonneg (by rw [hMr]; positivity) hβ.le
  have hA : S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ ≤ 8 / S ^ 3 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ w262360 (by positivity)]
    linarith
  have w299581 : 17 / S ^ 3 ≤ 1 / z ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have w055033 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) hM.w687568 2
    have hS2 : 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
    have e : S * S ^ 2 = S ^ 3 := by ring
    nlinarith [sq_nonneg z]
  have e1 := mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu)
  have e2 := mul_le_mul_of_nonneg_left w299581 hu
  have hneg : 2 * w290106 * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ + w290106 * g.β / S ^ 3 ≤ w290106 * g.β / z ^ 2 := by
    have r1 : 2 * w290106 * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ =
        2 * (w290106 * g.β) * (S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹) := by ring
    have r2 : 2 * (w290106 * g.β) * (8 / S ^ 3) + w290106 * g.β / S ^ 3 = w290106 * g.β * (17 / S ^ 3) := by ring
    have w080042 : w290106 * g.β / z ^ 2 = w290106 * g.β * (1 / z ^ 2) := by ring
    rw [r1, w080042]
    linarith
  have hsum : (N : ℝ) * ∑ α ∈ A, (w942090 sc.n (a α) - g.β / z ^ 2) =
      N * ∑ α ∈ A, w942090 sc.n (a α) - N * ((A.card : ℝ) * (g.β / z ^ 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ w290106 * g.β / z ^ 2 := by
    have hc : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    have hqz : 0 ≤ g.β / z ^ 2 := div_nonneg hβ.le (sq_nonneg z)
    calc (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ N * ((Fintype.card σ : ℝ) * (g.β / z ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hqz) (Nat.cast_nonneg N)
      _ = w290106 * g.β / z ^ 2 := by
          rw [hMr]
          push_cast
          ring
  have w694113 : 2 * w290106 * g.β / z ^ 2 = 2 * (w290106 * g.β / z ^ 2) := by ring
  rw [w694113]
  linarith

end w920300
