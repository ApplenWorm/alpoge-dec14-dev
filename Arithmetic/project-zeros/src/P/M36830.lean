module

public import P.M78582
public import P.M01336
public import P.M51831

@[expose] public section

namespace w920300.v850939

open w883580 w883580.Field.v690086 w920300.w700314
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem w265940 {G ι : Type} [Fintype G] [Fintype ι] (w501155 : ι → G) (start : ι → ℕ)
    {η β l : ℝ} (hη : 0 < η) (hβ : 0 < β) (hl : 0 ≤ l) (hw : ∀ i, (start i : ℝ) * η + β ≤ l)
    (hd : ∀ i j, i ≠ j → w501155 i = w501155 j →
      (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) :
    (Fintype.card ι : ℝ) ≤ Fintype.card G * (l / β + 1) := by
  classical
  have key : ∀ a b : ι, (start a : ℝ) * η + β < start b * η →
      ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start b : ℝ) * η / β⌋₊ := by
    intro a b hab
    have h0 : 0 ≤ (start a : ℝ) * η / β := by positivity
    have h1 : (start a : ℝ) * η / β + 1 ≤ (start b : ℝ) * η / β := by
      rw [div_add_one hβ.ne', div_le_div_iff_of_pos_right hβ]
      linarith
    calc ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start a : ℝ) * η / β⌋₊ + 1 := Nat.lt_succ_self _
      _ = ⌊(start a : ℝ) * η / β + 1⌋₊ := (Nat.floor_add_one h0).symm
      _ ≤ ⌊(start b : ℝ) * η / β⌋₊ := Nat.floor_le_floor h1
  have w313712 : ∀ g : G, (((Finset.univ.filter fun i => w501155 i = g).card : ℕ) : ℝ) ≤ l / β + 1 := by
    intro g
    have w428092 : ∀ i ∈ Finset.univ.filter (fun i => w501155 i = g),
        ⌊(start i : ℝ) * η / β⌋₊ ∈ Finset.range (⌊l / β⌋₊ + 1) := by
      intro i _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      rw [div_le_div_iff_of_pos_right hβ]
      linarith [hw i]
    have hinj : Set.InjOn (fun i => ⌊(start i : ℝ) * η / β⌋₊)
        (Finset.univ.filter (fun i => w501155 i = g) : Set ι) := by
      intro i hi j hj hij
      by_contra w713276
      have hi' : w501155 i = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have hj' : w501155 j = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      rcases hd i j w713276 (hi'.trans hj'.symm) with h | h
      · exact (key i j h).ne hij
      · exact (key j i h).ne hij.symm
    have hc := Finset.card_le_card_of_injOn _ (fun i hi => w428092 i hi) hinj
    rw [Finset.card_range] at hc
    have hfl := Nat.floor_le (div_nonneg hl hβ.le)
    calc (((Finset.univ.filter fun i => w501155 i = g).card : ℕ) : ℝ) ≤ ((⌊l / β⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hc
      _ ≤ l / β + 1 := by push_cast; linarith
  have hcard : Fintype.card ι = ∑ g : G, (Finset.univ.filter fun i => w501155 i = g).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_coe.2 (Finset.mem_univ (w501155 i)))
  rw [hcard, Nat.cast_sum]
  calc ∑ g : G, (((Finset.univ.filter fun i => w501155 i = g).card : ℕ) : ℝ) ≤ ∑ _g : G, (l / β + 1) :=
        Finset.sum_le_sum fun g _ => w313712 g
    _ = Fintype.card G * (l / β + 1) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

open Classical in
theorem w154359 (w : w178017 L) (sc : w816080) (g : w566519) (q : ℕ) [NeZero q] (D : w939313 F)
    {w162143 K₀ c : ℕ} {B x h η β ε δ a' w967804 A w189078 w473844 M : ℝ} (hx : 1 < x) (hg : g.β = h) (w486733 : g.η = η)
    (hK : (g.K : ℝ) * η = Real.log x) (w112801 : w929261 D w162143 K₀ η β) (hh : 0 < h)
    (hε : 0 < ε) (hδ : 0 < δ) (w190810 : 0 ≤ w189078) (w686387 : 0 ≤ w473844)
    (w306664 : ∀ h' : ℝ, h ≤ h' → h' ≤ h * x → w108486 w c B x sc h')
    (w242643 : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0, (∀ τ, w849085 sc.n (a τ)) → (∀ τ, g.w616240 (a τ)) →
      (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.w464112 sc q a))
    (w071713 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ, w108486 w c B x sc h' →
      ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.w176945 n) ⊕ Fin (D.w708367 n), w.w464112 sc ((fun _ => q) ν)
          fun τ' => w189047.w321324 (w189047.w225257 (w154273 L (D.g n) (D.g' n) τ ν τ')) h' η,
        w089674 w J (x ^ a')
          (h' * (∑ ν : Fin (D.w176945 n) ⊕ Fin (D.w708367 n), ∑ τ' : L ≃ₐ[ℚ] L,
              w189047.wt (w189047.w225257 (w154273 L (D.g n) (D.g' n) τ ν τ')) η n 0 w162143) * Real.log q +
            D.w176945 n * h' * n ^ 2 * (w189078 * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))))
    (w729170 : ∀ (ν β' : Type) [Fintype ν] [DecidableEq ν] [Fintype β'] [DecidableEq β'] (w683382 : ν → β'),
      (Fintype.card ν : ℝ) ≤ x ^ w967804 → (Fintype.card β' : ℝ) ≤ x ^ w967804 →
      (∀ b, ((Finset.univ.filter fun n => w683382 n = b).card : ℝ) ≤ x) →
      ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β ≤ Real.log x) →
      (∀ n n', n ≠ n' → w683382 n = w683382 n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β < start n' * η ∨ (start n' : ℝ) * η + β < start n * η) →
      ∀ D' : ℝ, ∀ J : ∀ n : ν, w.w464112 sc ((fun _ => q) n) fun τ' =>
          w189047.w321324 (w189047.w225257 (w556788 g.K (start n) (ψ n τ'))) h η,
        w089674 w J (x ^ w967804) D' (x ^ (-A)) →
        ∑ b, w417772 (w761053 L) K₀ (Real.log x) (w986280 L η w683382 start ψ b) ≤
          D' / (h * x) - Real.log q * ∑ b, w917169 (Real.log x) (w986280 L η w683382 start ψ b) +
            ∑ b, (w917169 (Real.log x) (w986280 L η w683382 start ψ b) *
                v296260 (Real.log x) (w986280 L η w683382 start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
              Real.log x ^ 2 * w917169 (Real.log x) (w986280 L η w683382 start ψ b)) +
            w473844 * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
            Fintype.card β' / Real.sqrt x)
    (hKc : ∀ n : ℕ, 1 ≤ D.w176945 n ∧ 2 * D.w176945 n ≤ Fintype.card F)
    (hQ : ∀ n : ℕ, D.Q n = Fintype.card F / D.w176945 n)
    (hBc : ∀ n : ℕ, (D.w708367 n : ℝ) ≤ w189078 * D.w176945 n)
    (hgx : ∀ n t k, D.g n t k ≤ n) (w733795 : (w162143 : ℝ) * η + η ≤ β)
    (hβ : 0 < β) (hM : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (Real.log x / β + 1) ≤ M) (w006910 : M ≤ x)
    (w269173 : M ≤ Fintype.card F)
    (w725415 : M * (Fintype.card F : ℝ) ^ 2 * (1 + w189078) * (2 * Real.log x * x ^ a' + 1) ≤ x ^ w967804)
    (hT : M * (Fintype.card F : ℝ) ^ 2 * (1 + w189078) * x ^ a' ≤ sc.T)
    (hxa : 1 ≤ x ^ a')
    (w916902 : w.w809109 ^ 10 ≤ sc.T) (w242979 : w.w809109 ≤ Real.log x) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (w032394 : 4 * Real.log x * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A))
    (w062291 : ∀ n : ℕ, x ^ ε ≤ n → (1 + w189078) * (w473844 + Fintype.card (L ≃ₐ[ℚ] L) ^ 2) ≤ Real.log n)
    (w852281 : ∀ n : ℕ, x ^ ε ≤ n →
      Fintype.card (L ≃ₐ[ℚ] L) * w189078 * Real.log x ^ 2 ≤ δ / 2 * Real.log x * n)
    (w604434 : Real.log x ^ 2 ≤ x ^ ε)
    (w594156 : Real.log x * sc.T ^ 3 / (h * x) + (1 + M * w189078) / Real.sqrt x ≤ x ^ ε) :
    ∀ (ι : Type) [Fintype ι] (w501155 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ),
      (∀ i, x ^ ε ≤ num i ∧ (num i : ℝ) ≤ x ^ (0.9 : ℝ)) →
      (∀ i, (start i : ℝ) * η + β ≤ Real.log x) →
      (∀ i j, i ≠ j → w501155 i = w501155 j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      w417772 (w761053 L) K₀ (Real.log x)
          (w577524 η (w056662 (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ) w501155 num start) ≤
        w917169 (Real.log x)
            (w577524 η (w056662 (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ) w501155 num start) *
          v296260 (Real.log x)
            (w577524 η (w056662 (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ) w501155 num start) /
            Fintype.card (L ≃ₐ[ℚ] L) +
        ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) *
          ((w189078 + 1) * Real.log (num i) + δ * Real.log x) +
        Real.exp (ε * Real.log x) * (1 + w917169 (Real.log x)
          (w577524 η (w056662 (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ) w501155 num start)) := by
  intro ι _ w501155 num start hnum hstart hdisj
  classical
  have hx0 : 0 < x := by linarith
  have w246520 : 0 < Real.log x := Real.log_pos hx
  have hη : 0 < η := w112801.w890138
  have w417284 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hM1 : 1 ≤ M :=
    le_trans (one_le_mul_of_one_le_of_one_le w417284 (by linarith [div_pos w246520 hβ])) hM
  have w646646 : 0 ≤ M := by linarith
  have w203289 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hF0 : (0 : ℝ) ≤ Fintype.card F := by linarith
  have w392273 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ w203289
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
  have w966046 : 0 ≤ x ^ a' := by linarith
  have w404670 : 0 ≤ sc.T := le_trans (by positivity) w916902
  have w179842 : (Fintype.card ι : ℝ) ≤ M :=
    (w265940 w501155 start hη hβ w246520.le hstart hdisj).trans hM
  have w621429 : Fintype.card ι ≤ Fintype.card F := by exact_mod_cast w179842.trans w269173
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le w621429
  have w367122 : ∀ k, 1 ≤ num k := fun k => by
    have : (1 : ℝ) ≤ num k := hxe.trans (hnum k).1
    exact_mod_cast this
  have w588871 : x ^ (0.9 : ℝ) ≤ x := by
    calc x ^ (0.9 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
      _ = x := Real.rpow_one x
  have w698754 : ∀ k, (num k : ℝ) ≤ x := fun k => (hnum k).2.trans w588871
  have hs : ∀ k, start k + w162143 ≤ g.K := by
    intro k
    have h1 : ((start k : ℝ) + w162143 + 1) * η ≤ (g.K : ℝ) * η := by
      calc ((start k : ℝ) + w162143 + 1) * η = (start k : ℝ) * η + ((w162143 : ℝ) * η + η) := by ring
        _ ≤ Real.log x := by linarith [hstart k, w733795]
        _ = (g.K : ℝ) * η := hK.symm
    have h2 : (start k : ℝ) + w162143 + 1 ≤ g.K := le_of_mul_le_mul_right h1 hη
    have : start k + w162143 + 1 ≤ g.K := by exact_mod_cast h2
    omega
  have w375737 : ∀ k, D.Q (num k) * D.w176945 (num k) ≤ Fintype.card F := fun k => by
    rw [hQ]; exact Nat.div_mul_le_self _ _
  have w358689 : ∀ (f : ι → ℝ) (c : ℝ), 0 ≤ c → (∀ k, f k ≤ c) → ∑ k, f k ≤ M * c := by
    intro f c hc hf
    calc ∑ k, f k ≤ ∑ _k : ι, c := Finset.sum_le_sum fun k _ => hf k
      _ = Fintype.card ι * c := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ M * c := mul_le_mul_of_nonneg_right w179842 hc
  have hper : ∀ k, (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * ((D.w176945 (num k) : ℝ) +
        (D.w708367 (num k) : ℝ))) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + w189078) ∧
      (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * (D.w708367 (num k) : ℝ)) ≤
        (Fintype.card F : ℝ) ^ 2 * w189078 ∧
      (Fintype.card F : ℝ) * (D.Q (num k) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by
    intro k
    have hB := hBc (num k)
    have hq : (D.Q (num k) : ℝ) * D.w176945 (num k) ≤ Fintype.card F := by exact_mod_cast w375737 k
    have hK1 : (1 : ℝ) ≤ D.w176945 (num k) := by exact_mod_cast (hKc (num k)).1
    have w307765 : (0 : ℝ) ≤ D.Q (num k) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hF0 w307765)
    have e2 := mul_le_mul_of_nonneg_left hq hF0
    have w694113 := mul_le_mul_of_nonneg_left hq (mul_nonneg hF0 w190810)
    have w033666 := mul_le_mul_of_nonneg_left hK1 (mul_nonneg hF0 w307765)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have w712323 : (Fintype.card (w351597 D num) : ℝ) ≤ M * ((Fintype.card F : ℝ) ^ 2 * (1 + w189078)) := by
    rw [w956732]; push_cast
    exact w358689 _ _ (mul_nonneg (sq_nonneg _) (by linarith)) fun k => (hper k).1
  have w382820 : (Fintype.card (w544783 D num) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + M * w189078) := by
    rw [w342649]; push_cast
    have := w358689 _ _ (mul_nonneg (sq_nonneg _) w190810) fun k => (hper k).2.1
    linarith
  have w560680 : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) ≤
      M * (Fintype.card F : ℝ) ^ 2 := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]; push_cast
    exact w358689 _ _ (sq_nonneg _) fun k => (hper k).2.2
  have hP0 : 0 ≤ M * (Fintype.card F : ℝ) ^ 2 * (1 + w189078) :=
    mul_nonneg (mul_nonneg w646646 (sq_nonneg _)) (by linarith)
  have w619423 : M * (Fintype.card F : ℝ) ^ 2 * (1 + w189078) ≤
      M * (Fintype.card F : ℝ) ^ 2 * (1 + w189078) * (2 * Real.log x * x ^ a' + 1) :=
    le_mul_of_one_le_right hP0 (by linarith [mul_nonneg w246520.le w966046])
  have w423473 : (Fintype.card (w351597 D num) : ℝ) ≤ x ^ w967804 := by linarith
  have w934177 : (Fintype.card (w544783 D num) : ℝ) ≤ x ^ w967804 := by
    have w089285 := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have w931234 := mul_nonneg (mul_nonneg w646646 (sq_nonneg (Fintype.card F : ℝ))) w190810
    linarith
  have hN : (Fintype.card (w351597 D num) : ℝ) ≤ sc.T := by
    have := le_mul_of_one_le_right hP0 hxa
    linarith
  have hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' ≤ sc.T := by
    have w574061 := mul_le_mul_of_nonneg_right w560680 w966046
    have w727708 := mul_nonneg (mul_nonneg (mul_nonneg w646646 (sq_nonneg (Fintype.card F : ℝ))) w966046) w190810
    linarith
  have w378092 : ∀ k, h ≤ w443879 h η g.K (start k) w162143 ∧
      w443879 h η g.K (start k) w162143 ≤ h * x := by
    intro k
    have hz : (0 : ℤ) ≤ (g.K : ℤ) - start k - w162143 := by have := hs k; omega
    have hz' : (((g.K : ℤ) - start k - w162143 : ℤ) : ℝ) * η ≤ Real.log x := by
      rw [← hK]
      apply mul_le_mul_of_nonneg_right _ hη.le
      push_cast
      linarith [(Nat.cast_nonneg (start k) : (0 : ℝ) ≤ start k),
        (Nat.cast_nonneg w162143 : (0 : ℝ) ≤ w162143)]
    unfold w443879
    constructor
    · have : 0 ≤ (((g.K : ℤ) - start k - w162143 : ℤ) : ℝ) * η :=
        mul_nonneg (by exact_mod_cast hz) hη.le
      exact le_mul_of_one_le_right hh.le (Real.one_le_exp this)
    · have := Real.exp_le_exp.2 hz'
      rw [Real.exp_log hx0] at this
      exact mul_le_mul_of_nonneg_left this hh.le
  have hsn : sc.n = ⌈x⌉₊ := (w306664 h le_rfl (le_mul_of_one_le_right hh.le hx.le)).n_eq
  have w171476 : ∀ (n : w351597 D num) (τ' : L ≃ₐ[ℚ] L),
      w849085 sc.n (w189047.w321324 (w189047.w225257 (w556788 g.K (start n.1) (w464526 L D num w501155 w162143 n τ'))) h η) ∧
      g.w616240 (w189047.w321324 (w189047.w225257 (w556788 g.K (start n.1) (w464526 L D num w501155 w162143 n τ'))) h η) ∧
      ∀ j μ, w189047.w321324 (w189047.w225257 (w556788 g.K (start n.1) (w464526 L D num w501155 w162143 n τ'))) h η j μ ≤ 1 := by
    intro n τ'
    have hbound : ∀ i, w556788 g.K (start n.1) (w464526 L D num w501155 w162143 n τ') i ≤ num n.1 := by
      intro i
      unfold w556788
      split_ifs
      · exact w400227 L D w112801 num w501155 n τ' _
      · exact Nat.zero_le _
    have hsupp : ∀ i, w556788 g.K (start n.1) (w464526 L D num w501155 w162143 n τ') i ≠ 0 →
        0 ≤ i ∧ i < g.K := by
      intro i hi
      unfold w556788 at hi
      split_ifs at hi with hc
      · obtain ⟨hc1, w009678⟩ := hc
        constructor <;> omega
      · exact absurd rfl hi
    obtain ⟨h1, h2, h3⟩ := w739766 g _ hbound hsupp
    rw [hg, w486733] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    obtain ⟨a1, a2, a3, w560602⟩ := h1
    refine ⟨a1, a2, a3, fun m hm => w560602 m ?_⟩
    have : (num n.1 : ℝ) ≤ ⌈x⌉₊ := (w698754 n.1).trans (Nat.le_ceil x)
    have : num n.1 ≤ ⌈x⌉₊ := by exact_mod_cast this
    omega
  obtain ⟨J⟩ : Nonempty (∀ n : w351597 D num, w.w464112 sc ((fun _ => q) n) fun τ' =>
      w189047.w321324 (w189047.w225257 (w556788 g.K (start n.1) (w464526 L D num w501155 w162143 n τ'))) h η) :=
    ⟨fun n => Classical.choice (w242643
      (fun τ' => w189047.w321324 (w189047.w225257 (w556788 g.K (start n.1) (w464526 L D num w501155 w162143 n τ'))) h η)
      (fun τ' => (w171476 n τ').1) (fun τ' => (w171476 n τ').2.1) (fun τ' => (w171476 n τ').2.2))⟩
  have w852486 := w785982 L D (⇑e) num start w501155 hh hη w112801.g_supp w112801.w045819 hs w sc q
    (R := x ^ a') (ε := x ^ (-(A + 2)))
    (fun k => w443879 h η g.K (start k) w162143 *
        (∑ ν : Fin (D.w176945 (num k)) ⊕ Fin (D.w708367 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
          w189047.wt (w189047.w225257 (w154273 L (D.g (num k)) (D.g' (num k)) (w501155 k) ν τ'))
            η (num k) 0 w162143) * Real.log q +
      D.w176945 (num k) * w443879 h η g.K (start k) w162143 * (num k : ℝ) ^ 2 *
        (w189078 * Real.log (num k) + δ / 2 * Real.log x))
    (fun k J' => w071713 (num k) (hnum k).1 (hnum k).2 _ (w306664 _ (w378092 k).1 (w378092 k).2) (w501155 k) J')
    hxa (Real.rpow_nonneg hx0.le _) hRT hN w916902 hΛ J
  have w551013 : 2 * w.w809109 * (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' + 1 ≤
      x ^ w967804 := by
    have e1 : 2 * w.w809109 * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') ≤
        2 * Real.log x * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Nat.cast_nonneg _) w966046)
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w560680 w966046)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) w246520.le)
    have w694113 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg w246520.le w646646)
      (sq_nonneg (Fintype.card F : ℝ))) w966046) w190810
    have w033666 := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have w574061 := mul_nonneg (mul_nonneg w646646 (sq_nonneg (Fintype.card F : ℝ))) w190810
    linarith
  have w638862 : 4 * w.w809109 * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A) := by
    have hnn : 0 ≤ x ^ (-(A + 2)) + 1 / sc.T :=
      add_nonneg (Real.rpow_nonneg hx0.le _) (div_nonneg zero_le_one w404670)
    exact (mul_le_mul_of_nonneg_right (by linarith) hnn).trans w032394
  have w868184 := w785430 L w852486 w551013 le_rfl w638862
  have w836756 : ∀ (n : w351597 D num) (τ : L ≃ₐ[ℚ] L) (j : ℕ), β < ((j : ℝ) + 1) * η →
      w464526 L D num w501155 w162143 n τ j = 0 := by
    intro n τ j hj
    apply w747179 L D w112801 num w501155
    by_contra hlt
    push_neg at hlt
    have h1 : j + 1 ≤ w162143 := hlt
    have h2 : ((j : ℝ) + 1) ≤ w162143 := by exact_mod_cast h1
    have := mul_le_mul_of_nonneg_right h2 hη.le
    linarith [w112801.w599225]
  have w202375 := w729170 (w351597 D num) (w544783 D num) (w275428 D (⇑e) num) w423473 w934177
    (fun b => le_trans (Nat.cast_le.2 (w831920 D (⇑e) num b)) (w179842.trans w006910))
    (fun n => start n.1) (fun n => num n.1) (w464526 L D num w501155 w162143)
    (fun n τ j => w400227 L D w112801 num w501155 n τ j) (fun n => w698754 n.1) w836756
    (fun n => hstart n.1)
    (fun n n' w713276 hb τ h1 h2 => by
      obtain ⟨hk, w239942, w667311⟩ := w734806 L D (⇑e) num w501155 w162143 n n' w713276 hb τ h1 h2
      exact hdisj n.1 n'.1 hk (w239942.trans w667311.symm))
    _ J w868184
  have w359813 := w956183 L D (⇑e) e.injective w501155 num start (K := g.K) (h := h) (lq := Real.log q)
    (w473844 := w189078) (CC := w473844) (w450218 := w189078) (δ := δ / 2) (w809109 := w.w809109 * sc.T ^ 3)
    w112801 hx hK hs hh w190810 w686387 w190810 (by linarith) w367122 w375737 (fun k => hBc (num k)) w202375
  have hE : 0 ≤ w917169 (Real.log x) (w521461 L D w162143 η w501155 num start) := by
    unfold w917169
    exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg w246520.le fun u _ =>
      mul_nonneg (w273969 L D w162143 η w501155 num start τ u) (Real.exp_pos _).le
  have w220495 : ∀ k, (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        (w189078 * Real.log (num k) + δ / 2 * Real.log x +
          (1 + w189078) * (w473844 + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
      Fintype.card (L ≃ₐ[ℚ] L) * w189078 * Real.log x ^ 2 * num k *
        Real.exp (-((start k : ℝ) * η)) ≤
      (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        ((w189078 + 1) * Real.log (num k) + δ * Real.log x) := by
    intro k
    have h1 := w062291 (num k) (hnum k).1
    have h2 := w852281 (num k) (hnum k).1
    have hex := Real.exp_pos (-((start k : ℝ) * η))
    have w143865 : (0 : ℝ) ≤ num k := Nat.cast_nonneg _
    have A1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (num k : ℝ)) hex.le)
    have A2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg w143865 hex.le)
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => w220495 k
  have w001291 := mul_le_mul_of_nonneg_right w604434 hE
  have hlast : (w.w809109 * sc.T ^ 3 / (h * x) + Fintype.card (w544783 D num) / Real.sqrt x) /
      (Fintype.card F : ℝ) ^ 2 ≤ x ^ ε := by
    have w392273 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ w203289
    have hhx : 0 < h * x := mul_pos hh hx0
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have w828013 : 0 ≤ sc.T ^ 3 := pow_nonneg w404670 3
    have a1 : w.w809109 * sc.T ^ 3 / (h * x) ≤ Real.log x * sc.T ^ 3 / (h * x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right w242979 w828013) hhx.le
    have a3 : 0 ≤ Real.log x * sc.T ^ 3 / (h * x) := div_nonneg (mul_nonneg w246520.le w828013) hhx.le
    have w747348 : w.w809109 * sc.T ^ 3 / (h * x) / (Fintype.card F : ℝ) ^ 2 ≤
        Real.log x * sc.T ^ 3 / (h * x) :=
      (div_le_div_of_nonneg_right a1 (by positivity)).trans (div_le_self a3 w392273)
    have w583709 : (Fintype.card (w544783 D num) : ℝ) / Real.sqrt x / (Fintype.card F : ℝ) ^ 2 ≤
        (1 + M * w189078) / Real.sqrt x := by
      rw [div_div, div_le_div_iff₀ (by positivity) hsx]
      linarith [mul_le_mul_of_nonneg_right w382820 hsx.le]
    rw [add_div]
    linarith
  have w142874 : Real.exp (ε * Real.log x) = x ^ ε := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  have w725057 : w577524 η (w056662 (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ) w501155 num start =
      w521461 L D w162143 η w501155 num start := rfl
  rw [w142874, w725057]
  linarith

end w920300.v850939
