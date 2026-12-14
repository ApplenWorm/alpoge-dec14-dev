module

public import P.M35510
public import P.M47311
public import P.M43218
public import P.M34637
public import P.M53280
public import P.M30337

@[expose] public section

namespace w920300.w124839

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem w871785 {sh : G → ℕ → ℝ} {K0 : ℕ} {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (w333829 : η ≤ β) (w116073 : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) {C1 δ : ℝ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hε : 0 < ε) (w222114 : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 < δ)
    (hu0 : 1 ≤ 2 * ε * T) (w648977 : 4 * Real.log (1 / ε + 1) ≤ T)
    (w316684 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (w836293 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (w584886 : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    (hQ : ∀ (ι : Type) [Fintype ι] (w501155 : ι → G) (num start : ι → ℕ),
      (∀ i, Real.exp (ε * T) ≤ num i ∧ (num i : ℝ) ≤ Real.exp (9 / 10 * T)) →
      (∀ i, (start i : ℝ) * η + β ≤ T) →
      (∀ i j, i ≠ j → w501155 i = w501155 j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      w417772 sh K0 T (w577524 η φ w501155 num start) ≤
        w917169 T (w577524 η φ w501155 num start) * v296260 T (w577524 η φ w501155 num start) /
            Fintype.card G +
          ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) * (C1 * Real.log (num i) + δ * T) +
          Real.exp (ε * T) * (1 + w917169 T (w577524 η φ w501155 num start)))
    (w730076 : ∀ τ u, 0 ≤ w077366 φ η β ε T Δ γ ψ R τ u ∧ w077366 φ η β ε T Δ γ ψ R τ u ≤ 16) :
    w417772 sh K0 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) ≤
      w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) * v296260 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) / Fintype.card G +
        7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have w220255 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have w647932 : 0 < Δ := by rw [hΔ]; positivity
  have w289730 : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have w564350 : 4 * β ≤ Δ := by
    rw [hΔ]
    have : β ≤ 1 / (4 * m) := w116073
    rw [le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ hm0]
    linarith
  have w786730 : β ≤ 1 / 16 := by linarith
  have w404670 : 0 < T := by nlinarith
  have w568529 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have w595136 : 0 < w831957 ε T Δ c1 := by unfold w831957; positivity
  have hrR : ∀ r : Fin R, ((r : ℕ) : ℝ) * Δ + Δ ≤ T := by
    intro r
    have h1 : ((r : ℕ) : ℝ) + 1 ≤ R := by exact_mod_cast r.2
    nlinarith
  have hfl : ∀ r : ℕ, ∀ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold w341811 at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine w613527 (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have hcell := fun (τ : G) (r : Fin R) => w791364 (C1 := C1) (δ := δ) (γ := γ) hψ hη w333829 w786730 w564350 w289730 hε w222114
    hc1 hδ.le hu0 w648977 w316684 w836293 w584886 (hrR r) τ (hfl r)
  have hsS : ∀ (r : ℕ), ∀ s ∈ w341811 η β ((r : ℝ) * Δ) Δ,
      (r : ℝ) * Δ ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ (r : ℝ) * Δ + Δ := by
    intro r s hs
    unfold w341811 at hs
    exact (Finset.mem_filter.1 hs).2
  have w744769 := w544590 sh K0 T η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => w692613 ε T Δ i.2) (fun i : G × Fin R => w341811 η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => w276257 φ η β ε T Δ γ ψ i.1 i.2 * w831957 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2))
    (fun i => ((i.2 : ℕ) : ℝ) * Δ)
    (fun i s => (w692613 ε T Δ i.2 : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
      (C1 * Real.log (w692613 ε T Δ i.2) + δ * T)) (Real.exp (ε * T))
    (fun i s => (hcell i.1 i.2).1 s) (fun i => (hcell i.1 i.2).2.1) (fun τ b n k => (w316684 τ b n k).1)
    (by
      intro i s hs u hu
      rw [hfl i.2 s hs] at hu
      have w774950 : ∀ k, 0 ≤ w796365 φ ε T Δ i.1 i.2 k := fun k => (w316684 _ _ _ _).1
      have w095202 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → w796365 φ ε T Δ i.1 i.2 k = 0 :=
        fun k hk => w836293 _ _ _ _ hk
      obtain ⟨hsup, -⟩ := w193393 hη (by positivity) w774950 w095202 hs (T := T) (hrR i.2)
      have h := hsup u hu
      have h2 := hsS i.2 s hs
      constructor <;> linarith)
    (by
      intro J st hst
      let e := J.equivFin.symm
      have hcs := w484911 e η φ (fun i : J => (i : G × Fin R).1)
        (fun i : J => w692613 ε T Δ (i : G × Fin R).2) (fun i : J => st i)
      have hmem : ∀ k, st (e k) ∈ w341811 η β ((((e k : G × Fin R).2 : ℕ) : ℝ) * Δ) Δ :=
        fun k => hst _ (e k).2
      have w686241 := hQ (Fin J.card) (fun k => (e k : G × Fin R).1)
        (fun k => w692613 ε T Δ (e k : G × Fin R).2) (fun k => st (e k))
        (fun k => by
          obtain ⟨-, -, h1, h2, -⟩ := w277506 (φ := φ) (c1 := c1) (r := ((e k : G × Fin R).2 : ℕ)) hη w333829 w786730 hε w222114 hc1 w647932
            hu0 w648977 w316684 w584886 (by linarith [hrR (e k : G × Fin R).2, w647932]) (e k : G × Fin R).1
          exact ⟨h1, h2⟩)
        (fun k => by
          have := hsS _ _ (hmem k)
          have := hrR (e k : G × Fin R).2
          linarith [hη])
        (by
          intro k k' hkk' w833458
          have w713276 : (e k : G × Fin R) ≠ (e k' : G × Fin R) := by
            intro h
            exact hkk' (e.injective (Subtype.ext h))
          have hr : (e k : G × Fin R).2 ≠ (e k' : G × Fin R).2 := by
            intro h
            exact w713276 (Prod.ext w833458 h)
          have h1 := hsS _ _ (hmem k)
          have h2 := hsS _ _ (hmem k')
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with h | h
          · left
            have h3 : (((e k : G × Fin R).2 : ℕ) : ℝ) + 1 ≤ (((e k' : G × Fin R).2 : ℕ) : ℝ) := by
              exact_mod_cast h
            nlinarith
          · right
            have h3 : (((e k' : G × Fin R).2 : ℕ) : ℝ) + 1 ≤ (((e k : G × Fin R).2 : ℕ) : ℝ) := by
              exact_mod_cast h
            nlinarith)
      rw [hcs] at w686241
      have hsum : ∑ k : Fin J.card, (w692613 ε T Δ (e k : G × Fin R).2 : ℝ) ^ 2 *
            Real.exp (-((st (e k) : ℝ) * η)) *
              (C1 * Real.log (w692613 ε T Δ (e k : G × Fin R).2) + δ * T) =
          ∑ i ∈ J, (w692613 ε T Δ i.2 : ℝ) ^ 2 * Real.exp (-((st i : ℝ) * η)) *
              (C1 * Real.log (w692613 ε T Δ i.2) + δ * T) := by
        rw [← Finset.sum_coe_sort J]
        exact Equiv.sum_comp e (fun i : J => (w692613 ε T Δ (i : G × Fin R).2 : ℝ) ^ 2 *
          Real.exp (-((st i : ℝ) * η)) * (C1 * Real.log (w692613 ε T Δ (i : G × Fin R).2) + δ * T))
      rw [hsum] at w686241
      exact w686241)
  rw [w657871 hm hΔ hη w333829 w116073 hRT, w273435, w244093,
    w159767] at w744769
  set N := w831957 ε T Δ c1 with w902749
  clear_value N
  have w137697 : N ^ 2 * w417772 sh K0 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) ≤
      N * w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) * (N * v296260 T (w334233 (w077366 φ η β ε T Δ γ ψ R))) / Fintype.card G +
        ∑ i : G × Fin R, N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((((i.2 : ℕ)) : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) +
        Real.exp (ε * T) * (1 + N * w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R))) := by
    refine w744769.trans ?_
    gcongr with i
    exact (hcell i.1 i.2).2.2
  have hB := w386475 (R := R) (C1 := C1) w647932 w289730 hε w222114 hu0 hc1 hδ.le hRT
  have w498260 : ∑ i : G × Fin R, N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((((i.2 : ℕ)) : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) =
      Fintype.card G * (N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun r : ℕ => (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) R
  rw [w498260] at w137697
  have w526117 : w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) ≤ 16 * T * Fintype.card G := by
    unfold w917169
    calc _ ≤ ∑ τ : G, 16 * T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine (le_abs_self _).trans ?_
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 16) ?_).trans ?_
          · intro u hu
            rw [Set.uIoc_of_le w404670.le] at hu
            unfold w334233
            rw [Real.norm_eq_abs, abs_of_nonneg (by
              have := (w730076 τ u).1
              positivity)]
            have h1 : Real.exp (u / 2) * Real.exp (-u) ≤ 1 := by
              rw [← Real.exp_add]
              exact Real.exp_le_one_iff.2 (by linarith [hu.1])
            have h2 := w730076 τ u
            have h3 : 0 ≤ Real.exp (u / 2) * Real.exp (-u) := by positivity
            calc Real.exp (u / 2) * w077366 φ η β ε T Δ γ ψ R τ u * Real.exp (-u)
                = (Real.exp (u / 2) * Real.exp (-u)) * w077366 φ η β ε T Δ γ ψ R τ u := by ring
              _ ≤ 1 * 16 := mul_le_mul h1 h2.2 h2.1 zero_le_one
              _ = 16 := one_mul _
          · rw [sub_zero, abs_of_pos w404670]
      _ = 16 * T * Fintype.card G := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  clear w744769 hcell
  have w787851 : 0 ≤ Real.log (1 + 1 / (2 * ε)) := Real.log_nonneg (by
    have : 0 < 1 / (2 * ε) := by positivity
    linarith)
  have w660618 : 0 ≤ (2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) := by
    positivity
  have w336062 : 2 * ε * T ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
    have h2 : 2 * ε * T ≤ (1 + |C1|) * (2 * ε * T) :=
      le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg C1))
    linarith
  have w081952 : 1 ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := le_trans hu0 w336062
  have w988382 : Real.exp (ε * T) = N * (40 * Δ * ε) / c1 := by
    rw [w902749]; unfold w831957; field_simp
  have he1 : 1 ≤ Real.exp (ε * T) := Real.one_le_exp (by positivity)
  have w578897 : Real.exp (ε * T) ≤ N ^ 2 * (2 / c1 ^ 2) := by
    have h0 : 0 ≤ 40 * Δ * ε := by positivity
    have w666177 : 40 * Δ * ε ≤ 5 / 4 := by
      calc 40 * Δ * ε ≤ 40 * (1 / 4) * (1 / 8) := by gcongr
        _ = 5 / 4 := by norm_num
    have w560937 : (40 * Δ * ε) ^ 2 ≤ 2 := by
      calc (40 * Δ * ε) ^ 2 = (40 * Δ * ε) * (40 * Δ * ε) := sq _
        _ ≤ (5 / 4) * (5 / 4) := mul_le_mul w666177 w666177 h0 (by norm_num)
        _ ≤ 2 := by norm_num
    have hN2 : N ^ 2 * (2 / c1 ^ 2) = 2 * Real.exp (ε * T) ^ 2 / (40 * Δ * ε) ^ 2 := by
      rw [w902749]; unfold w831957; field_simp
    rw [hN2, le_div_iff₀ (by positivity)]
    calc Real.exp (ε * T) * (40 * Δ * ε) ^ 2 ≤ Real.exp (ε * T) * 2 :=
          mul_le_mul_of_nonneg_left w560937 (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (ε * T) ^ 2 := by
          have := le_self_pow₀ he1 (show (2 : ℕ) ≠ 0 by norm_num)
          linarith
  have w053627 : Real.exp (ε * T) * (N * w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R))) ≤
      N ^ 2 * (80 * Fintype.card G / c1) * (2 * ε * T) := by
    calc Real.exp (ε * T) * (N * w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R)))
        ≤ Real.exp (ε * T) * (N * (16 * T * Fintype.card G)) := by gcongr
      _ = N ^ 2 * (640 * Δ * ε * T * Fintype.card G / c1) := by rw [w988382]; ring
      _ ≤ N ^ 2 * (80 * Fintype.card G / c1 * (2 * ε * T)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg N)
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc1]
          have hX : 0 ≤ ε * T * (Fintype.card G : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_right w289730 hX
          linarith
      _ = _ := by ring
  have w215903 : Real.exp (ε * T) ≤ N ^ 2 * (2 / c1 ^ 2) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) :=
    le_trans w578897 (le_mul_of_one_le_right (by positivity) w081952)
  have w396551 : Real.exp (ε * T) * (N * w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R))) ≤
      N ^ 2 * (80 * Fintype.card G / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) :=
    w053627.trans (mul_le_mul_of_nonneg_left w336062 (by positivity))
  have hB' := mul_le_mul_of_nonneg_left hB (show 0 ≤ (Fintype.card G : ℝ) * N ^ 2 by positivity)
  have hc : (Fintype.card G : ℝ) * (6570 / c1 ^ 2) + 2 / c1 ^ 2 + 80 * Fintype.card G / c1 ≤
      7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) := by
    have h1 : 0 < 1 / c1 ^ 2 := by positivity
    have h2 : 0 < 1 / c1 := by positivity
    have e1 : (Fintype.card G : ℝ) * (6570 / c1 ^ 2) = 6570 * Fintype.card G * (1 / c1 ^ 2) := by ring
    have e2 : (2 : ℝ) / c1 ^ 2 = 2 * (1 / c1 ^ 2) := by ring
    have w694113 : 80 * (Fintype.card G : ℝ) / c1 = 80 * Fintype.card G * (1 / c1) := by ring
    rw [e1, e2, w694113]
    have h3 : 0 ≤ (Fintype.card G : ℝ) * (1 / c1 ^ 2) := by positivity
    have h4 : 0 ≤ (Fintype.card G : ℝ) * (1 / c1) := by positivity
    have w033666 : 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) =
        7000 * ((Fintype.card G : ℝ) * (1 / c1 ^ 2)) + 7000 * ((Fintype.card G : ℝ) * (1 / c1)) +
          7000 * (1 / c1 ^ 2) + 7000 * (1 / c1) := by ring
    rw [w033666]
    linarith
  have hA : (Fintype.card G : ℝ) * N ^ 2 * (6570 / c1 ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) +
      N ^ 2 * (2 / c1 ^ 2) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) + N ^ 2 * (80 * Fintype.card G / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) ≤
      N ^ 2 * (7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by
    have w019127 : 0 ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by linarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg N) w019127)
    calc _ = ((Fintype.card G : ℝ) * (6570 / c1 ^ 2) + 2 / c1 ^ 2 + 80 * Fintype.card G / c1) *
          (N ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hsplit : N * w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) * (N * v296260 T (w334233 (w077366 φ η β ε T Δ γ ψ R))) / Fintype.card G =
      N ^ 2 * (w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) * v296260 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) / Fintype.card G) := by ring
  have w354342 : Real.exp (ε * T) * (1 + N * w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R))) =
      Real.exp (ε * T) + Real.exp (ε * T) * (N * w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R))) := by ring
  have hmul : (Fintype.card G : ℝ) * (N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) =
      (Fintype.card G : ℝ) * N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by ring
  rw [hsplit, w354342, hmul] at w137697
  have w036682 : N ^ 2 * w417772 sh K0 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) ≤ N ^ 2 * (w917169 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) * v296260 T (w334233 (w077366 φ η β ε T Δ γ ψ R)) /
      Fintype.card G + 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left w036682 (by positivity)

end w920300.w124839
