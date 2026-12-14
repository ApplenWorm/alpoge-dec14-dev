import P.M40050
import P.M54676

namespace w439130.w902588.v581810

open Module
open scoped Classical NNReal

theorem w928606.v456095 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {r : ℕ} {q : Fin r → V} (h : w430315 b ν q) : LinearIndependent Ω q := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h0 := h 0
  have h1 := h a
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at h0
  rw [ha, h0] at h1
  have h2 : b (a i) ≤ Finset.univ.sup fun _ : Fin r => (0 : ℝ≥0) :=
    h1 ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  simpa using h2.trans (Finset.sup_le fun _ _ => le_rfl)

theorem w928606.change {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : v885827 b ν W) {r : ℕ} {e : Fin r → V} (he : w041631 Ω e W) : ∃ (q : Fin r → V)
    (g : Matrix (Fin r) (Fin r) Ω), Submodule.span Ω (Set.range q) = W ∧ w430315 b ν q ∧ g.det ≠ 0 ∧
      e = fun i => ∑ j, g i j • q j := by
  obtain ⟨r₁, q, hq, hon⟩ := h
  obtain rfl : r₁ = r := by
    have h1 := finrank_span_eq_card (w928606.v456095 hon)
    have h2 := finrank_span_eq_card he.1
    rw [hq] at h1
    rw [he.2, h1] at h2
    simpa using h2
  have : ∀ i, ∃ c : Fin r₁ → Ω, ∑ j, c j • q j = e i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (by rw [hq, ← he.2]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose g hg using this
  refine ⟨q, Matrix.of g, hq, hon, ?_, funext fun i => (hg i).symm⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  refine LinearIndependent.of_comp (Fintype.linearCombination Ω q) ?_
  convert he.1 using 1
  funext i
  exact hg i

theorem w915798 : w265860 := by
  intro cl ad w222759 bu la lo w654577 cp w744003 lt al L Ω F _ _ _ _ _ _ t ht hg C n hn r r' e e' he w681963
  have := ht.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨d, w718289, hd⟩ := al L Ω t ht
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la Ω F C.X).1 d 0
  obtain ⟨D₀, N₀, hp₀⟩ := (lo Ω F C.X d a₀ ha₀).1
  have ex : ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F), w041631 Ω e (C.X.R n 0) →
      ∃ τ, v753664 C.X n a₀ D₀ (fun P => P.v901826) N₀ e τ := fun n hn r e he => by
    choose p hp using fun P : w877358 Ω F => (w654577 Ω F C.X n).1 hg hn P _ (P.w768506 cl.w477299)
    obtain ⟨τ, hτ⟩ := (w654577 Ω F C.X n).2 d a₀ D₀ _ N₀ p r e ha₀ hp₀ (fun P _ => hp P) he.2
    exact ⟨τ, p, fun P _ => hp P, hτ⟩
  obtain ⟨τ, hτ⟩ := ex n hn r e he
  obtain ⟨τ', hτ'⟩ := ex 2 le_rfl r' e' w681963
  refine ⟨13 * τ - w108676 n * τ', fun b S M hM hB => ?_⟩
  obtain ⟨u, w463900, w775088, hres⟩ := hd b
  have wd : ∀ β, ∃ ρ : ℚ, β ∈ S.v259673 → M.v725453 β = ρ ∧ ∃ c, w800083 M β c ∧ w623087 b.1 ((u • d) c / c) (ρ : L) := by
    intro β
    by_cases hβ : β ∈ S.v259673
    · obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
      obtain ⟨ρ, h1, h2⟩ := w775088 c c0
      refine ⟨ρ, fun _ => ⟨?_, c, hc, by simpa [w623087] using h2⟩⟩
      have h3 := (w222759.coord L Ω F t ht C.X b S M hM.pre (S.w224517 β)).2.2.1
      rw [← h1, ← hM.ext (S.w224517 β).1, ← hc, map_mul, h3, mul_one, w289150.v725453]
    · exact ⟨0, fun h => absurd h hβ⟩
  choose ρ hρ using wd
  obtain ⟨a, D, N, σ, ha, w713276, hdis, hp, hl⟩ := lt L Ω F t ht hg C.X b S M hM hB (u • d) D₀ (fun β => ρ β) w463900
    (fun c => by simp [w718289]) fun β hβ => (hρ β hβ).2
  obtain ⟨σ', hσ⟩ := cp Ω F C.X d u a₀ a D₀ D _ _ N₀ N ha₀ ha hp₀ hp hdis w713276
  have small : ∀ (m : ℚ) (x : Ω), b.1 x < 1 → b.1 (m * x) < 1 := fun m x hx => by
    have := b.v179990 (m : L)
    rw [map_ratCast] at this
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right this (by simp) hx
  have key : ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F) τ, w041631 Ω e (C.X.R n 0) →
      v753664 C.X n a₀ D₀ (fun P => P.v901826) N₀ e τ → ∃ κ : ℚ, w553964 (w907786 Ω (C.ν n b) e) = κ ∧
        b.1 (4 * (u * τ - κ) + w108676 n * (4 * σ' - algebraMap L Ω σ) - n * (n - 1) * (∑ β ∈ S.v259673, ρ β : ℚ)) < 1 := by
    intro n hn r e τ he hτ
    obtain ⟨q, g, hq, hon, hg0, rfl⟩ := w928606.change ((bu L Ω F t ht hg C n hn).1.1 b) he
    obtain ⟨τ₁, h1, h2⟩ := hl n hn r q hq hon
    have h3 := hσ n (by omega) r _ _ _ he hτ (w744003 Ω F C.X (u • d) a D _ N n r q g τ₁ ha (fun P hP => (hp.1 P hP).1)
      (fun i => hq ▸ Submodule.subset_span ⟨i, rfl⟩) hg0 h1)
    obtain ⟨κ, h4, h5⟩ := w775088 _ hg0
    refine ⟨κ, by rw [(ad.norm Ω F F b.1).w267048 _ _ _ _ hon, h4], ?_⟩
    convert b.1.map_add_lt h2 (small 4 _ h5) using 2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    simp only [map_add, map_mul, map_sum, map_intCast, map_ratCast]
    push_cast
    linear_combination -4 * h3
  obtain ⟨κ, w456038, w475049⟩ := key n hn r e τ he hτ
  obtain ⟨κ', k1', w119288⟩ := key 2 le_rfl r' e' τ' w681963 hτ'
  refine ⟨13 * κ - w108676 n * κ' + (13 * (n * (n - 1) / 2) - w108676 n) * ((∑ β ∈ S.v259673, ρ β) / 2), hres _ _ ?_, ?_⟩
  · convert b.1.map_sub_lt (small (13 / 4) _ w475049) (small (w108676 n / 4) _ w119288) using 2
    have : w108676 2 = 13 := by decide
    rw [this]
    push_cast
    ring
  · rw [w456038, k1', w289150.v333875, Finset.sum_congr rfl fun β hβ => (hρ β hβ).1]
    push_cast
    ring

end w439130.w902588.v581810
