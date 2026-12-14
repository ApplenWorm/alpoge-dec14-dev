module
public import P.M39924
import P.M07236
import P.M25150
import P.M90777
import P.M37465

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem w558716 : w796750 := by
  intro hFE hIM hLP w630093 w536993 B hB F _ _ W p d hW hp hd w560937 w750664 w790301
  have : Fact p.Prime := ⟨hp⟩
  have w961547 : 1000 ≤ p := le_trans (by norm_num) w560937
  obtain ⟨L, _, _, ⟨f⟩⟩ := hFE F W p w961547 hW
  have : Finite (F →+* L) := w431534 F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  have hex := fun (a b : F →+* L) (hab : a ≠ b) =>
    w011738 hLP w630093 hB f hW hd w961547 w750664 w790301 hab
  choose w280407 M₀ w140021 w881010 w341983 using hex
  set Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    fun a b => if h : a ≠ b then w280407 a b h else ∅ with w954164
  set M : (F →+* L) → (F →+* L) → ℕ := fun a b => if h : a ≠ b then M₀ a b h else 1 with w357003
  have hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ w081896 ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), w698702 w (6 * p * M a b : L) = 0 →
        0 ≤ w698702 w (a (w420111 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0 := by
    intro a b hab
    simp only [w954164, w357003]
    split_ifs
    exact w341983 a b hab
  have w931902 : ∀ a b, 0 < M a b := by
    intro a b
    simp only [w357003]
    split_ifs with h
    · exact w140021 a b h
    · exact one_pos
  have w625586 : ∀ a b, a ≠ b → M a b ≤ p ^ 2 := by
    intro a b hab
    simp only [w357003]
    split_ifs
    exact w881010 a b hab
  set w140197 : Finset ((F →+* L) × (F →+* L)) := Finset.univ.filter (fun x => x.1 ≠ x.2)
  set w330080 : ℕ := ∏ x ∈ w140197, M x.1 x.2 with w000496
  have w165326 : w330080 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (w931902 x.1 x.2).ne'
  set P := (discr F).natAbs.primeFactors with w799076
  have w224487 : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F := by
    intro l hl
    rw [w799076, Nat.mem_primeFactors] at hl
    exact ⟨hl.1, Int.natCast_dvd.mpr hl.2.1⟩
  set pole : ℕ → Prop := fun l =>
    ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal ∧ 1 < v.valuation F (w420111 W)
  set Q := P.filter (fun l => ¬ l ∣ 6 * p) with hQ
  set R := Q.filter (fun l => ¬ pole l) with hR
  have hsplit : ∑ l ∈ P, log (l : ℝ) = ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) +
      (∑ l ∈ Q.filter pole, log (l : ℝ) + (∑ l ∈ R.filter (fun l => l ∣ w330080), log (l : ℝ) +
        ∑ l ∈ R.filter (fun l => ¬ l ∣ w330080), log (l : ℝ))) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter_add_sum_filter_not]
  have h₁ : ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) ≤ log (6 * p) := by
    have := w697127 (m := 6 * p) (by positivity) (P.filter (fun l => l ∣ 6 * p))
      (fun l hl => ⟨(w224487 l (Finset.mem_filter.mp hl).1).1, (Finset.mem_filter.mp hl).2⟩)
    simpa using this
  have h₂ : ∑ l ∈ Q.filter pole, log (l : ℝ) ≤ d * w280357 (w420111 W) := by
    have := w358089 (w420111 W) (Q.filter pole) (fun l hl => by
      rw [Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(w224487 l hl.1.1).1, hl.2⟩)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (w663191 _))
    exact_mod_cast hd
  have w800614 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hcard : (w140197.card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : w140197.card ≤ Fintype.card (F →+* L) ^ 2 := by
      calc w140197.card ≤ (Finset.univ : Finset ((F →+* L) × (F →+* L))).card :=
            Finset.card_filter_le _ _
        _ = Fintype.card (F →+* L) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
    have h2 : Fintype.card (F →+* L) ≤ d := by
      rw [← Nat.card_eq_fintype_card]; exact (w067269 F).trans hd
    exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 2)
  have h₃ : ∑ l ∈ R.filter (fun l => l ∣ w330080), log (l : ℝ) ≤ 2 * d ^ 2 * log p := by
    have := w697127 w165326 (R.filter (fun l => l ∣ w330080)) (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(w224487 l hl.1.1.1).1, hl.2⟩)
    refine this.trans ?_
    rw [w000496, Nat.cast_prod, Real.log_prod (fun x _ => by
      exact_mod_cast (w931902 x.1 x.2).ne')]
    calc ∑ x ∈ w140197, log (M x.1 x.2 : ℝ) ≤ ∑ _x ∈ w140197, 2 * log (p : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx' : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
          rw [show (2 : ℝ) * log (p : ℝ) = log ((p : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
          refine Real.log_le_log (by exact_mod_cast w931902 x.1 x.2) ?_
          exact_mod_cast w625586 x.1 x.2 hx'
      _ = w140197.card * (2 * log (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (2 * log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * d ^ 2 * log p := by ring
  have h₄ := w981178 hIM w536993 f hW hd w560937 Ψ M hΨ (R.filter (fun l => ¬ l ∣ w330080))
    (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      refine ⟨(w224487 l hl.1.1.1).1, (w224487 l hl.1.1.1).2, hl.1.1.2, fun a b hab hdvd => hl.2 ?_, ?_⟩
      · exact hdvd.trans (Finset.dvd_prod_of_mem (fun x : (F →+* L) × (F →+* L) => M x.1 x.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩))
      · intro v w573381
        by_contra hlt
        exact hl.1.2 ⟨v, w573381, lt_of_not_ge hlt⟩)
  have w203289 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast w203289.trans hd
  have w995398 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 ≤ ht (w420111 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hq : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hT : 0 ≤ ht (w420111 W) + log p ^ 3 := by positivity
  have w565975 : (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (w420111 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) ≤
      10 ^ 33 * d ^ 6 * (ht (w420111 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq]
    have w392273 : (finrank ℚ F : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) w995398 2
    have w619322 : (6 * (d : ℝ) ^ 2 + 2) ≤ 8 * d ^ 2 := by nlinarith
    have w791868 : 2 * ht (w420111 W) + log p ^ 3 ≤ 2 * (ht (w420111 W) + log p ^ 3) := by
      have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
      linarith
    have hA : 0 ≤ 2 * ht (w420111 W) + log (p : ℝ) ^ 3 := by positivity
    calc (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * ht (w420111 W) + log p ^ 3))
        ≤ (d : ℝ) ^ 2 * (8 * d ^ 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * (ht (w420111 W) + log p ^ 3))) := by
          gcongr
      _ = 256 * 10 ^ 30 * d ^ 6 * (ht (w420111 W) + log p ^ 3) := by ring
      _ ≤ 10 ^ 33 * d ^ 6 * (ht (w420111 W) + log p ^ 3) := by
          gcongr
          norm_num
  rw [w894935, ← w799076, hsplit]
  linarith

end w387988.v622112
