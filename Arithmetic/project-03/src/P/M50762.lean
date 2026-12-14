module
public import P.M62957
public import P.M00559
import P.M08139

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem w025901 {F : Type} [Field F] [NumberField F] (x : F) (e : ℤ) :
    ht (x ^ e) = (e.natAbs : ℝ) * ht x := by
  rcases e with n | n
  · simp [w773028]
  · rw [zpow_negSucc, w212495, w773028]
    simp [Int.natAbs_negSucc]

private theorem w282417 {x : ℝ} (hx : 0 < x) :
    ∃ e : ℤ, x ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e ≤ 2 * x ∧ (e.natAbs : ℝ) * Real.log 2 ≤ |Real.log x| + 1 := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hx (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n + 1, hn2, ?_, ?_⟩
  · rw [zpow_add_one₀ two_ne_zero]
    linarith
  · have w667311 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (n : ℝ) * Real.log 2 < Real.log x := by
      rw [← Real.log_zpow]
      exact Real.log_lt_log (zpow_pos two_pos _) hn1
    have h2 : Real.log x ≤ ((n + 1 : ℤ) : ℝ) * Real.log 2 := by
      rw [← Real.log_zpow]
      exact Real.log_le_log hx hn2
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos w667311, ← abs_mul]
    push_cast at h2 ⊢
    rw [abs_le]
    constructor <;> cases abs_cases (Real.log x) <;> nlinarith

theorem w795095 {F : Type} [Field F] [NumberField F] {x : ℝ} (hx : 0 < x) :
    ∃ t : F, t ≠ 0 ∧ ht t ≤ |Real.log x| + 1 ∧ ∀ v : InfinitePlace F, x ≤ v t ∧ v t ≤ 2 * x := by
  obtain ⟨e, he1, w441559, w166399⟩ := w282417 hx
  have w573381 : ∀ v : InfinitePlace F, v ((2 : F) ^ e) = (2 : ℝ) ^ e := fun v => by
    rw [map_zpow₀]
    congr 1
    exact_mod_cast v.map_natCast 2
  refine ⟨(2 : F) ^ e, zpow_ne_zero _ two_ne_zero, ?_, fun v => ⟨(w573381 v).symm ▸ he1, (w573381 v).symm ▸ w441559⟩⟩
  rw [w025901]
  refine le_trans ?_ w166399
  have : ht (2 : F) ≤ Real.log 2 := by exact_mod_cast w229109 (F := F) 2
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

variable {hT : w177396} {s : w119141} {d : ℕ} {Ω : Type}

theorem w084521.w451231 (V : w084521 hT s d Ω) (o : Ω) :
    V.w630835 * ((discr (V.X o).F).natAbs : ℝ) ^ V.w630835 ≤ Real.exp (2 * V.w630835 * (V.X o).size) := by
  have hs : 1 ≤ (V.X o).size := (V.X o).w985024
  have hD : 1 + Real.log |(discr (V.X o).F : ℝ)| ≤ (V.X o).size := w839491 _
  have hpos : (0 : ℝ) < ((discr (V.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have w348618 : ((discr (V.X o).F).natAbs : ℝ) ≤ Real.exp (V.X o).size := by
    rw [← Real.log_le_iff_le_exp hpos, Nat.cast_natAbs, Int.cast_abs]
    linarith
  have hL : (V.w630835 : ℝ) ≤ Real.exp (V.w630835 * (V.X o).size) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [(Nat.cast_nonneg V.w630835 : (0 : ℝ) ≤ V.w630835)]
  calc (V.w630835 : ℝ) * ((discr (V.X o).F).natAbs : ℝ) ^ V.w630835
      ≤ Real.exp (V.w630835 * (V.X o).size) * Real.exp (V.X o).size ^ V.w630835 :=
        mul_le_mul hL (pow_le_pow_left₀ hpos.le w348618 _) (pow_nonneg hpos.le _) (Real.exp_pos _).le
    _ = Real.exp (2 * V.w630835 * (V.X o).size) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

private theorem w402100 {Q a : ℝ} (w307765 : 0 ≤ Q) (ha : 0 ≤ a) (h : Q ≤ Real.exp a) : Real.log Q ≤ a := by
  rcases w307765.eq_or_lt with rfl | hQ
  · simpa using ha
  · exact (Real.log_le_iff_le_exp hQ).2 h

private theorem w886704 : (256 : ℝ) ≤ Real.exp 6 := by
  rw [← Real.log_le_iff_le_exp (by norm_num), show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith

theorem w084521.w306839 (V : w084521 hT s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp (δ * V.J o) ≤ V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (w785510 V pivot A c δ o) := by
  obtain ⟨C₀, w279872, hC₀⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ V.w946033 ≤ C₀ := ⟨max V.w946033 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c', w911698, w637352⟩ := s.w116232 (2 * V.w630835)
  obtain ⟨c₁, w323533, hc₁⟩ : ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      Real.log (s.σ.w095456 * s.β.d).factorial + (s.σ.w095456 * s.β.d : ℕ) * (2 * V.w630835 + d) ≤ c₁ :=
    ⟨_, by positivity, le_rfl⟩
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊, C₀ + c₁ + c' + 7, by positivity, fun o pivot hmax w657095 => ?_⟩
  have w513829 : 1 ≤ V.J o := V.v207317 o
  have w340300 : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).w985024
  have w605702 : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.w885716 o i)]
    have h1 := V.w205103 o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.w946033 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, w094685, w821693, w790069, w155126, w447609⟩ :=
    hT.w922607.1 4 (V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) w657095
  have w004919 := w447609 C₀ w279872
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have w190203 : (0 : ℝ) < q := by exact_mod_cast w094685
  norm_num at w821693 w790069 w155126
  choose t w846707 w384587 htv using fun i => w795095 (F := (V.X o).F) (V.w885716 o i)
  have w307765 : (0 : ℝ) ≤ V.w630835 * ((discr (V.X o).F).natAbs : ℝ) ^ V.w630835 := by positivity
  have w119461 := w402100 w307765 (by positivity) (V.w451231 o)
  obtain ⟨U, w416294, w120466, w262376⟩ := (V.C o).w166473 (V.admissible o) hT (V.reduced o)
  choose w102783 w957624 using w262376
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.w095456 * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.w095456 * s.β.d : ℕ) := Nat.cast_nonneg _
    refine w120466.trans ?_
    calc Real.log (s.σ.w095456 * s.β.d).factorial + (s.σ.w095456 * s.β.d : ℕ) *
          (Real.log (V.w630835 * ((discr (V.X o).F).natAbs : ℝ) ^ V.w630835) + d * (V.X o).size)
        ≤ Real.log (s.σ.w095456 * s.β.d).factorial * (V.X o).size + (s.σ.w095456 * s.β.d : ℕ) *
          ((2 * V.w630835 + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have w969925 : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast w416294)]
    exact hUc
  have w976878 : ∀ v : InfinitePlace (V.X o).F, ∃ T : w559672 s, (V.C o).w040397 (V.f o) T
      (T.v563462 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have w008990 : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).w745650 hT (V.reduced o) w846707 (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.w885716 o _) ?_
    · rw [inv_pow, map_inv₀, w008990, inv_mul_le_iff₀ (pow_pos w190203 _), mul_one]
      exact (w605702 i).trans w004919
    · rw [map_mul, w008990, v.map_natCast]
      have hd := w637352 _ _ w307765 hs (V.w451231 o)
      have hp := V.w885716 o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact w886704.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.w923518 (V.w630835 * ((discr (V.X o).F).natAbs : ℝ) ^ V.w630835)
          ≤ (U : ℝ) * (q : ℝ) ^ 8 * Real.exp (c' * (V.X o).size) := by gcongr
        _ ≤ Real.exp (c₁ * (V.X o).size) * (256 * V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩) *
            Real.exp (c' * (V.X o).size) := by gcongr
        _ = Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) *
            V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩ := by ring
        _ ≤ _ := by gcongr
  choose w774379 w416952 using w976878
  refine ⟨{
      q := q
      U := U
      t := t
      w931462 := w102783
      w404215 := w774379
      q_pos := w094685
      w222319 := w416294
      w796742 := w846707
      w141350 := ?_
      w417486 := ?_
      w687456 := fun i => ?_
      w887930 := ?_
      w431075 := fun v a => ?_
      w409131 := fun l => w957624 l _ _ _ _
      w517418 := w416952 }⟩
  · have w376869 : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩ := w790069
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul w886704 (w605702 _)
            (V.w885716 o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos w190203 8) w376869
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.w205103 o i
    have h3 : V.w946033 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := w384587 i
    nlinarith
  · linarith
  · have w573381 := (htv ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos w190203 _)]
    linarith [hmax a]

end w439130.w250134
