module

public import P.M22064

@[expose] public section

namespace w387988.w007212

open w387988.w304991 MeasureTheory

private lemma w085277 {Z : ℝ} (w512847 : 0 ≤ Z) (A : ℤ) :
    ((|A| ^ 3 : ℤ) : ℝ) ≤ Z ↔
      A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le,
    Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) w512847 (by norm_num)]
  norm_num

private lemma w284888 {σ : ℤ} {V Z : ℝ} (w512847 : 0 ≤ Z) {m : ℕ} {a b : ℤ}
    (hfin : (w866074 σ V Z).Finite) :
    {q : ℤ × ℤ | q ∈ w866074 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard =
      ∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) with
          A ≡ a [ZMOD m],
        {B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * w160820 A B ∧
          ((σ * w160820 A B : ℤ) : ℝ) ≤ V}.ncard := by
  have w539228 : {q : ℤ × ℤ | q ∈ w866074 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧
      q.2 ≡ b [ZMOD m]}.Finite := hfin.subset fun q hq => hq.1
  rw [Set.ncard_eq_toFinset_card _ w539228, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨hA, hAa⟩ := Finset.mem_filter.mp hA
    rw [← Set.ncard_coe_finset]
    conv_rhs => rw [← Set.ncard_image_of_injective _ (Prod.mk_right_injective A)]
    refine congrArg Set.ncard ?_
    ext ⟨x, y⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, w866074, Set.mem_ofPred_eq,
      Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h₁, h₂, -⟩, -, h₃⟩, rfl⟩
      exact ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
      exact ⟨⟨⟨h₁, h₂, (w085277 w512847 _).2 hA⟩, hAa, h₃⟩, rfl⟩
  · intro q hq
    obtain ⟨⟨-, -, h⟩, ha, -⟩ := w539228.mem_toFinset.1 hq
    exact Finset.mem_filter.mpr ⟨(w085277 w512847 q.1).1 h, ha⟩

private lemma w773864 (w269974 : w836406) (htail : w748023)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {V Z : ℝ} (hV : 0 < V) (w677867 : V ≤ Z) :
    |(volume (w502418 σ V Z)).toReal - w521684 σ * V ^ ((5 : ℝ) / 6)| ≤
      V * Z ^ (-(1 : ℝ) / 6) := by
  obtain ⟨-, hpos, -, w808692⟩ := w269974 σ hσ
  have w093810 : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg hV.le (Real.rpow_nonneg (hV.le.trans w677867) _)
  have w035544 := w808692 V hV
  have hfin : volume (w844503 σ V) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at w035544
    have : 0 < w521684 σ * V ^ ((5 : ℝ) / 6) := by positivity
    linarith
  have w469651 : w502418 σ V Z ⊆ w844503 σ V := fun p hp => hp.1
  have w238706 : volume (w502418 σ V Z) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono w469651)
  have w305320 : (volume (w502418 σ V Z)).toReal ≤ w521684 σ * V ^ ((5 : ℝ) / 6) := by
    rw [← w035544]
    exact ENNReal.toReal_mono hfin (measure_mono w469651)
  have w807491 : w521684 σ * V ^ ((5 : ℝ) / 6) ≤
      (volume (w502418 σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6) := by
    rw [← w035544]
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg w093810) ?_
    calc volume (w844503 σ V)
        ≤ volume (w502418 σ V Z ∪ {p : ℝ × ℝ | p ∈ w844503 σ V ∧ Z < |p.1| ^ 3}) := by
          refine measure_mono fun p hp => ?_
          rcases le_or_gt (|p.1| ^ 3) Z with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
      _ ≤ volume (w502418 σ V Z) + volume {p : ℝ × ℝ | p ∈ w844503 σ V ∧ Z < |p.1| ^ 3} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (volume (w502418 σ V Z)).toReal +
            ENNReal.ofReal (V * Z ^ (-(1 : ℝ) / 6)) := by
          rw [ENNReal.ofReal_toReal w238706]
          exact add_le_add le_rfl (htail σ hσ V Z hV w677867)
      _ = ENNReal.ofReal ((volume (w502418 σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6)) :=
          (ENNReal.ofReal_add ENNReal.toReal_nonneg w093810).symm
  rw [abs_le]
  constructor <;> linarith

theorem w752349 : w910034 := by
  intro w377618 w686411 w583871 w105017 w335322 w254330 w674138 σ hσ V Z hV w677867 m hm a b
  have w512847 : 1 ≤ Z := hV.trans w677867
  set R := ⌊Z ^ ((1 : ℝ) / 3)⌋₊ with w726349
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set S := ∑ A ∈ Finset.Icc (-(R : ℤ)) R, w304640 σ V A with w677583
  set T := ∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m], w304640 σ V A with w954161
  set C := (volume (w502418 σ V Z)).toReal with w517777
  set D := w521684 σ * V ^ ((5 : ℝ) / 6) with w134855
  have w400209 : |∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m],
      (({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * w160820 A B ∧
        ((σ * w160820 A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - T / m| ≤ 2 * (2 * R + 1) := by
    rw [w954161, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun A _ => w377618 σ hσ V (by linarith) m hm A b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc (-(R : ℤ)) R).card : ℝ) = 2 * R + 1 := by
      rw [Int.card_Icc, show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
      push_cast
      ring
    have hle : ((({A ∈ Finset.Icc (-(R : ℤ)) R | A ≡ a [ZMOD m]}).card : ℕ) : ℝ) ≤ 2 * R + 1 :=
      hcard ▸ Nat.cast_le.mpr (Finset.card_filter_le _ _)
    linarith
  obtain ⟨hbound, c, hmono, hanti⟩ := w686411 σ hσ V (by linarith)
  have w238992 : |T - S / m| ≤ 4 * V ^ ((1 : ℝ) / 2) :=
    w583871 (w304640 σ V) _ c hbound hmono hanti m hm a _ _
  have w303042 : |S - C| ≤ 4 * V ^ ((1 : ℝ) / 2) := w105017 σ hσ V Z hV w512847
  have w370334 : |C - D| ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    w773864 w335322 w254330 hσ (by linarith) w677867
  have w157548 : ∀ x : ℝ, |x / m| ≤ |x| := fun x => by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_self (abs_nonneg x) hm'
  have w137697 : |T / m - D / (m : ℝ) ^ 2| ≤
      4 * V ^ ((1 : ℝ) / 2) + 4 * V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by
    have e : T / m - D / (m : ℝ) ^ 2 = (T - S / m + (S - C) / m + (C - D) / m) / m := by
      field_simp
      ring
    rw [e]
    refine (w157548 _).trans ((abs_add_three _ _ _).trans ?_)
    linarith [w157548 (S - C), w157548 (C - D)]
  have hR : (R : ℝ) ≤ Z ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have w641926 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow w512847 (by norm_num)
  have w846249 : 0 ≤ V ^ ((1 : ℝ) / 2) := by positivity
  have hT₀ : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  rw [w284888 (by linarith) (w674138 σ V Z), Nat.cast_sum]
  refine (abs_sub_le _ (T / m) _).trans ?_
  linarith

end w387988.w007212
