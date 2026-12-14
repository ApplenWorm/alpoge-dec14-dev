module

public import P.M70871

@[expose] public section

noncomputable section
open scoped BigOperators NumberField

namespace w920300.v493898.w435966.w890708

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]


def w040556 (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) : Matrix D D ℤ := fun d e => b.repr (ϖ * b e) d

def w904693 (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) : ℝ := 1 + ∑ d, ∑ e, ((|w040556 b ϖ d e| : ℤ) : ℝ)

def w108567 (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) (r : ℕ) (ν : Type) [DecidableEq ν] :
    Matrix ((Fin (r + 1) × ν) × D) ((Fin (r + 1) × ν) × D) ℤ :=
  fun j k => if j.1.2 = k.1.2 then
    (((k.1.1 : ℕ).choose (j.1.1 : ℕ) : ℕ) : ℤ) * (w040556 b ϖ ^ ((k.1.1 : ℕ) - (j.1.1 : ℕ))) j.2 k.2 else 0


omit [NumberField L] in
theorem w960455 (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) :
    w040556 b ϖ = Algebra.leftMulMatrix b ϖ := by
  ext d e
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem w528021 (M : Matrix D D ℤ) (d : D) (p : ℕ) :
    ∑ e, |(M ^ p) d e| ≤ (∑ d, ∑ e, |M d e|) ^ p := by
  induction p generalizing d with
  | zero =>
    have h1 : ∀ e, |(1 : Matrix D D ℤ) d e| = if d = e then 1 else 0 := by
      intro e
      rw [Matrix.one_apply]
      split_ifs <;> simp
    simp only [pow_zero, h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true, le_refl]
  | succ p ih =>
    have hS : 0 ≤ ∑ d, ∑ e, |M d e| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc ∑ e, |(M ^ (p + 1)) d e| ≤ ∑ e, ∑ f, |(M ^ p) d f| * |M f e| := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [pow_succ, Matrix.mul_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ = ∑ f, |(M ^ p) d f| * ∑ e, |M f e| := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ f, |(M ^ p) d f| * ∑ d, ∑ e, |M d e| := by
          refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact Finset.single_le_sum (f := fun f => ∑ e, |M f e|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ f)
      _ = (∑ f, |(M ^ p) d f|) * ∑ d, ∑ e, |M d e| := by rw [Finset.sum_mul]
      _ ≤ (∑ d, ∑ e, |M d e|) ^ p * ∑ d, ∑ e, |M d e| := mul_le_mul_of_nonneg_right (ih d) hS
      _ = (∑ d, ∑ e, |M d e|) ^ (p + 1) := (pow_succ _ _).symm

theorem w629669 {S : ℤ} (hS : 0 ≤ S) {r i : ℕ} (hi : i ≤ r) :
    ∑ l ∈ Finset.range (r + 1), ((l.choose i : ℕ) : ℤ) * S ^ (l - i) ≤ (1 + S) ^ r := by
  calc ∑ l ∈ Finset.range (r + 1), ((l.choose i : ℕ) : ℤ) * S ^ (l - i)
        = ∑ l ∈ Finset.Ico i (r + 1), ((l.choose i : ℕ) : ℤ) * S ^ (l - i) := by
          refine (Finset.sum_subset ?_ ?_).symm
          · intro l hl
            simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢
            omega
          · intro l hl hl'
            simp only [Finset.mem_Ico, Finset.mem_range, not_and, not_lt] at hl hl'
            rw [Nat.choose_eq_zero_of_lt (by omega)]
            simp
      _ = ∑ m ∈ Finset.range (r + 1 - i), (((i + m).choose i : ℕ) : ℤ) * S ^ (i + m - i) :=
          Finset.sum_Ico_eq_sum_range _ _ _
      _ ≤ ∑ m ∈ Finset.range (r + 1 - i), ((r.choose m : ℕ) : ℤ) * S ^ m := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_range] at hm
          have w588651 : i + m ≤ r := by omega
          rw [Nat.add_sub_cancel_left]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hS _)
          rw [Nat.choose_symm_add]
          exact_mod_cast Nat.choose_le_choose m w588651
      _ ≤ ∑ m ∈ Finset.range (r + 1), ((r.choose m : ℕ) : ℤ) * S ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
            simp only [Finset.mem_range] at hm ⊢
            omega)
            fun _ _ _ => by positivity
      _ = (1 + S) ^ r := by
          rw [add_comm (1 : ℤ) S, add_pow]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [one_pow, mul_one, mul_comm]

theorem w474618 {R : Type*} [CommRing R] (x : R) {r i k : ℕ} (hk : k ≤ r) :
    ∑ l ∈ Finset.range (r + 1),
        ((l.choose i : ℕ) : R) * x ^ (l - i) * (((k.choose l : ℕ) : R) * (-x) ^ (k - l)) =
      if i = k then 1 else 0 := by
  by_cases hik : i ≤ k
  · have h1 : ∀ l ∈ Finset.range (r + 1),
        ((l.choose i : ℕ) : R) * x ^ (l - i) * (((k.choose l : ℕ) : R) * (-x) ^ (k - l)) =
          if l ∈ Finset.Ico i (k + 1) then ((k.choose i : ℕ) : R) *
            ((((k - i).choose (l - i) : ℕ) : R) * (x ^ (l - i) * (-x) ^ ((k - i) - (l - i)))) else 0 := by
      intro l _
      split_ifs with h
      · rw [Finset.mem_Ico] at h
        have hc := Nat.choose_mul (n := k) (k := l) (s := i) h.1
        have he : k - l = (k - i) - (l - i) := by omega
        rw [he]
        have hc' : ((l.choose i : ℕ) : R) * ((k.choose l : ℕ) : R) =
            ((k.choose i : ℕ) : R) * (((k - i).choose (l - i) : ℕ) : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm (l.choose i), hc]
        linear_combination (x ^ (l - i) * (-x) ^ ((k - i) - (l - i))) * hc'
      · rw [Finset.mem_Ico, not_and, not_lt] at h
        by_cases w425870 : i ≤ l
        · rw [Nat.choose_eq_zero_of_lt (by have := h w425870; omega : k < l)]
          simp
        · rw [Nat.choose_eq_zero_of_lt (by omega : l < i)]
          simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hf : (Finset.range (r + 1)).filter (fun l => l ∈ Finset.Ico i (k + 1)) = Finset.Ico i (k + 1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hf, Finset.sum_Ico_eq_sum_range, ← Finset.mul_sum]
    have hn : k + 1 - i = (k - i) + 1 := by omega
    have hs : ∑ m ∈ Finset.range (k + 1 - i), ((((k - i).choose (i + m - i) : ℕ) : R) *
        (x ^ (i + m - i) * (-x) ^ ((k - i) - (i + m - i)))) = (x + -x) ^ (k - i) := by
      rw [hn, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.add_sub_cancel_left]
      ring
    rw [hs, add_neg_cancel]
    by_cases he : i = k
    · subst he
      simp
    · rw [zero_pow (by omega), mul_zero, if_neg he]
  · rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases w425870 : i ≤ l
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < l)]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : l < i)]
      simp

omit [NumberField L] in
theorem w368254 (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) (r : ℕ) (ν : Type) [DecidableEq ν]
    (i l : Fin (r + 1)) {n n' : ν} (h : n ≠ n') (d e : D) :
    w108567 b ϖ r ν ((i, n), d) ((l, n'), e) = 0 := by
  simp [w108567, h]

omit [NumberField L] in
theorem w327552 (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) (r : ℕ) (ν : Type) [DecidableEq ν]
    (i l : Fin (r + 1)) (n : ν) (d e : D) :
    w108567 b ϖ r ν ((i, n), d) ((l, n), e) =
      (((l : ℕ).choose (i : ℕ) : ℕ) : ℤ) * (w040556 b ϖ ^ ((l : ℕ) - (i : ℕ))) d e := by
  simp [w108567]

omit [NumberField L] in
theorem w152271 (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) (r : ℕ) (ν : Type) [DecidableEq ν]
    (i l : Fin (r + 1)) (n : ν) (d e : D) :
    w108567 b ϖ r ν ((i, n), d) ((l, n), e) =
      Algebra.leftMulMatrix b ((((l : ℕ).choose (i : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (i : ℕ))) d e := by
  rw [w327552, map_mul, map_natCast, map_pow, ← w960455]
  conv_rhs => rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]

theorem w899920 (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) : w904693 b (-ϖ) = w904693 b ϖ := by
  simp [w904693, w040556, neg_mul, abs_neg]

theorem w366768 (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) (r : ℕ) (ν : Type) [Fintype ν]
    [DecidableEq ν] : w108567 b ϖ r ν * w108567 b (-ϖ) r ν = 1 := by
  ext ⟨⟨i, n⟩, d⟩ ⟨⟨k, n'⟩, e⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_eq_single n
    (fun n'' _ w713276 => Finset.sum_eq_zero fun f _ => by
      rw [w368254 b ϖ r ν i l (Ne.symm w713276), zero_mul])
    (fun h => absurd (Finset.mem_univ n) h)]
  by_cases hn : n = n'
  · subst hn
    simp only [w152271]
    rw [Finset.sum_congr rfl fun l _ => (Matrix.mul_apply (M := Algebra.leftMulMatrix b _)
      (N := Algebra.leftMulMatrix b _)).symm]
    rw [← Matrix.sum_apply]
    simp only [← map_mul]
    rw [← map_sum]
    rw [Fin.sum_univ_eq_sum_range (fun l => ((l.choose (i : ℕ) : ℕ) : 𝓞 L) * ϖ ^ (l - (i : ℕ)) *
      (((((k : ℕ).choose l : ℕ) : 𝓞 L)) * (-ϖ) ^ ((k : ℕ) - l))) (r + 1),
      w474618 ϖ (Nat.lt_succ_iff.mp k.isLt)]
    by_cases hik : i = k
    · subst hik
      simp [Matrix.one_apply]
    · have : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
      rw [if_neg this, map_zero, Matrix.zero_apply, Matrix.one_apply, if_neg]
      intro h
      exact hik (by simp_all)
  · rw [Matrix.one_apply, if_neg (by simp [hn])]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun f _ => ?_
    rw [w368254 b (-ϖ) r ν l k hn, mul_zero]

theorem w829837 (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) (r : ℕ) (ν : Type) [Fintype ν]
    [DecidableEq ν] (j : (Fin (r + 1) × ν) × D) :
    ∑ k, ((|w108567 b ϖ r ν j k| : ℤ) : ℝ) ≤ w904693 b ϖ ^ r := by
  obtain ⟨⟨i, n⟩, d⟩ := j
  set S : ℤ := ∑ d, ∑ e, |w040556 b ϖ d e| with w677583
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hint : ∑ k, |w108567 b ϖ r ν ((i, n), d) k| ≤ (1 + S) ^ r := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun l _ => Finset.sum_eq_single n
      (fun n'' _ w713276 => Finset.sum_eq_zero fun f _ => by
        rw [w368254 b ϖ r ν i l (Ne.symm w713276), abs_zero])
      (fun h => absurd (Finset.mem_univ n) h)]
    simp only [w327552, abs_mul, Nat.abs_cast, ← Finset.mul_sum]
    calc ∑ l : Fin (r + 1), (((l : ℕ).choose (i : ℕ) : ℕ) : ℤ) *
            ∑ e, |(w040556 b ϖ ^ ((l : ℕ) - (i : ℕ))) d e|
          ≤ ∑ l : Fin (r + 1), (((l : ℕ).choose (i : ℕ) : ℕ) : ℤ) * S ^ ((l : ℕ) - (i : ℕ)) :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (w528021 _ _ _) (by positivity)
        _ = ∑ l ∈ Finset.range (r + 1), ((l.choose (i : ℕ) : ℕ) : ℤ) * S ^ (l - (i : ℕ)) :=
            Fin.sum_univ_eq_sum_range (fun l => ((l.choose (i : ℕ) : ℕ) : ℤ) * S ^ (l - (i : ℕ))) _
        _ ≤ (1 + S) ^ r := w629669 hS (Nat.lt_succ_iff.mp i.isLt)
  unfold w904693
  rw [w677583] at hint
  exact_mod_cast hint

theorem w823799 (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) (r : ℕ) (ν : Type) [Fintype ν]
    [DecidableEq ν] (u : (Fin (r + 1) × ν) × D → ℤ) (x : Fin (r + 1) × ν) :
    ∑ d, (w108567 b ϖ r ν).mulVec u (x, d) • b d =
      ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
        ∑ e, u ((l, x.2), e) • b e := by
  obtain ⟨i, n⟩ := x
  have w036682 : ∀ (p : ℕ) (e : D), ϖ ^ p * b e = ∑ d, (((w040556 b ϖ ^ p) d e : ℤ) : 𝓞 L) * b d := by
    intro p e
    conv_lhs => rw [← b.sum_repr (ϖ ^ p * b e)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [zsmul_eq_mul, w960455, ← map_pow, Algebra.leftMulMatrix_eq_repr_mul]
  have w495259 : ∀ d, (w108567 b ϖ r ν).mulVec u ((i, n), d) =
      ∑ l : Fin (r + 1), ∑ e, (((l : ℕ).choose (i : ℕ) : ℕ) : ℤ) *
        (w040556 b ϖ ^ ((l : ℕ) - (i : ℕ))) d e * u ((l, n), e) := by
    intro d
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun l _ => Finset.sum_eq_single n
      (fun n'' _ w713276 => Finset.sum_eq_zero fun f _ => by
        rw [w368254 b ϖ r ν i l (Ne.symm w713276), zero_mul])
      (fun h => absurd (Finset.mem_univ n) h)]
    simp only [w327552]
  calc ∑ d, (w108567 b ϖ r ν).mulVec u ((i, n), d) • b d
        = ∑ d, ∑ l : Fin (r + 1), ∑ e, (((l : ℕ).choose (i : ℕ) : ℕ) : 𝓞 L) *
            (((w040556 b ϖ ^ ((l : ℕ) - (i : ℕ))) d e : ℤ) : 𝓞 L) * (u ((l, n), e) : 𝓞 L) * b d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [w495259, zsmul_eq_mul]
          push_cast
          simp only [Finset.sum_mul]
      _ = ∑ l : Fin (r + 1), ∑ e, ∑ d, (((l : ℕ).choose (i : ℕ) : ℕ) : 𝓞 L) *
            (((w040556 b ϖ ^ ((l : ℕ) - (i : ℕ))) d e : ℤ) : 𝓞 L) * (u ((l, n), e) : 𝓞 L) * b d := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ l : Fin (r + 1), ∑ e, (((l : ℕ).choose (i : ℕ) : ℕ) : 𝓞 L) * (u ((l, n), e) : 𝓞 L) *
            (ϖ ^ ((l : ℕ) - (i : ℕ)) * b e) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e _ => ?_
          rw [w036682, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [zsmul_eq_mul]
          ring

end w920300.v493898.w435966.w890708
