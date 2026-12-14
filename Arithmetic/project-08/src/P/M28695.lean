module
public import P.M92800

@[expose] public section

namespace w387988

open WithZero

variable {L : Type} [Field L]

private def w568583 {R : Type} [CommRing R] (t s s1 a b v w : R) : R :=
  - t ^ 8 * s ^ 3 - 3 * t ^ 7 * s ^ 2 * w + t ^ 7 * s1 ^ 2 * b - 3 * t ^ 6 * s ^ 2 * v
    - 3 * t ^ 6 * s * w ^ 2 + t ^ 6 * s1 ^ 2 * a - 4 * t ^ 6 * s1 * b * w
    - 6 * t ^ 5 * s * v * w - 4 * t ^ 5 * s1 * a * w - 2 * t ^ 5 * s1 * b * v
    + 4 * t ^ 5 * b * w ^ 2 - t ^ 5 * w ^ 3 - 3 * t ^ 4 * s ^ 2 - 3 * t ^ 4 * s * v ^ 2
    + t ^ 4 * s1 ^ 2 - 2 * t ^ 4 * s1 * a * v + 4 * t ^ 4 * a * w ^ 2 + 4 * t ^ 4 * b * v * w
    - 3 * t ^ 4 * v * w ^ 2 - 6 * t ^ 3 * s * w + 2 * t ^ 3 * s1 * b - 4 * t ^ 3 * s1 * w
    + 4 * t ^ 3 * a * v * w + t ^ 3 * b * v ^ 2 - 3 * t ^ 3 * v ^ 2 * w - t ^ 2 * s * a
    - t ^ 2 * s * v + 2 * t ^ 2 * s1 * a - 2 * t ^ 2 * s1 * v + t ^ 2 * a * v ^ 2
    - 4 * t ^ 2 * b * w - t ^ 2 * v ^ 3 + t ^ 2 * w ^ 2 - 5 * t * a * w - 2 * t * b * v
    + 3 * t * v * w - 3 * s + 2 * s1 - 3 * a * v + 3 * v ^ 2

private lemma w056722 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (t s s1 a b v w : R) :
    φ (w568583 t s s1 a b v w) =
      w568583 (φ t) (φ s) (φ s1) (φ a) (φ b) (φ v) (φ w) := by
  simp only [w568583, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

private lemma w694890 (e : L) : (RatFunc.X - RatFunc.C e : RatFunc L) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr (Polynomial.X_sub_C_ne_zero e)

open Classical in
private lemma w587900 (e : L) :
    RatFunc.inftyValuation L (RatFunc.X - RatFunc.C e) = exp 1 := by
  have h : (RatFunc.X - RatFunc.C e : RatFunc L) =
      algebraMap (Polynomial L) (RatFunc L) (Polynomial.X - Polynomial.C e) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial _ (Polynomial.X_sub_C_ne_zero e),
    Polynomial.natDegree_X_sub_C]
  rfl

open Classical in
private lemma w237097 (e : L) :
    RatFunc.X / (RatFunc.X - RatFunc.C e) ∈ (RatFunc.inftyValuation L).integer := by
  rw [Valuation.mem_integer_iff, map_div₀, RatFunc.inftyValuation.X, w587900,
    div_self exp_ne_zero]

open Classical in
private lemma w290570 (c : L) : RatFunc.C c ∈ (RatFunc.inftyValuation L).integer := by
  rw [Valuation.mem_integer_iff]
  by_cases hc : c = 0
  · simp [hc]
  · rw [RatFunc.inftyValuation.C _ hc]

open Classical in
private lemma w609602 : (RatFunc.X : RatFunc L)⁻¹ ∈ (RatFunc.inftyValuation L).integer := by
  rw [Valuation.mem_integer_iff, map_inv₀, RatFunc.inftyValuation.X, ← exp_neg]
  exact exp_le_exp.mpr (by norm_num)

private noncomputable def w373350 (A B e : L) : RatFunc L :=
  RatFunc.C ((3 * e ^ 2 + A) * e ^ 2) * (RatFunc.X / (RatFunc.X - RatFunc.C e)) +
    RatFunc.C (2 * (e ^ 3 + A * e + B) * e) * (RatFunc.X / (RatFunc.X - RatFunc.C e)) *
      (RatFunc.X / (RatFunc.X - RatFunc.C e) + 1)

private noncomputable def w819386 (A B e : L) : RatFunc L :=
  -(RatFunc.C ((3 * e ^ 2 + A) * e ^ 2) * (RatFunc.X / (RatFunc.X - RatFunc.C e)) *
      (2 + RatFunc.X / (RatFunc.X - RatFunc.C e))) -
    RatFunc.C (4 * (e ^ 3 + A * e + B) * e) * (RatFunc.X / (RatFunc.X - RatFunc.C e)) *
      (1 + RatFunc.X / (RatFunc.X - RatFunc.C e) + (RatFunc.X / (RatFunc.X - RatFunc.C e)) ^ 2)

open Classical in
private lemma w222171 (A B e : L) : w373350 A B e ∈ (RatFunc.inftyValuation L).integer := by
  have hu := w237097 e
  unfold w373350
  exact Subring.add_mem _ (Subring.mul_mem _ (w290570 _) hu)
    (Subring.mul_mem _ (Subring.mul_mem _ (w290570 _) hu) (Subring.add_mem _ hu (Subring.one_mem _)))

open Classical in
private lemma w990502 (A B e : L) :
    w819386 A B e ∈ (RatFunc.inftyValuation L).integer := by
  have hu := w237097 e
  have h2 : (2 : RatFunc L) ∈ (RatFunc.inftyValuation L).integer := by
    simp [Valuation.mem_integer_iff] at *
  unfold w819386
  refine Subring.sub_mem _ (Subring.neg_mem _ ?_) ?_
  · exact Subring.mul_mem _ (Subring.mul_mem _ (w290570 _) hu) (Subring.add_mem _ h2 hu)
  · exact Subring.mul_mem _ (Subring.mul_mem _ (w290570 _) hu)
      (Subring.add_mem _ (Subring.add_mem _ (Subring.one_mem _) hu) (Subring.pow_mem _ hu 2))

private lemma w242882 (A B e : L) :
    RatFunc.C (3 * e ^ 2 + A) / (RatFunc.X - RatFunc.C e) +
        2 * RatFunc.C (e ^ 3 + A * e + B) / (RatFunc.X - RatFunc.C e) ^ 2 =
      RatFunc.C (3 * e ^ 2 + A) * RatFunc.X⁻¹ +
        RatFunc.C (5 * e ^ 3 + 3 * A * e + 2 * B) * RatFunc.X⁻¹ ^ 2 +
          RatFunc.X⁻¹ ^ 3 * w373350 A B e := by
  have h1 : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
  have h2 := w694890 (L := L) e
  simp only [w373350, map_add, map_mul, map_pow, map_ofNat]
  field_simp
  ring

private lemma w268096 (A B e : L) :
    -RatFunc.C (3 * e ^ 2 + A) / (RatFunc.X - RatFunc.C e) ^ 2 -
        4 * RatFunc.C (e ^ 3 + A * e + B) / (RatFunc.X - RatFunc.C e) ^ 3 =
      -(RatFunc.C (3 * e ^ 2 + A) * RatFunc.X⁻¹ ^ 2) -
        2 * RatFunc.C (5 * e ^ 3 + 3 * A * e + 2 * B) * RatFunc.X⁻¹ ^ 3 +
          RatFunc.X⁻¹ ^ 4 * w819386 A B e := by
  have h1 : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
  have h2 := w694890 (L := L) e
  simp only [w819386, map_add, map_mul, map_pow, map_ofNat]
  field_simp
  ring

private lemma w614531 (A B : L) (p : ℕ) (x : ℕ → L) :
    w685134 A B p x = RatFunc.X +
      RatFunc.C (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)) * RatFunc.X⁻¹ +
        RatFunc.C (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)) * RatFunc.X⁻¹ ^ 2 +
          RatFunc.X⁻¹ ^ 3 * ∑ k ∈ Finset.Ico 1 p, w373350 A B (x k) := by
  unfold w685134
  rw [map_sum, map_sum]
  rw [Finset.sum_congr rfl (fun k _ => w242882 A B (x k))]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma w090919 (A B : L) (p : ℕ) (x : ℕ → L) :
    w719564 (w685134 A B p x) = 1 -
      RatFunc.C (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)) * RatFunc.X⁻¹ ^ 2 -
        2 * RatFunc.C (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)) *
          RatFunc.X⁻¹ ^ 3 +
          RatFunc.X⁻¹ ^ 4 * ∑ k ∈ Finset.Ico 1 p, w819386 A B (x k) := by
  rw [w497397, map_sum, map_sum]
  rw [Finset.sum_congr rfl (fun k _ => w268096 A B (x k))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma w547928 (A B : L) (p : ℕ) (x : ℕ → L) :
    w091525 A B p x * RatFunc.X =
      w568583 RatFunc.X⁻¹ (∑ k ∈ Finset.Ico 1 p, w373350 A B (x k))
        (∑ k ∈ Finset.Ico 1 p, w819386 A B (x k)) (RatFunc.C A) (RatFunc.C B)
        (RatFunc.C (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)))
        (RatFunc.C (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B))) := by
  have hA : RatFunc.C (w566442 A p x) =
      RatFunc.C A - 5 * RatFunc.C (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)) := by
    simp only [w566442, map_sub, map_mul, map_ofNat]
  have hB : RatFunc.C (w158316 A B p x) =
      RatFunc.C B - 7 * RatFunc.C (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)) := by
    simp only [w158316, map_sub, map_mul, map_ofNat]
  rw [w091525, hA, hB, w090919, w614531, w767112]
  generalize ∑ k ∈ Finset.Ico 1 p, w373350 A B (x k) = s
  generalize ∑ k ∈ Finset.Ico 1 p, w819386 A B (x k) = s1
  generalize RatFunc.C (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)) = v
  generalize RatFunc.C (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)) = w
  have h1 : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
  unfold w568583
  field_simp
  ring

open Classical in
private lemma w687315 (A B : L) (p : ℕ) (x : ℕ → L) :
    RatFunc.inftyValuation L (w091525 A B p x) < 1 := by
  set O := (RatFunc.inftyValuation L).integer
  have hs : (∑ k ∈ Finset.Ico 1 p, w373350 A B (x k)) ∈ O :=
    Subring.sum_mem _ (fun k _ => w222171 A B (x k))
  have hs1 : (∑ k ∈ Finset.Ico 1 p, w819386 A B (x k)) ∈ O :=
    Subring.sum_mem _ (fun k _ => w990502 A B (x k))
  have hH := w056722 O.subtype ⟨_, w609602⟩ ⟨_, hs⟩ ⟨_, hs1⟩ ⟨_, w290570 A⟩ ⟨_, w290570 B⟩
    ⟨_, w290570 (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A))⟩
    ⟨_, w290570 (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B))⟩
  simp only [Subring.coe_subtype] at hH
  have hmem := (w568583 (R := O) ⟨_, w609602⟩ ⟨_, hs⟩ ⟨_, hs1⟩ ⟨_, w290570 A⟩ ⟨_, w290570 B⟩
    ⟨_, w290570 (∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A))⟩
    ⟨_, w290570 (∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B))⟩).2
  rw [hH, ← w547928, Valuation.mem_integer_iff, map_mul,
    RatFunc.inftyValuation.X] at hmem
  have hpos : (1 : ℤᵐ⁰) < exp 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.mpr (by norm_num)
  by_contra w112245
  replace w112245 := not_lt.mp w112245
  have := mul_le_mul' w112245 (le_refl (exp (1 : ℤ)))
  rw [one_mul] at this
  exact absurd (lt_of_lt_of_le hpos (this.trans hmem)) (lt_irrefl _)

theorem w223172 (A B : L) (p : ℕ) (x : ℕ → L) :
    (w091525 A B p x).num.degree < (w091525 A B p x).denom.degree := by
  classical
  have w573381 := w687315 A B p x
  by_cases h0 : w091525 A B p x = 0
  · rw [h0, RatFunc.num_zero, RatFunc.denom_zero, Polynomial.degree_zero, Polynomial.degree_one]
    exact WithBot.bot_lt_coe 0
  · rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero _ h0, exp_lt_one_iff,
      RatFunc.intDegree] at w573381
    apply Polynomial.degree_lt_degree
    omega

end w387988
