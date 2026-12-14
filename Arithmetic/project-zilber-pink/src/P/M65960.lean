module
public import P.M10891
public import P.M35296

@[expose] public section

noncomputable section
open scoped ENNReal
namespace w883580.Field.v640539
open w357961
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w883076 (T : v556251) {m n : ℕ}
    (h : T.w857491 (m : ℝ) (T.o.pow Unit) = T.w857491 (n : ℝ) (T.o.pow Unit)) : m = n := by
  have hm := v517067.w695196 (T := T) (ι := Unit) (Nat.cast_nonneg m)
  rw [h, v517067.w695196 (Nat.cast_nonneg n)] at hm
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hm
  rw [ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hm
  exact_mod_cast hm.symm

theorem w781264 (K : Type) [Field K] [CharZero K] [Algebra O K] {q : ℤ} (hq : q ≠ 0) : (q : O) ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap O K) h
  rw [map_intCast, map_zero, Int.cast_eq_zero] at h'
  exact hq h'

theorem w506857 (K : Type) [Field K] [CharZero K] [Algebra O K] {n : ℕ} (hn : n ≠ 0) : (n : O) ≠ 0 := by
  have h := w781264 (O := O) K (q := (n : ℤ)) (by exact_mod_cast hn)
  rwa [Int.cast_natCast] at h

theorem v939105 {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : B.val (a * b) = B.val a + B.val b := by
  have w189081 : B.T.o.pow Unit ∈ B.T.C Unit := v556251.w909028
  have h1 := B.scalar (κ := Unit) (a * b) (mul_ne_zero ha hb) _ w189081
  have h2 := B.scalar (κ := Unit) b hb _ w189081
  have h3 := B.scalar (κ := Unit) a ha _ (B.T.w647272 (B.val b : ℝ) _ w189081)
  have w387345 : (a * b) • (1 : Matrix Unit Unit O) = (a • (1 : Matrix Unit Unit O)) * (b • 1) := by
    rw [smul_mul_smul_comm, one_mul]
  have h2' : ((B.iso Unit).symm (B.T.o.pow Unit)).map (b • (1 : Matrix Unit Unit O)) =
      (B.iso Unit).symm (B.T.w857491 (B.val b : ℝ) (B.T.o.pow Unit)) := by
    rw [← h2, OrderIso.symm_apply_apply]
  rw [w387345, ← v747052.Sub.v708928, h2', h3, v517067.w025931] at h1
  have h4 := w883076 B.T (m := B.val a + B.val b) (n := B.val (a * b)) (by push_cast; exact h1)
  omega

theorem v511997 : B.val 1 = 0 := by
  have w189081 : B.T.o.pow Unit ∈ B.T.C Unit := v556251.w909028
  have h := B.scalar (κ := Unit) (1 : O) one_ne_zero _ w189081
  rw [one_smul, v747052.Sub.v117787, OrderIso.apply_symm_apply] at h
  apply w883076 B.T
  rw [← h, Nat.cast_zero, v556251.w033000 w189081]

theorem v286949 {a : O} (ha : a ≠ 0) : B.val (-a) = B.val a := by
  have hn1 : (-1 : O) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1 : B.val (-1 : O) = 0 := by
    have h := B.v939105 hn1 hn1
    rw [neg_one_mul, neg_neg, B.v511997] at h
    omega
  rw [neg_eq_neg_one_mul, B.v939105 hn1 ha, h1, zero_add]

theorem w368614 (e : ℕ) : B.val (((P : ℕ) : O) ^ e) = e := by
  have hP : ((P : ℕ) : O) ≠ 0 := w506857 𝔽 P.prop.ne_zero
  induction e with
  | zero => rw [pow_zero]; exact B.v511997
  | succ e ih => rw [pow_succ, B.v939105 (pow_ne_zero _ hP) hP, ih, B.w873817]

theorem w406729 {n : ℕ} (hn : n ≠ 0) (hd : ¬ (P : ℕ) ∣ n) : B.val (n : O) = 0 := by
  have hn' : (n : O) ≠ 0 := w506857 𝔽 hn
  have hP : ((P : ℕ) : O) ≠ 0 := w506857 𝔽 P.prop.ne_zero
  have w224487 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (B.w086193 _ hP 1).2 (by rw [B.w873817])
    rwa [pow_one] at h
  have hcop : IsCoprime (n : ℤ) ((P : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd P.prop).mpr hd)
  obtain ⟨u, v, huv⟩ := hcop
  by_contra h0
  have hmem : (n : O) ∈ 𝔓 := by
    have h := (B.w086193 _ hn' 1).2 (by omega)
    rwa [pow_one] at h
  have h1 : (1 : O) ∈ 𝔓 := by
    have h := congrArg (Int.cast : ℤ → O) huv
    push_cast at h
    rw [← h]
    exact 𝔓.add_mem (𝔓.mul_mem_left _ hmem) (𝔓.mul_mem_left _ w224487)
  have h2 := (B.w086193 1 one_ne_zero 1).1 (by rwa [pow_one])
  rw [B.v511997] at h2
  omega

theorem v009364 {n : ℕ} (hn : n ≠ 0) : B.val (n : O) = padicValNat P n := by
  have : Fact (Nat.Prime (P : ℕ)) := ⟨P.prop⟩
  obtain ⟨e, m, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn P P.prop.ne_one
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hP : ((P : ℕ) : O) ≠ 0 := w506857 𝔽 P.prop.ne_zero
  rw [Nat.cast_mul, Nat.cast_pow, B.v939105 (pow_ne_zero _ hP) (w506857 𝔽 hm),
    B.w368614, B.w406729 hm hd, padicValNat.mul (pow_ne_zero _ P.prop.ne_zero) hm,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hd]

theorem v245946 {q : ℤ} (hq : q ≠ 0) : B.val (q : O) = padicValInt P q := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_natCast, B.v009364 hn]
    simp [padicValInt]
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_neg, Int.cast_natCast, B.v286949 (w506857 𝔽 hn), B.v009364 hn]
    simp [padicValInt]

theorem w391798 : B.T.v001542 P := by
  intro ι _ _ S hS q hq
  have h := B.scalar ((q : ℤ) : O) (w781264 𝔽 hq) S hS
  have ht : ((q : ℤ) : O) • (1 : Matrix ι ι O) = tov129527 (q • (1 : Matrix ι ι ℤ)) := by
    ext i j
    simp only [tov129527, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [ht, B.iso_map, OrderIso.apply_symm_apply, B.v245946 hq] at h
  exact h

end w883580.Field.v640539

namespace w883580.Field.w507421
open w357961
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}

end w883580.Field.w507421
