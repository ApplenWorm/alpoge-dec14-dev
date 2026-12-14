module
public import P.M16620
public import P.M95130
public import P.M15746
public import P.M77241
public import P.M04569

@[expose] public section

noncomputable section

namespace w387988

open Polynomial w351061

def w491504 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], 3 ≤ w837410 f → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ n : ℤ, f.eval n ≠ 0 → w707597 (f.eval n) → |n| ≤ (B f.natDegree H : ℤ)

def w160819 (K : ℕ → ℕ → ℕ → ℕ) (e H : ℕ) : ℕ :=
  ((e + 1) * (2 ^ e * (e + 1) * H)) ^ 2 * w316588 e (2 ^ e * (e + 1) * H) ^ 4 *
    (∑ a ∈ Finset.range (e + 1), K a (2 ^ e * (e + 1) * H) 3) ^ 4

private theorem w812371 {a b m K R x y : ℤ} (hab : a * b = K * m) (hxy : x * a + y * b = R)
    (hm : w707597 m) : w856042 a.natAbs ^ 2 ∣ (a * (K * R) ^ 2).natAbs := by
  rw [← Int.natCast_dvd, w856042]
  push_cast
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun p hp => ?_
  · exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)).pow
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpa : (p : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    by_cases w205450 : (p : ℤ) ∣ K * R
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd w205450 2) a
    · have hK : ¬(p : ℤ) ∣ K := fun h => w205450 (dvd_mul_of_dvd_left h R)
      have hR : ¬(p : ℤ) ∣ R := fun h => w205450 (dvd_mul_of_dvd_right h K)
      have w527694 : (p : ℤ) ∣ m := by
        have : (p : ℤ) ∣ K * m := by rw [← hab]; exact dvd_mul_of_dvd_left hpa b
        exact (hpr.dvd_or_dvd this).resolve_left hK
      have hp2 : (p : ℤ) ^ 2 ∣ a * b := by rw [hab]; exact dvd_mul_of_dvd_right (hm p hpp w527694) K
      have hpb : ¬(p : ℤ) ∣ b := fun h => hR (by
        rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hpa x) (dvd_mul_of_dvd_right h y))
      have hcop : IsCoprime ((p : ℤ) ^ 2) b :=
        (hpr.irreducible.coprime_iff_not_dvd.mpr hpb).pow_left
      exact dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_right hp2) _

private theorem w652519 (P : ℤ[X]) {n : ℤ} (hn : n ≠ 0) :
    (P.eval n).natAbs ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs) * n.natAbs ^ P.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Int.natAbs_pos.mpr hn)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private theorem w997247 {x : ℤ} {H : ℕ} (h : |x| ≤ (H : ℤ)) : x.natAbs ≤ H := by
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem w990413 {K : ℕ → ℕ → ℕ → ℕ} (h : w437712 K) :
    w491504 (w160819 K) := by
  intro f hf H hH n w044520 w462571
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp [w837410] at hf
  obtain ⟨A, B, hAB, hcop, hsep, w795580⟩ := w291653 f hf
  obtain ⟨e, he⟩ : ∃ e, f.natDegree = e := ⟨_, rfl⟩
  obtain ⟨H', w837062⟩ : ∃ H', 2 ^ e * (e + 1) * H = H' := ⟨_, rfl⟩
  rw [he, w160819, w837062]
  have w671926 : A ≠ 0 := by
    rintro rfl
    exact w029106 (by rw [← hAB, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact w029106 (by rw [← hAB, mul_zero])
  have w648370 : A.natDegree + B.natDegree = e := by rw [← he, ← hAB, natDegree_mul w671926 hB0]
  have w539986 := w824009 w029106 hAB he.le hH
  have hBc := w824009 w029106 ((mul_comm B A).trans hAB) he.le hH
  rw [w837062] at w539986 hBc
  obtain ⟨U, V, R, hR, w551013, hUV⟩ :=
    w236933 hcop (by omega : A.natDegree ≤ e) (by omega) w539986 hBc
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [abs_zero]
    positivity
  have hxy : U.eval n * A.eval n + V.eval n * B.eval n = R := by simpa using congrArg (eval n) hUV
  have hab : A.eval n * B.eval n = 1 * f.eval n := by rw [one_mul, ← eval_mul, hAB]
  have ha : A.eval n ≠ 0 := fun h0 => w044520 (by rw [← hAB, eval_mul, h0, zero_mul])
  have w527312 : w856042 (A.eval n).natAbs ^ 2 ≤ (A.eval n).natAbs * R.natAbs ^ 2 := by
    have hpos : 0 < (A.eval n * (1 * R) ^ 2).natAbs :=
      Int.natAbs_pos.mpr (by rw [one_mul]; exact mul_ne_zero ha (pow_ne_zero 2 hR))
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Nat.le_of_dvd hpos (w812371 hab hxy w462571)
  have hb := h A hsep H' 3 w539986 n hn ha
  have w428469 : (1 : ℝ) / (((3 : ℕ) : ℝ) + 1) = 1 / 4 := by norm_num
  rw [w428469, show |(n : ℝ)| = (n.natAbs : ℝ) by rw [Nat.cast_natAbs, Int.cast_abs]] at hb
  have hX1 : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have w265629 : ((n.natAbs : ℝ) ^ ((A.natDegree : ℝ) - 1 - 1 / 4)) ^ 4 =
      (n.natAbs : ℝ) ^ (4 * A.natDegree - 5) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast _ (4 * A.natDegree - 5)]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have w083233 : n.natAbs ^ (4 * A.natDegree - 5) ≤ (K A.natDegree H' 3 * w856042 (A.eval n).natAbs) ^ 4 := by
    have w688553 : (n.natAbs : ℝ) ^ (4 * A.natDegree - 5) ≤
        ((K A.natDegree H' 3 : ℝ) * (w856042 (A.eval n).natAbs : ℝ)) ^ 4 := by
      rw [← w265629]
      exact pow_le_pow_left₀ (by positivity) hb 4
    exact_mod_cast w688553
  have w216465 : K A.natDegree H' 3 ≤ ∑ a ∈ Finset.range (e + 1), K a H' 3 :=
    Finset.single_le_sum (f := fun a => K a H' 3) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hS : ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natAbs ≤ (e + 1) * H' :=
    calc _ ≤ ∑ _i ∈ Finset.range (A.natDegree + 1), H' :=
          Finset.sum_le_sum fun i _ => w997247 (w539986 i)
      _ = (A.natDegree + 1) * H' := by simp
      _ ≤ (e + 1) * H' := Nat.mul_le_mul_right _ (by omega)
  have hRb : R.natAbs ≤ w316588 e H' := w997247 w551013
  have hAn := w652519 A hn
  have w137697 : n.natAbs ^ (2 * A.natDegree) * n.natAbs ^ (2 * A.natDegree - 5) ≤
      n.natAbs ^ (2 * A.natDegree) * (((e + 1) * H') ^ 2 * w316588 e H' ^ 4 *
        (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4) :=
    calc _ = n.natAbs ^ (4 * A.natDegree - 5) := by rw [← pow_add]; congr 1; omega
      _ ≤ (K A.natDegree H' 3 * w856042 (A.eval n).natAbs) ^ 4 := w083233
      _ = K A.natDegree H' 3 ^ 4 * (w856042 (A.eval n).natAbs ^ 2) ^ 2 := by ring
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 * ((A.eval n).natAbs * R.natAbs ^ 2) ^ 2 := by
          gcongr
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 *
          ((∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natAbs) * n.natAbs ^ A.natDegree *
            R.natAbs ^ 2) ^ 2 := by gcongr
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 *
          ((e + 1) * H' * n.natAbs ^ A.natDegree * w316588 e H' ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have h2 := Nat.le_of_mul_le_mul_left w137697 (pow_pos (Int.natAbs_pos.mpr hn) _)
  have h3 : n.natAbs ≤ n.natAbs ^ (2 * A.natDegree - 5) := Nat.le_self_pow (by omega) _
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3.trans h2

theorem w295201 {B : ℕ → ℕ → ℕ} (h : w491504 B) : w721004 := by
  intro f hf
  have hH : ∀ i, |f.coeff i| ≤ ((∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j).natAbs : ℕ) : ℤ) := by
    intro i
    rw [← Int.natCast_natAbs, Nat.cast_le]
    by_cases hi : i ≤ f.natDegree
    · exact Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  exact (Set.finite_Icc _ _).subset fun n ⟨w044520, hp⟩ => abs_le.mp (h f hf _ hH n w044520 hp)

private theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a q => q.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a m => by
      induction m with
      | zero => simp
      | succ m ih => simp [pow_succ, ih]

private theorem w801120 : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (f := fun m q => (m + 1) * q)
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)).of_eq fun m => by
      induction m with
      | zero => simp
      | succ m ih => simp [Nat.factorial_succ, ih]

private theorem w988441 {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable₂ fun m H : ℕ => ∑ a ∈ Finset.range m, g a H :=
  (Computable.nat_rec (f := fun p : ℕ × ℕ => p.1) (g := fun _ => 0) (h := fun p q => q.2 + g q.1 p.2)
    Computable.fst (Computable.const 0)
    ((Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst)))).of_eq
    fun p => by
      obtain ⟨m, H⟩ := p
      induction m with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]

theorem w150338 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable₂ (w160819 K) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have w462571 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := w043436.to_comp
  have he : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have he1 : Computable fun p : ℕ × ℕ => p.1 + 1 := Computable.succ.comp he
  have w837062 : Computable fun p : ℕ × ℕ => 2 ^ p.1 * (p.1 + 1) * p.2 :=
    hmul.comp (hmul.comp (w462571.comp (Computable.const 2) he) he1) Computable.snd
  have w032940 : Computable fun p : ℕ × ℕ => 2 * p.1 := hmul.comp (Computable.const 2) he
  have w317718 : Computable fun p : ℕ × ℕ => 2 ^ p.1 * (p.1 + 1) * p.2 + 1 := Computable.succ.comp w837062
  have w135390 : Computable fun p : ℕ × ℕ =>
      (2 * p.1).factorial * (2 ^ p.1 * (p.1 + 1) * p.2 + 1) ^ (2 * p.1 + 1) :=
    hmul.comp (w801120.to_comp.comp w032940) (w462571.comp w317718 (Computable.succ.comp w032940))
  have w358853 : Computable fun p : ℕ × ℕ => w316588 p.1 (2 ^ p.1 * (p.1 + 1) * p.2) := by
    unfold w316588
    exact w135390
  have hsum := w988441 (g := fun a H => K a H 3)
    (hK.comp (Computable.pair Computable.fst (Computable.pair Computable.snd (Computable.const 3))))
  have w216465 : Computable fun p : ℕ × ℕ =>
      ∑ a ∈ Finset.range (p.1 + 1), K a (2 ^ p.1 * (p.1 + 1) * p.2) 3 := hsum.comp he1 w837062
  exact hmul.comp (hmul.comp (w462571.comp (hmul.comp he1 w837062) (Computable.const 2))
    (w462571.comp w358853 (Computable.const 4))) (w462571.comp w216465 (Computable.const 4))

end w387988
