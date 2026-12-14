module
public import P.M88261

@[expose] public section

noncomputable section
namespace w387988.w430892.w687076
open MvPolynomial w316152

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V]
  (c : w725540 law V)

variable {c}

private theorem w927112 {α β : V → V} {D : ℕ} (hα : w550705 c α D)
    (hβ : w550705 c β D) :
    w550705 c (fun v => α v - β v) ((w874027 law + 2) * D) := by
  simpa using hα.v121055 hβ

private theorem w115552 {P : V → V} {d : ℕ} (hP : w550705 c P d) :
    w550705 c (fun _ => 0) ((w874027 law + 2) * d) := by
  simpa using w927112 hP hP

private theorem w980952 {P : V → V} {d : ℕ} (hP : w550705 c P d) :
    ∀ t m : ℕ, m < 2 ^ t →
      w550705 c (fun v => m • P v) ((w874027 law + 2) ^ (4 * t + 1) * d) := by
  set E := w874027 law + 2
  have w400209 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using w115552 hP
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have w143579 : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have w129952 : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right w400209 (show 1 ≤ 4 * t + 1 by omega))
    have w120795 : A ≤ E * A := Nat.le_mul_of_pos_left A w400209
    have w462571 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have w512847 := (w115552 hP).mono w129952
    have hneg : w550705 c (fun v => -(k • P v)) (E * A) := by
      simpa using w927112 w512847 hK
    have heven : w550705 c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := w927112 (hK.mono w120795) hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have w777271 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w400209 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [w462571]; exact heven.mono w777271
    · have w090764 : w550705 c (fun v => -P v) (E * A) := by
        simpa using w927112 w512847 (hP.mono w143579)
      have h := w927112 heven (w090764.mono (Nat.le_mul_of_pos_left _ w400209))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, w462571]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w400209 (by norm_num))

private theorem w979565 {P : V → V} {d : ℕ} (hP : w550705 c P d) {s : ℕ}
    {a : ℤ} (ha : |a| < 2 ^ s) :
    w550705 c (fun v => a • P v) ((w874027 law + 2) ^ (4 * s + 2) * d) := by
  have w400209 : 0 < w874027 law + 2 := by omega
  have w462571 : (w874027 law + 2) ^ (4 * s + 2) * d =
      (w874027 law + 2) * ((w874027 law + 2) ^ (4 * s + 1) * d) := by
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := w980952 hP s m hm
    simp only [natCast_zsmul]
    rw [w462571]
    exact h.mono (Nat.le_mul_of_pos_left _ w400209)
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := w980952 hP s m hm
    have w512847 := (w115552 hP).mono (Nat.mul_le_mul_right d
      (show w874027 law + 2 ≤ (w874027 law + 2) ^ (4 * s + 1) by
        simpa using Nat.pow_le_pow_right w400209 (show 1 ≤ 4 * s + 1 by omega)))
    rw [w462571]
    simpa using w927112 w512847 h

private theorem w496011 {f : ℕ → V → V} {D : ℕ} :
    ∀ n, (∀ i ≤ n, w550705 c (f i) D) →
      w550705 c (fun v => ∑ i ∈ Finset.range (n + 1), f i v)
        ((w874027 law + 2) ^ (3 * n) * D) := by
  set E := w874027 law + 2
  have w400209 : 0 < E := by omega
  intro n
  induction n with
  | zero => intro hf; simpa using hf 0 le_rfl
  | succ n ih =>
    intro hf
    have hS := ih fun i hi => hf i (by omega)
    have w512847 := w115552 (hf 0 (by omega))
    have hneg : w550705 c (fun v => -f (n + 1) v) (E * (E * D)) := by
      simpa using
        w927112 w512847 ((hf (n + 1) le_rfl).mono (Nat.le_mul_of_pos_left D w400209))
    have hB1 : E ^ (3 * n) * D ≤ E ^ (3 * n + 2) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right w400209 (by omega))
    have w347809 : E * (E * D) ≤ E ^ (3 * n + 2) * D := by
      calc E * (E * D) = E ^ 2 * D := by ring
        _ ≤ E ^ (3 * n + 2) * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right w400209 (by omega))
    have h := w927112 (hS.mono hB1) (hneg.mono w347809)
    have hf' : (fun v => ∑ i ∈ Finset.range (n + 1 + 1), f i v) =
        fun v => ∑ i ∈ Finset.range (n + 1), f i v - -f (n + 1) v := by
      funext v; rw [Finset.sum_range_succ, sub_neg_eq_add]
    rw [hf']
    refine h.mono (le_of_eq ?_)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, pow_succ]
    ring

variable (c)

theorem w559048 {q : ℕ} (hq : 1 ≤ q) (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (K s : ℕ) (φ : Polynomial ℤ)
    (hK : φ.natDegree ≤ K)
    (w639332 : ∀ i, |φ.coeff i| < 2 ^ s) :
    w550705 c ⇑(Polynomial.aeval π φ)
      ((w874027 law + 2) ^ (3 * K + 2) * q ^ K * ((w874027 law + 2) ^ 4) ^ s) := by
  have hQ : 0 < q := hq
  have w220495 : ∀ i ≤ K, w550705 c (fun v => φ.coeff i • (π ^ i) v)
      ((w874027 law + 2) ^ (4 * s + 2) * q ^ K) := fun i hi =>
    w979565 ((w298123 c π hπ i).mono (Nat.pow_le_pow_right hQ hi))
      (w639332 i)
  have hsum := w496011 (f := fun i v => φ.coeff i • (π ^ i) v) K w220495
  have w990265 : ⇑(Polynomial.aeval π φ) =
      fun v => ∑ i ∈ Finset.range (K + 1), φ.coeff i • (π ^ i) v := by
    funext v
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hK)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [w990265]
  refine hsum.mono (le_of_eq ?_)
  generalize w874027 law + 2 = E
  rw [← pow_mul]
  ring

end w387988.w430892.w687076
