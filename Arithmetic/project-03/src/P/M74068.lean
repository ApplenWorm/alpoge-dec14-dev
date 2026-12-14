import P.M15024
import P.M21545
import P.M85133

namespace w439130.v447140.v804606
open w439130.E

def w490258 (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ w351061.w719260 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

namespace w363232

theorem w335602 {f : ℕ → ℕ} {m c : ℕ} (h : ∀ i ≤ m, f i ≤ c) :
    ∑ i ∈ Finset.range (m + 1), f i ≤ (m + 1) * c := by
  have := Finset.sum_le_card_nsmul (Finset.range (m + 1)) f c fun i hi =>
    h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  simpa using this

theorem w919894 {a b m n : ℕ} (hab : a ≤ b) (hmn : m ≤ n) (hb : 0 < b) :
    a ^ m ≤ b ^ n :=
  (Nat.pow_le_pow_left hab m).trans (Nat.pow_le_pow_right hb hmn)

theorem w520773 (N : ℕ) : 0 < N ^ N := by
  rcases N.eq_zero_or_pos with rfl | h
  · simp
  · exact pow_pos h N

theorem w017856 {N' N : ℕ} (h : N' ≤ N) : N' ^ N' ≤ N ^ N := by
  rcases N'.eq_zero_or_pos with rfl | h'
  · rw [pow_zero]
    exact Nat.succ_le_of_lt (w520773 N)
  · exact w919894 h h (h'.trans_le h)

theorem w084057 {n e d n' e' d' : ℕ} (hn : n ≤ n') (he : e ≤ e') (hd : d ≤ d') :
    w425891 n e d ≤ w425891 n' e' d' := by
  unfold w425891
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (w980052.w834081 4 (by omega)))

theorem w877401 {N' N : ℕ} (h : N' ≤ N) : w558593 N' ≤ w558593 N := by
  unfold w558593 w026530
  exact Nat.factorial_le (w919894 (Nat.mul_le_mul_left 2 (Nat.factorial_le h))
    (Nat.add_le_add_right (Nat.factorial_le h) 1) (Nat.mul_pos two_pos (Nat.factorial_pos N)))

theorem w248861 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    w620534 N' M ≤ w620534 N M := by
  unfold w620534
  exact Nat.mul_le_mul (Nat.factorial_le h) (w919894
    (Nat.mul_le_mul (w017856 h) (Nat.pow_le_pow_right (Nat.succ_pos M) h)) h
    (Nat.mul_pos (w520773 N) (pow_pos (Nat.succ_pos M) N)))

theorem w833181 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    w014511 N' M ≤ w014511 N M := by
  unfold w014511 w103718
  have hL := w877401 h
  have w262360 : 0 < 2 * w558593 N := Nat.mul_pos two_pos (Nat.factorial_pos _)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h 2)
    (Nat.pow_le_pow_right (Nat.succ_pos M) hL))
    (w919894 (Nat.mul_le_mul_left 2 hL) h w262360)) (w248861 M h)

theorem w867032 {N' N : ℕ} (h : N' ≤ N) :
    w650601 w425891 N' ≤ (N + 1) * ((N.factorial + 1) * w425891 N N N.factorial) := by
  unfold w650601
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), w425891 n N' d
      ≤ (N' + 1) * ((N'.factorial + 1) * w425891 N N N.factorial) :=
        w335602 fun n hn => w335602 fun d hd =>
          w084057 (hn.trans h) h (hd.trans hF)
    _ ≤ (N + 1) * ((N.factorial + 1) * w425891 N N N.factorial) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem w023039 {N' N : ℕ} (h : N' ≤ N) :
    w939136 w645293 N' ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) := by
  unfold w939136
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), w645293 n d
      ≤ (N' + 1) * ((N'.factorial + 1) * (2 * N.factorial ^ 3)) :=
        w335602 fun n _ => w335602 fun d hd =>
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hd.trans hF) 3)
    _ ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem w954646 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    w822122 w425891 w645293 N' M ≤
      (N + 1) * ((N.factorial + 1) * w425891 N N N.factorial) *
        (1 + w558593 N * (M + 1) + N * w014511 N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        w014511 N M + 1 := by
  unfold w822122
  have h1 := w867032 h
  have h2 := w023039 h
  have h3 := w877401 h
  have h4 := w833181 M h
  gcongr

theorem w425465 (N M : ℕ) :
    w692589 w425891 w645293 N M ≤ w490258 N M := by
  have hs : w315025 w425891 w645293 N M ≤
      (N + 1) * (w558593 N * ((N + 1) * ((N.factorial + 1) * w425891 N N N.factorial) *
        (1 + w558593 N * (M + 1) + N * w014511 N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        w014511 N M + 1 + 1)) + N := by
    unfold w315025
    exact Nat.add_le_add_right (w335602 fun N' hN' =>
      Nat.mul_le_mul (w877401 hN') (Nat.add_le_add_right (w954646 M hN') 1)) N
  unfold w692589
  exact Nat.add_le_add_right hs _

end w363232

theorem w433524 : w859300 w490258 := fun N M c u0 hc hu hz => by
  obtain ⟨k, hk, h⟩ := w129356 w425891 w645293 w464577 w555761
    N M c u0 hc hu hz
  exact ⟨k, hk.trans (w363232.w425465 N M), h⟩

end w439130.v447140.v804606
