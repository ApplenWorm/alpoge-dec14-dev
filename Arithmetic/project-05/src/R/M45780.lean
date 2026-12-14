import Mathlib
import R.M70167
import R.M10864

namespace w947660

theorem w621989 (m : ℕ) (c c' : ℕ → ℕ) (h : ∀ j, c' j ≤ c j) :
    w129238 m (fun j => c j - c' j) = w129238 m c - w129238 m c' := by
  have h2 : (fun j => (c j - c' j) + c' j) = c := funext fun j => Nat.sub_add_cancel (h j)
  have key : w129238 m (fun j => c j - c' j) + w129238 m c' = w129238 m c := by
    rw [← w007259 m (fun j => c j - c' j) c', h2]
  omega

private theorem w130025 (m j q : ℕ) (hj : j ∈ Finset.range m) :
    w129238 m (fun i => if i = j then q else 0) = (m - j) * q := by
  simp only [w831826]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hcon
    exact absurd hj hcon

theorem w641665 (m L r : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (c : ℕ → ℕ)
    (hc : r * L + (m - 1) * L ≤ w129238 m c) :
    ∃ c' : ℕ → ℕ, (∀ j, c' j ≤ c j) ∧ w129238 m c' = r * L := by
  induction r generalizing c with
  | zero =>
      refine ⟨fun _ => 0, fun i => Nat.zero_le _, ?_⟩
      simp [w831826]
  | succ r ih =>
      have w546108 : 0 < w129238 m c :=
        lt_of_lt_of_le (mul_pos (Nat.succ_pos r) hL) (le_trans (Nat.le_add_right _ _) hc)
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0] at w546108
          simp [w831826] at w546108
        · exact h0
      have w242314 : ∀ a b : ℕ, a < b → a ≤ b - 1 := by
        intro a b h
        omega
      have hex : ∃ j ∈ Finset.range m, L ≤ (m - j) * c j := by
        by_contra hcon
        push Not at hcon
        have h1 : w129238 m c ≤ ∑ _x ∈ Finset.range m, (L - 1) := by
          rw [w831826]
          refine Finset.sum_le_sum ?_
          intro i hi
          exact w242314 _ _ (hcon i hi)
        have h2 : ∑ _x ∈ Finset.range m, (L - 1) = m * (L - 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [h2] at h1
        have hA : m * (L - 1) + m = m * L := by
          have h' : L - 1 + 1 = L := Nat.sub_add_cancel hL
          calc m * (L - 1) + m = m * (L - 1 + 1) := by ring
            _ = m * L := by rw [h']
        have hB : (m - 1) * L + L = m * L := by
          have h' : m - 1 + 1 = m := Nat.sub_add_cancel hm
          calc (m - 1) * L + L = (m - 1 + 1) * L := by ring
            _ = m * L := by rw [h']
        have hC : L ≤ (r + 1) * L := by
          calc L = 1 * L := (one_mul L).symm
            _ ≤ (r + 1) * L := Nat.mul_le_mul (by omega) (le_refl L)
        have key : ∀ X Y Z W mm w169090 : ℕ,
            X + Y ≤ Z → Z + mm = W → Y + w169090 = W → w169090 ≤ X → 1 ≤ mm → False := by
          intro X Y Z W mm w169090 w456038 w475049 w303567 w824431 w353047
          omega
        exact key ((r + 1) * L) ((m - 1) * L) (m * (L - 1)) (m * L) m L
          (le_trans hc h1) hA hB hC hm
      obtain ⟨j, w702251, w005394⟩ := hex
      have hjm : j < m := Finset.mem_range.mp w702251
      have hw0 : 0 < m - j := Nat.sub_pos_of_lt hjm
      have hw1 : 1 ≤ m - j := hw0
      obtain ⟨q, hq⟩ := hdvd (m - j) hw1 (Nat.sub_le m j)
      have hqc : q ≤ c j := by
        refine Nat.le_of_mul_le_mul_left ?_ hw0
        rw [← hq]
        exact w005394
      have w324163 : ∀ i, (if i = j then q else 0) ≤ c i := by
        intro i
        by_cases hij : i = j
        · rw [if_pos hij, hij]
          exact hqc
        · rw [if_neg hij]
          exact Nat.zero_le _
      have hu : w129238 m (fun i => if i = j then q else 0) = L := by
        rw [w130025 m j q w702251]
        exact hq.symm
      have hd : w129238 m (fun i => c i - (if i = j then q else 0)) = w129238 m c - L := by
        have h := w621989 m c (fun i => if i = j then q else 0) w324163
        rw [hu] at h
        exact h
      have w009678 : r * L + L + (m - 1) * L ≤ w129238 m c := by
        calc r * L + L + (m - 1) * L = (r + 1) * L + (m - 1) * L := by ring
          _ ≤ w129238 m c := hc
      have hc' : r * L + (m - 1) * L
          ≤ w129238 m (fun i => c i - (if i = j then q else 0)) := by
        rw [hd]
        have w004267 : ∀ A B C W : ℕ, A + C + B ≤ W → A + B ≤ W - C := by
          intro A B C W h
          omega
        exact w004267 _ _ _ _ w009678
      obtain ⟨e, he1, w441559⟩ := ih (fun i => c i - (if i = j then q else 0)) hc'
      refine ⟨fun i => e i + (if i = j then q else 0), ?_, ?_⟩
      · intro i
        have h1 : e i ≤ c i - (if i = j then q else 0) := he1 i
        have h2 : (if i = j then q else 0) ≤ c i := w324163 i
        show e i + (if i = j then q else 0) ≤ c i
        by_cases hij : i = j
        · rw [if_pos hij] at h1 h2 ⊢
          omega
        · rw [if_neg hij] at h1 h2 ⊢
          omega
      · have hsplit : w129238 m (fun i => e i + (if i = j then q else 0))
            = w129238 m e + w129238 m (fun i => if i = j then q else 0) :=
          w007259 m e (fun i => if i = j then q else 0)
        rw [hsplit, w441559, hu]
        ring

section Balanced

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

theorem w813845 (J : Ideal S) (m a n : ℕ) :
    w029786 k J m a ^ n ≤ w029786 k J m (n * a) := by
  induction n with
  | zero => simp [w714373]
  | succ n ih =>
      calc w029786 k J m a ^ (n + 1)
          = w029786 k J m a ^ n * w029786 k J m a := pow_succ _ _
        _ ≤ w029786 k J m (n * a) * w029786 k J m a := Ideal.mul_mono ih le_rfl
        _ ≤ w029786 k J m (n * a + a) := w580601 k J m _ _
        _ = w029786 k J m ((n + 1) * a) := by
            rw [(by ring : n * a + a = (n + 1) * a)]

theorem w458896 (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r t : ℕ) (ht : (m - 1) * L ≤ t) :
    w029786 k J m (r * L) * w029786 k J m t = w029786 k J m (r * L + t) := by
  refine le_antisymm (w580601 k J m _ _) ?_
  rw [w566061]
  intro c hc
  have w009678 : r * L + (m - 1) * L ≤ w129238 m c :=
    le_trans (Nat.add_le_add_left ht (r * L)) hc
  obtain ⟨c', w748760, w036250⟩ := w641665 m L r hL hdvd c w009678
  have h2 : (fun j => c' j + (c j - c' j)) = c := funext fun j => Nat.add_sub_cancel' (w748760 j)
  have hsplit : w972769 k J m c' * w972769 k J m (fun j => c j - c' j)
      = w972769 k J m c := by
    rw [w333343 k J m c' (fun j => c j - c' j), h2]
  rw [← hsplit]
  refine Ideal.mul_mono ?_ ?_
  · exact w234303 k J m (r * L) c' (le_of_eq w036250.symm)
  · refine w234303 k J m t _ ?_
    rw [w621989 m c c' w748760, w036250]
    have w004267 : ∀ A B W : ℕ, A + B ≤ W → B ≤ W - A := by
      intro A B W h
      omega
    exact w004267 (r * L) t (w129238 m c) hc

theorem w364363 (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r : ℕ) (hr : m - 1 ≤ r) (j : ℕ) (hj : 1 ≤ j) :
    w029786 k J m (r * L) ^ j = w029786 k J m (j * (r * L)) := by
  induction j with
  | zero => exact absurd hj (by omega)
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp
      · have hn1 : 1 ≤ n := hn
        have ihn := ih hn1
        have hmt : (m - 1) * L ≤ n * (r * L) := by
          calc (m - 1) * L ≤ r * L := Nat.mul_le_mul hr (le_refl L)
            _ = 1 * (r * L) := (one_mul _).symm
            _ ≤ n * (r * L) := Nat.mul_le_mul hn1 (le_refl (r * L))
        calc w029786 k J m (r * L) ^ (n + 1)
            = w029786 k J m (r * L) ^ n * w029786 k J m (r * L) := pow_succ _ _
          _ = w029786 k J m (n * (r * L)) * w029786 k J m (r * L) := by rw [ihn]
          _ = w029786 k J m (r * L) * w029786 k J m (n * (r * L)) := mul_comm _ _
          _ = w029786 k J m (r * L + n * (r * L)) :=
              w458896 k J m L hL hdvd r (n * (r * L)) hmt
          _ = w029786 k J m ((n + 1) * (r * L)) := by
              rw [(by ring : r * L + n * (r * L) = (n + 1) * (r * L))]

theorem w633768 (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r : ℕ) (hr : m - 1 ≤ r) (i : ℕ) (hi : i < r * L) :
    w307510 k i (w029786 k J m (r * L)) ^ (r * L) ≤
      w029786 k J m (r * L) ^ (r * L - i) := by
  have hi' : 1 ≤ r * L - i := Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hi)
  calc w307510 k i (w029786 k J m (r * L)) ^ (r * L)
      ≤ w029786 k J m (r * L - i) ^ (r * L) :=
        Ideal.pow_right_mono (w939964 k J m (r * L) i) (r * L)
    _ ≤ w029786 k J m (r * L * (r * L - i)) := w813845 k J m (r * L - i) (r * L)
    _ = w029786 k J m ((r * L - i) * (r * L)) := by
        rw [Nat.mul_comm (r * L) (r * L - i)]
    _ = w029786 k J m (r * L) ^ (r * L - i) :=
        (w364363 k J m L hL hdvd r hr (r * L - i) hi').symm

end Balanced

end w947660
