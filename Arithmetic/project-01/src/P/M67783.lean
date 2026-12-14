import P.M43609

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v798222

theorem w735578 (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have w004599 : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have w420040 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have w122819 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have w696009 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 + (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans w696009 (Nat.le_mul_of_pos_right _ w420040)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ w122819) w004599
    _ = (s * h) ^ 10 := by ring

end v798222

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : v999155 p α β κ)

theorem w376469 : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.w698356]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem w336519 : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.w376469
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.w724485

theorem w853265 :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.w698356]
  exact v798222.w735578 D.N D.n D.k D.t D.H D.len

theorem w295890 {a : ℕ} (ha : a < D.len) :
    D.w810337 (a + 1) + D.v225305 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.w810337 a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) = (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold w810337
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.v225305 * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem w825157 {a : ℕ} (ha : a ≤ D.len) :
    D.w810337 a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.w184295 := by
  have hk : (D.N + 1) * D.k ≤ D.v225305 := by unfold v225305; nlinarith
  unfold w810337 w184295
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.v225305 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.v225305 * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.v225305 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.v225305 * (D.H + 2) ^ D.len +
          D.v225305 * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.v225305 ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.v225305 * (D.H + 2) ^ (D.len + 1) + D.v225305 * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.v225305 * (D.H + 2) ^ (2 * D.len) + D.v225305 * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.v225305 * (D.H + 2) ^ (2 * D.len) := by ring

theorem w654737 : (D.H + 2) ^ D.len * D.k ≤ D.w810337 D.len := by
  have hk : D.k ≤ D.v225305 := by unfold v225305; nlinarith
  unfold w810337
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.v225305]
  exact Nat.mul_le_mul_left _ hk

theorem w810913 {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.v225305 ≤ D.w184295 := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold w184295
  calc (D.H + 2) ^ (a + 1) * D.v225305 ≤ (D.H + 2) ^ (2 * D.len) * D.v225305 := Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.v225305) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.v225305 * (D.H + 2) ^ (2 * D.len) := by ring

end v999155
end w439130.w078010.w044297
