import P.M30886

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492
  w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w439130.V.v801307 (specialize w807485 v810589 v834387)
open w439130.V.w618655 (v992012 w332159)
open w351061 (ht)
open Fintype (card)

def w172847 (n g : ℕ) : ℕ := (n + 3) * g
def w047747 (n g : ℕ) : ℕ := v538031 0 1 (w172847 n g) + 4 * g
def w887313 (g : ℕ) : ℕ := v538031 0 1 g * (g * g + g + 1)
def w995836 (n g : ℕ) : ℕ := w887313 g + w172847 n g
def w083641 (y : ℕ) : ℕ := 5 * y + 1
def w808090 (n y g : ℕ) : ℕ := (w047747 n g + 2) ^ 20 + 4 * v538031 0 1
    (w995836 n g) + 4 + w083641 y +
  g * v538031 0 1 (w172847 n g) + 2 * w047747 n g + g * g + 2 * g + 2

private theorem w170796 (w727006 : w575420) (b : ℕ) : v538031 0 1 b ≤ (b + 2) ^ 11 ^ 18 := by
  have h := (w727006 0).2.1 9 b
  rw [zero_add, zero_add, show (2 : ℕ) * 9 = 18 from rfl] at h
  change (w522146 0)^[9 ^ 1] b ≤ _
  rw [pow_one]
  exact h

private theorem w342787 {L : ℕ → ℕ} {c : ℕ} (hL : ∀ b, L b ≤ (b + 2) ^ c) (hc : 1 ≤ c)
    {n y g : ℕ}
    (hny : n ≤ y) (hyg : y ≤ g) (hg : 1 ≤ g) :
    (L ((n + 3) * g) + 4 * g + 2) ^ 20 + 4 * L (L g * (g * g + g + 1) + (n + 3) * g) + 4 +
        (5 * y + 1) +
      g * L ((n + 3) * g) + 2 * (L ((n + 3) * g) + 4 * g) + g * g + 2 * g + 2 + 2 ≤
      (g + 2) ^ ((c + 3) * c + 40 * c + 43) := by
  obtain ⟨d, hd⟩ : ∃ d, d = (c + 3) * c := ⟨_, rfl⟩
  have hdc : c ≤ d := by rw [hd]; exact Nat.le_mul_of_pos_left c (by omega)
  have mono : ∀ {i j : ℕ}, i ≤ j → (g + 2) ^ i ≤ (g + 2) ^ j :=
      fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨s, hs⟩ : ∃ s, s = (n + 3) * g := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = L g * (g * g + g + 1) := ⟨_, rfl⟩
  rw [← hs, ← hh]
  have w317217 : s + 2 ≤ (g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g (show n + 3 ≤ g + 3 by omega)
    have e : (g + 2) ^ 2 = (g + 3) * g + g + 4 := by ring
    rw [hs, e]
    omega
  have w965043 : L s ≤ (g + 2) ^ (2 * c) :=
    calc L s ≤ (s + 2) ^ c := hL _
      _ ≤ ((g + 2) ^ 2) ^ c := Nat.pow_le_pow_left w317217 c
      _ = (g + 2) ^ (2 * c) := (pow_mul _ _ _).symm
  obtain ⟨X, hX⟩ : ∃ X, X = (g + 2) ^ (2 * c) := ⟨_, rfl⟩
  have hsq : (g + 2) ^ 2 ≤ X := by
    rw [hX]
    exact mono (by omega)
  have w407392 : L s + 4 * g + 2 ≤ (g + 2) ^ (2 * c + 1) := by
    rw [pow_succ, ← hX]
    rw [← hX] at w965043
    have e : X * (g + 2) = X * g + 2 * X := by ring
    have e2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    rw [e]
    omega
  have w244452 : h ≤ (g + 2) ^ (c + 2) := by
    rw [pow_add, hh]
    have e : (g + 2) ^ 2 = g * g + g + 1 + (3 * g + 3) := by ring
    exact Nat.mul_le_mul (hL g) (by rw [e]; exact Nat.le_add_right _ _)
  have w309768 : h + s + 2 ≤ (g + 2) ^ (c + 3) := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (c + 2) := mono (by omega)
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (g + 2) ^ (c + 2) := ⟨_, rfl⟩
    rw [← hY] at h1 w244452
    have e : Y * (g + 2) = Y * g + 2 * Y := by ring
    rw [pow_succ, ← hY, e]
    omega
  have w619364 : L (h + s) ≤ (g + 2) ^ d :=
    calc L (h + s) ≤ (h + s + 2) ^ c := hL _
      _ ≤ ((g + 2) ^ (c + 3)) ^ c := Nat.pow_le_pow_left w309768 c
      _ = (g + 2) ^ d := by rw [hd, pow_mul]
  obtain ⟨M, hM⟩ : ∃ M, M = (g + 2) ^ (d + 40 * c + 40) := ⟨_, rfl⟩
  have a1 : (L s + 4 * g + 2) ^ 20 ≤ M := by
    have h1 := Nat.pow_le_pow_left w407392 20
    rw [← pow_mul] at h1
    refine h1.trans ?_
    rw [hM]
    exact mono (by omega)
  have a2 : L (h + s) ≤ M := by
    refine w619364.trans ?_
    rw [hM]
    exact mono (by omega)
  have a3 : (g + 2) ^ (2 * c + 1) ≤ M := by
    rw [hM]
    exact mono (by omega)
  have w560602 : g * L s ≤ M := by
    refine le_trans ?_ a3
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul w965043 (by omega)
  have w531508 : g * g + 7 * g + 9 ≤ 4 * M := by
    have : (g + 2) ^ 2 ≤ M := by
      rw [hM]
      exact mono (by omega)
    have e : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    omega
  have w570746 : 12 ≤ (g + 2) ^ 3 := by
    have := Nat.pow_le_pow_left (show 3 ≤ g + 2 by omega) 3
    omega
  calc (L s + 4 * g + 2) ^ 20 + 4 * L (h + s) + 4 + (5 * y + 1) + g * L s + 2 *
        (L s + 4 * g) + g * g + 2 * g + 2
        + 2 ≤ 12 * M := by omega
    _ ≤ (g + 2) ^ 3 * M := Nat.mul_le_mul_right M w570746
    _ = (g + 2) ^ ((c + 3) * c + 40 * c + 43) := by
      rw [hM, ← pow_add, ← hd]
      congr 1
      omega

private theorem w988879 {c : ℕ} (hc : c ≤ 10 ^ 19) {y : ℕ} (hy : 1 ≤ y) :
    (c + 3) * c + 40 * c + 43 + 1 ≤ (y + 2) ^ 100 :=
  calc (c + 3) * c + 40 * c + 43 + 1 ≤ (10 ^ 19 + 3) * 10 ^ 19 + 40 * 10 ^ 19 + 44 := by
        have := Nat.mul_le_mul (show c + 3 ≤ 10 ^ 19 + 3 by omega) hc
        omega
    _ ≤ 3 ^ 100 := by norm_num
    _ ≤ (y + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100

private theorem w719290 {S G E B T : ℕ} (hS : S ≤ G ^ E) (hG : 3 ≤ G) (hB : 1 ≤ B)
    (hT : (E + 1) * B ≤ T) : 3 * S ^ B ≤ G ^ T :=
  calc 3 * S ^ B ≤ G * (G ^ E) ^ B := Nat.mul_le_mul hG (Nat.pow_le_pow_left hS B)
    _ = G ^ (E * B + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    _ ≤ G ^ T := Nat.pow_le_pow_right (by omega) (by rw [add_mul, one_mul] at hT; omega)

theorem w191327 (w727006 : w575420) {n y g : ℕ} (hn : 0 < n) (hny : n ≤ y) (hyg : y ≤ g) :
    (w083641 y + 2) ^ (2 * 10 ^ 19) ≤ (y + 2) ^ 10 ^ 20 ∧
      3 * ((w808090 n y g : ℝ) + 2) ^ ((w083641 y + 2) ^ (2 * 10 ^ 19)) ≤
          ((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20) := by
  have hy : 1 ≤ y := by omega
  have hpos : 0 < y + 2 := by omega
  have hB : (w083641 y + 2) ^ (2 * 10 ^ 19) ≤ (y + 2) ^ (6 * 10 ^ 19) :=
    calc (w083641 y + 2) ^ (2 * 10 ^ 19) ≤ ((y + 2) ^ 3) ^ (2 * 10 ^ 19) :=
          Nat.pow_le_pow_left (by
            have h3 := Nat.mul_le_mul (show 3 ≤ y + 2 by omega) (show 3 ≤ y + 2 by omega)
            rw [pow_succ, pow_two]
            unfold w083641
            nlinarith) _
      _ = (y + 2) ^ (6 * 10 ^ 19) := by rw [← pow_mul, show 3 * (2 * 10 ^ 19) =
                                          6 * 10 ^ 19 by norm_num]
  refine ⟨hB.trans (Nat.pow_le_pow_right hpos (by norm_num)), ?_⟩
  have hS : w808090 n y g + 2 ≤ _ :=
    w342787 (w170796 w727006) (Nat.one_le_pow _ _ (by norm_num)) hny hyg (by omega)
  have hE := w988879 (c := 11 ^ 18) (by norm_num) hy
  have hB1 : 1 ≤ (w083641 y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  generalize (w083641 y + 2) ^ (2 * 10 ^ 19) = B at hB hB1 ⊢
  have hT : ((11 ^ 18 + 3) * 11 ^ 18 + 40 * 11 ^ 18 + 43 + 1) * B ≤ (y + 2) ^ 10 ^ 20 :=
    calc ((11 ^ 18 + 3) * 11 ^ 18 + 40 * 11 ^ 18 + 43 + 1) * B ≤
          (y + 2) ^ 100 * (y + 2) ^ (6 * 10 ^ 19) :=
          Nat.mul_le_mul hE hB
      _ = (y + 2) ^ (100 + 6 * 10 ^ 19) := (pow_add _ _ _).symm
      _ ≤ (y + 2) ^ 10 ^ 20 := Nat.pow_le_pow_right hpos (by norm_num)
  generalize (y + 2) ^ 10 ^ 20 = T at hT ⊢
  have h := w719290 hS (by omega : 3 ≤ g + 2) hB1 hT
  exact_mod_cast h

end w439130.w078010
