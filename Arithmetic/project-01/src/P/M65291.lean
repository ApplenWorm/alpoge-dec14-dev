module
public import P.M39302

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat TensorProduct

private lemma w887821 {G : ℕ → ℕ} (hG : w767388 G) {x k : ℕ} (hk : k ≤ x + 2) : (x + 2) ^ k ≤ G x :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 x)

private lemma w080500 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  le_trans (by nlinarith) (w887821 hG (x := x) (k := 2) (by omega))

private lemma w472387 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 2 * x ^ 2 ≤ G x ∧ x ^ 3 ≤ G x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h := w887821 hG (x := x) (k := 3) (by omega)
    exact ⟨le_trans (by nlinarith) h, le_trans (Nat.pow_le_pow_left (by omega) 3) h⟩

private lemma w595806 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : x ! ≤ G x :=
  (Nat.factorial_le_pow x).trans <| (Nat.pow_le_pow_left (by omega) x).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega : x ≤ x + 2)).trans (hG.2 x)

theorem w250293 {G G' : ℕ → ℕ} (w633919 : Lift G G') {g s N w757149 rank w341637 N₀ : ℕ} (hgs : g ≤ s)
    (hN : N ∣ (G s)!) (w373821 : w757149 ∣ (G s)!) (hrank : rank ≤ G s) (w365541 : w341637 ≤ G s) (hN₀ : N₀ ∣ N) :
    (g + rank) * (w341637 + 2 + (g - 1)) ≤ G' s ∧
      max (max (w962195 G s N w757149) (max N₀ N)) ((g + rank) * (w341637 + 2 + (g - 1)) + s * s) ≤ G' s := by
  obtain ⟨hG, w832365⟩ := w633919
  have hle : ∀ x, x ≤ G x := fun x => by have := w080500 hG x; omega
  have w571671 : ∀ {m n : ℕ}, m ≤ n → G^[m] s ≤ G^[n] s := fun h =>
    Function.monotone_iterate_of_id_le (fun x => hle x) h s
  have w376869 : G^[8] s ≤ G' s := (w571671 (by norm_num)).trans (w832365 s)
  have w573381 : 2 * G s + 2 ≤ G^[2] s := w080500 hG (G s)
  have hs : s ≤ G s := hle s
  have hW : (g + rank) * (w341637 + 2 + (g - 1)) ≤ G^[2] s * G^[2] s :=
    Nat.mul_le_mul (by omega) (by omega)
  have hss : s * s ≤ G^[2] s * G^[2] s := Nat.mul_le_mul (by omega) (by omega)
  have hWs : (g + rank) * (w341637 + 2 + (g - 1)) + s * s ≤ G^[8] s := by
    have h3 : 2 * G^[2] s ^ 2 ≤ G^[3] s := (w472387 hG (G^[2] s)).1
    calc _ ≤ G^[2] s * G^[2] s + G^[2] s * G^[2] s := Nat.add_le_add hW hss
      _ = 2 * G^[2] s ^ 2 := by ring
      _ ≤ G^[3] s := h3
      _ ≤ G^[8] s := w571671 (by norm_num)
  have hfac : 0 < (G s)! := Nat.factorial_pos _
  have w729679 : N ≤ (G s)! := Nat.le_of_dvd hfac hN
  have w651969 : w757149 ≤ (G s)! := Nat.le_of_dvd hfac w373821
  have w128625 : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h; exact hfac.ne' (zero_dvd_iff.1 hN)
  have w473756 : N₀ ≤ N := Nat.le_of_dvd w128625 hN₀
  have w741467 : (G s)! ≤ G^[7] s := (w595806 hG (G s)).trans (w571671 (by norm_num : 2 ≤ 7))
  have hc : G (2 * G (G (2 * G s ^ 2))) ≤ G^[6] s := by
    have h1 : 2 * G s ^ 2 ≤ G^[2] s := (w472387 hG (G s)).1
    have h2 : G (G (2 * G s ^ 2)) ≤ G^[4] s := hG.1 (hG.1 h1)
    have h5 : 2 * G^[4] s ≤ G^[5] s := le_trans (by omega) (w080500 hG (G^[4] s))
    exact hG.1 ((Nat.mul_le_mul_left 2 h2).trans h5)
  have hcf : (G (2 * G (G (2 * G s ^ 2))))! ≤ G^[7] s := (w595806 hG _).trans (hG.1 hc)
  have w418967 : w962195 G s N w757149 ≤ G^[8] s := by
    have hy : G^[7] s ^ 3 ≤ G^[8] s := (w472387 hG (G^[7] s)).2
    calc w962195 G s N w757149 ≤ G^[7] s * G^[7] s * G^[7] s := by
          unfold w962195
          exact Nat.mul_le_mul (Nat.mul_le_mul (w729679.trans w741467) (w651969.trans w741467)) hcf
      _ = G^[7] s ^ 3 := by ring
      _ ≤ G^[8] s := hy
  have w729031 : (G s)! ≤ G^[8] s := w741467.trans (w571671 (by norm_num))
  refine ⟨(le_trans (Nat.le_add_right _ _) hWs).trans w376869, ?_⟩
  exact (max_le (max_le w418967 (max_le (w473756.trans (w729679.trans w729031)) (w729679.trans w729031))) hWs).trans w376869

end w439130.w611278.w808686
