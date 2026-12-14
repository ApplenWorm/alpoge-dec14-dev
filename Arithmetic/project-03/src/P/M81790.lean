module
public import P.M15122
public import P.M96796
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V.w618655 w387988.w233111 w387988.w897473

private lemma w774411 {G : ℕ → ℕ} (hsum : w367045 G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : w285537 n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H)
    (hm : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|) :
    {p : ℤ × ℤ | w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + 2 * n) := by
  by_contra hlt
  rw [not_le] at hlt
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hm
    exact (hm.trans_le' (by positivity)).false
  obtain ⟨p, hp, w740289⟩ := hsum n hn (2 * n) φ H m _ hsq hH hm0 (fun p hp => hp) hlt
  obtain ⟨w573381, -⟩ := hp
  have hbound := w277665 n φ H hH p.1 p.2
  rw [w573381] at hbound
  have hpos : 0 < |m| := abs_pos.mpr hm0
  have w152520 : (0 : ℤ) ≤ H := by positivity
  have w646646 : 0 ≤ max |p.1| |p.2| := (abs_nonneg _).trans (le_max_left _ _)
  have h1 : |m| * |m| ≤ ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) :=
    mul_le_mul hbound hbound hpos.le (hpos.le.trans hbound)
  have h2 : ((n + 1) * H * max |p.1| |p.2| ^ n) * ((n + 1) * H * max |p.1| |p.2| ^ n) =
      (n + 1) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) := by
    rw [mul_comm 2 n, pow_mul]; ring
  have h3 : (n + 1 : ℤ) ^ 2 * H ^ 2 * max |p.1| |p.2| ^ (2 * n) ≤
      (n + 1) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := by
    gcongr
  have w036682 : |m| ≤ (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc |m| * |m| ≤ (n + 1 : ℤ) ^ 2 * H ^ 2 * (G (n + 2 * n) * H ^ G (n + 2 * n) * |m|) := h1.trans (h2 ▸ h3)
      _ = (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) * |m| := by push_cast; ring
  exact absurd hm (not_lt.mpr w036682)

private lemma w344960 {G : ℕ → ℕ} (hsum : w367045 G) {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]} {H : ℕ}
    {m : ℤ} (hsq : w285537 n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) (hm : m ≠ 0)
    (K : ℕ) (hK : |m| ≤ K) :
    {p : ℤ × ℤ | w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤
      ((G (n + 1) + (2 * (G (n + 1) * H ^ G (n + 1) * K) + 1) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = G (n + 1) * H ^ G (n + 1) * K := ⟨_, rfl⟩
  rw [← hB]
  set S := {p : ℤ × ℤ | w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  set T := {p : ℤ × ℤ | (B : ℤ) < max |p.1| |p.2|}
  have w657095 : (S ∩ T).encard ≤ G (n + 1) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hp, w740289⟩ := hsum n hn 1 φ H m _ hsq hH hm (fun p hp => hp.1) hlt
    rw [pow_one] at w740289
    have hle : (G (n + 1) : ℤ) * H ^ G (n + 1) * |m| ≤ B := by
      rw [hB]
      push_cast
      gcongr
    exact absurd hp.2 (not_lt.mpr (w740289.trans hle))
  have hsub : S \ T ⊆ ((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ ⟨-, hb⟩
    simp only [T, Set.mem_ofPred_eq, not_lt, max_le_iff, abs_le] at hb
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    exact hb
  have hcard : (Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B).card = (2 * B + 1) ^ 2 := by
    have h : (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [Finset.card_product, Int.card_Icc, h, Int.toNat_natCast, sq]
  have hdiff : (S \ T).encard ≤ ((2 * B + 1) ^ 2 : ℕ) := by
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
  rw [← Set.encard_sdiff_add_encard_inter S T, add_comm]
  push_cast at hdiff ⊢
  exact add_le_add w657095 hdiff

private lemma v005872 {G : ℕ → ℕ} (hG : w767388 G) {n b : ℕ} (hn : n ≤ b) :
    2 * n + 2 ≤ G^[2] b ∧ G (n + 1) ≤ G^[2] b ∧ G (n + 2 * n) ≤ G^[3] b ∧
      (n + 1) ^ 2 * G (n + 2 * n) ≤ G^[4] b ∧ G (n + 2 * n) + 2 ≤ G^[4] b := by
  have h0 : n ≤ G^[0] b := hn
  have h2 : 2 ≤ G^[1] b := (Nat.le_add_left 2 b).trans (hG.w188650 b)
  have hn1 : n + 1 ≤ G^[1] b := (Nat.add_le_add_right hn 1).trans (hG.w877084 1 b)
  have h2n : 2 * n ≤ G^[1] b := (by omega : 2 * n ≤ n + n).trans (hG.v707039 h0 h0)
  have w492195 : n + 2 * n ≤ G^[2] b := hG.v707039 (hG.up h0 (by norm_num)) h2n
  have hsq : (n + 1) ^ 2 ≤ G^[2] b := hG.v049081 hn1 h2
  have hN : G (n + 2 * n) ≤ G^[3] b := hG.v073861 w492195
  exact ⟨hG.v707039 h2n h2, hG.v073861 hn1, hN, hG.v904578 (hG.up hsq (by norm_num)) hN,
    hG.v707039 hN (hG.up h2 (by norm_num))⟩

theorem w811664 : w277409 := by
  intro G G' hGG' hsum n hn φ H m hsq hH
  have hG := hGG'.1
  constructor
  ·
    obtain ⟨h2n, hN1, hN, w708310, hN2⟩ := v005872 hG (Nat.le_add_right n H)
    have w954584 : H ≤ G^[0] (n + H) := Nat.le_add_left H n
    have h2 : 2 ≤ G^[1] (n + H) := (Nat.le_add_left 2 _).trans (hG.w188650 _)
    have w940405 : H ^ G (n + 1) ≤ G^[3] (n + H) := hG.v049081 (hG.up w954584 (by norm_num)) hN1
    have hHN : H ^ (G (n + 2 * n) + 2) ≤ G^[5] (n + H) := hG.v049081 (hG.up w954584 (by norm_num)) hN2
    have hK : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G^[6] (n + H) :=
      hG.v904578 (hG.up w708310 (by norm_num)) hHN
    have hA : G (n + 1) * H ^ G (n + 1) ≤ G^[4] (n + H) := hG.v904578 (hG.up hN1 (by norm_num)) w940405
    have hB : G (n + 1) * H ^ G (n + 1) * ((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2)) ≤
        G^[7] (n + H) := hG.v904578 (hG.up hA (by norm_num)) hK
    have h2B := hG.v904578 (hG.up h2 (by norm_num)) hB
    have w734874 := hG.v707039 h2B (hG.up ((by norm_num : 1 ≤ 2).trans h2) (by norm_num))
    have w574739 := hG.v049081 w734874 (hG.up h2 (by norm_num))
    have w446516 := hG.v707039 (hG.up hN1 (by norm_num)) w574739
    rcases eq_or_ne m 0 with rfl | hm0
    · exact (w349209 n φ hsq).trans (by exact_mod_cast hGG'.le h2n (by norm_num))
    by_cases w619423 : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m|
    · exact (w774411 hsum hn hsq hH w619423).trans (by exact_mod_cast hGG'.le hN (by norm_num))
    · rw [not_lt] at w619423
      exact (w344960 hsum hn hsq hH hm0 _ w619423).trans (by exact_mod_cast hGG'.le w446516 (by norm_num))
  ·
    intro w619423
    obtain ⟨-, -, hN, w708310, hN2⟩ := v005872 hG (le_refl n)
    have hle : (n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) ≤ G' n * H ^ G' n := by
      rcases Nat.eq_zero_or_pos H with rfl | w740734
      · simp
      · exact Nat.mul_le_mul (hGG'.le w708310 (by norm_num)) (Nat.pow_le_pow_right w740734 (hGG'.le hN2 (by norm_num)))
    have hlt : (((n + 1) ^ 2 * G (n + 2 * n) * H ^ (G (n + 2 * n) + 2) : ℕ) : ℤ) < |m| :=
      lt_of_le_of_lt (by exact_mod_cast hle) w619423
    exact (w774411 hsum hn hsq hH hlt).trans (by exact_mod_cast hGG'.le hN (by norm_num))

end w387988.Integral
