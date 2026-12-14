module

public import P.M77324

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset

private theorem w032750 (f : ℤ[X]) (hf : f ≠ 0) (s : Finset ℤ) (l J : ℕ)
    [DecidablePred fun m : ℤ => ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0] :
    #{m ∈ s | ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0} ≤ f.natDegree * J := by
  classical
  calc _ ≤ #((f.roots.toFinset ×ˢ range J).image
          (fun x : ℤ × ℕ => x.1 - ((x.2 * l : ℕ) : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨-, i, hi, h0⟩ := mem_filter.mp hm
        rw [mem_image]
        refine ⟨(m + ((i * l : ℕ) : ℤ), i), ?_, by simp⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨by simpa using h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ f.natDegree * J :=
        Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' f))

private theorem w570011 {s L J j l d b : ℕ}
    (w513829 : J = 12 * (j + 1) * (b + 1)) (hL : 12 * (b + 1) * (j * l + d * J) ≤ L)
    (hs : J * s ≤ j * (L + J * l) + J * (d * J)) : 6 * (b + 1) * s ≤ L := by
  have w632629 : 0 < J := by rw [w513829]; positivity
  have h2 : J * (12 * (b + 1) * s) ≤ J * (2 * L) := by
    calc J * (12 * (b + 1) * s) = 12 * (b + 1) * (J * s) := by ring
      _ ≤ 12 * (b + 1) * (j * (L + J * l) + J * (d * J)) := Nat.mul_le_mul_left _ hs
      _ = 12 * (b + 1) * j * L + J * (12 * (b + 1) * (j * l + d * J)) := by ring
      _ ≤ 12 * (b + 1) * j * L + J * L := Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _
      _ ≤ J * (2 * L) := by
          have : 12 * (b + 1) * j * L ≤ J * L := by
            rw [w513829]
            exact Nat.mul_le_mul_right _ (by nlinarith)
          linarith
  have h3 := Nat.le_of_mul_le_mul_left h2 w632629
  linarith

private theorem w928970 {m : ℤ} {N L w226225 : ℕ} (w055339 : w226225 ≤ N) (w854536 : L ≤ N)
    (hN : 1 ≤ N) (hm1 : (N : ℤ) - (w226225 : ℤ) < m) (w304552 : m ≤ (N : ℤ) + L) :
    (|(m : ℝ)| + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
  have w203374 : (w226225 : ℤ) ≤ N := by exact_mod_cast w055339
  have w200906 : (L : ℤ) ≤ N := by exact_mod_cast w854536
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
  have hm : (m : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : m ≤ 2 * (N : ℤ))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [abs_of_nonneg hm0]
  nlinarith

private theorem w093339 {L N z C a : ℕ} (hz : 0 < z) (hL : 1 ≤ L)
    (w188591 : N ≤ L ^ (a + 1)) (w415848 : 9 * C * z ^ (4 * a + 5) < N)
    (h : ((L : ℝ) / z) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2)) : False := by
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have h1 : (L : ℝ) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2) * (z : ℝ) ^ (4 * a + 5) := by
    have := mul_le_mul_of_nonneg_right h (pow_nonneg hzr.le (4 * a + 5))
    rwa [← mul_pow, div_mul_cancel₀ _ hzr.ne'] at this
  have h2 : L ^ (4 * a + 5) ≤ C * (9 * N ^ 2) * z ^ (4 * a + 5) := by exact_mod_cast h1
  have h3 : N ^ 4 ≤ L ^ (4 * a + 5) :=
    calc N ^ 4 ≤ (L ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left w188591 4
      _ = L ^ (4 * a + 4) := by rw [← pow_mul]; ring_nf
      _ ≤ L ^ (4 * a + 5) := Nat.pow_le_pow_right hL (by omega)
  have hN1 : 1 ≤ N := by omega
  have h4 : 9 * C * z ^ (4 * a + 5) * N ^ 2 < N * N ^ 2 :=
    Nat.mul_lt_mul_of_pos_right w415848 (by positivity)
  have h5 : N * N ^ 2 ≤ N ^ 4 := by
    calc N * N ^ 2 = N ^ 3 := by ring
      _ ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
  have w911673 : C * (9 * N ^ 2) * z ^ (4 * a + 5) = 9 * C * z ^ (4 * a + 5) * N ^ 2 := by ring
  omega

open scoped Classical in
theorem w496390 : w006311 := by
  intro w482502 w160648 w824851 w028192 K hK f hf H hH a b N L hN w188591 w854536
  obtain ⟨u, v, D, hD, w348618, huv⟩ := w482502 f hf H hH
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  have hT : w457306 f.natDegree H a b ^ (a + 1) ≤ N :=
    le_trans (by unfold w186176; omega) hN
  have w333736 : w080018 a b * w363746 H ≤ N :=
    le_trans (by unfold w186176; omega) hN
  have w415848 : 9 * w502540 K f.natDegree H (w080018 a b) *
      w429284 f.natDegree H b ^ (4 * a + 5) < N :=
    lt_of_lt_of_le (by unfold w186176; omega) hN
  have w762939 : w457306 f.natDegree H a b ≤ L :=
    (Nat.pow_le_pow_iff_left (by omega)).mp (hT.trans w188591)
  have w917961 : w429284 f.natDegree H b ≤ L := le_trans (by unfold w457306; omega) w762939
  have w828501 : 12 * (b + 1) * (w998556 a * w363746 H +
      f.natDegree * w080018 a b) ≤ L := le_trans (by unfold w457306; omega) w762939
  have w937906 : 18 * (f.natDegree + 1) * (b + 1) ≤ w429284 f.natDegree H b := by
    unfold w429284; omega
  have w201816 : D.natAbs ≤ w429284 f.natDegree H b := by
    have h1 : ((D.natAbs : ℕ) : ℤ) ≤ w214784 f.natDegree H := by
      rw [Int.natCast_natAbs]; exact w348618
    have h2 : D.natAbs ≤ w214784 f.natDegree H := by exact_mod_cast h1
    unfold w429284; omega
  have hj1 : w998556 a + 1 = 4 * a + 5 := by unfold w998556; ring
  set d := f.natDegree with hd
  set z := w429284 d H b with hz
  set l := w363746 H with hl
  set j := w998556 a with hj
  set J := w080018 a b with w513829
  set C := w502540 K d H J with hC
  have w308160 : 0 < l := by rw [hl]; unfold w363746; omega
  have w960050 : J = 12 * (j + 1) * (b + 1) := by rw [w513829, hj]; rfl
  have w922698 : 1 ≤ z := le_trans (Nat.succ_le_of_lt (by positivity)) w937906
  have hN1 : 1 ≤ N := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast w922698
  set P : ℝ := (L : ℝ) / z with hP
  have hP1 : 1 ≤ P := by
    rw [hP, le_div_iff₀ hzpos, one_mul]
    exact_mod_cast w917961
  set w971503 := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ L ∧
      ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m}
    with hS
  have hsplit : #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ f.eval m} ≤ #w971503 + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, w042980, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ L
    · left
      refine mem_filter.mpr ⟨hm, p, hp, w042980, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [hP, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have w180614 : (#w971503 : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    refine (w160648 f u v D huv N L z w922698).trans ?_
    rw [div_le_div_iff₀ hzpos (by positivity)]
    have w643135 : (18 * ((d : ℝ) + 1) * ((b : ℝ) + 1)) ≤ z := by exact_mod_cast w937906
    have w262360 : (0 : ℝ) ≤ L := by positivity
    have w055743 : (0 : ℝ) ≤ b := by positivity
    have w579870 : (0 : ℝ) ≤ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_right w643135 w262360, mul_nonneg w055743 w262360]
  have hE := w824851 S N L l J j w308160 (filter_subset _ _)
  have w525367 : #{m ∈ Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ)) |
      j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ d * J := by
    refine le_trans (card_le_card fun m hm => ?_) (w032750 f w029106
      (Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ))) l J)
    obtain ⟨w438260, w242643⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨w438260, ?_⟩
    by_contra w579418
    push Not at w579418
    obtain ⟨hm1, w304552⟩ := mem_Ioc.mp w438260
    have hk := w028192 K hK f hf H hH J m P hP1 w579418
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have w462571 : P ^ (4 * a + 5) ≤ P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} :=
      pow_le_pow_right₀ hP1 (by omega)
    have hsq := w928970 w333736 w854536 hN1 hm1 w304552
    have w819175 : (0 : ℝ) ≤ C := by positivity
    exact w093339 (by omega) (by omega) w188591 w415848
      (w462571.trans (hk.trans (mul_le_mul_of_nonneg_left hsq w819175)))
  have w886785 : (#S : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    have h := w570011 w960050 w828501
      (hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ w525367) _))
    rw [le_div_iff₀ (by positivity)]
    have h' : ((6 * (b + 1) * #S : ℕ) : ℝ) ≤ L := by exact_mod_cast h
    push_cast at h'
    linarith
  calc (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #w971503 + #S := by exact_mod_cast hsplit
    _ ≤ L / (6 * ((b : ℝ) + 1)) + L / (6 * ((b : ℝ) + 1)) := add_le_add w180614 w886785
    _ = L / (3 * ((b : ℝ) + 1)) := by field_simp; ring

end w387988.w703637
