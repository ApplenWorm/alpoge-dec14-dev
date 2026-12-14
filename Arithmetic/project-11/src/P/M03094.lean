import P.M84950

section

noncomputable section
namespace w403962.w179356.v298554.w813508
open w439130 w439130.V MvPolynomial w439130.V.w618655

variable {ι : Type}

theorem w840637 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) (m : ι →₀ ℕ) :
    ((⇑(pderiv j))^[n] P).coeff m = P.coeff (m + Finsupp.single j n) *
        ((m j + n).descFactorial n : ℕ) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, ih]
    have h1 : m + Finsupp.single j 1 + Finsupp.single j n = m + Finsupp.single j (n + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 n]
    have h2 : (m + Finsupp.single j 1 : ι →₀ ℕ) j = m j + 1 := by simp
    rw [h1, h2, Nat.descFactorial_succ, show m j + (n + 1) - n = m j + 1 by omega,
      show m j + 1 + n = m j + (n + 1) by omega]
    push_cast
    ring

theorem w591771 {j : ι} {P : MvPolynomial ι ℤ} {n : ℕ} {m : ι →₀ ℕ}
    (hm : m ∈ ((⇑(pderiv j))^[n] P).support) : m + Finsupp.single j n ∈ P.support := by
  rw [mem_support_iff, w840637] at hm
  exact mem_support_iff.2 (left_ne_zero_of_mul hm)

theorem w740720 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).totalDegree ≤ P.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have h := le_totalDegree (w591771 hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h
  exact le_trans (Nat.le_add_right _ _) h

theorem w947784 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).vars ⊆ P.vars := by
  classical
  intro i hi
  obtain ⟨d, hd, w759487⟩ := (mem_vars_iff_mem_support i).1 hi
  refine (mem_vars_iff_mem_support i).2 ⟨d + Finsupp.single j n, w591771 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at w759487 ⊢
  rw [Finsupp.add_apply]
  omega

theorem w498248 (P : MvPolynomial ι ℤ) (c : ι →₀ ℕ) (s : Finset (ι →₀ ℕ))
    (hs : ∀ m ∈ s, m + c ∈ P.support) : ∑ m ∈ s, (P.coeff (m + c)).natAbs ≤ w526300 P := by
  have h : ∑ m ∈ s, (P.coeff (m + c)).natAbs = ∑ a ∈ s.map (addRightEmbedding c),
      (P.coeff a).natAbs := by
    rw [Finset.sum_map]
    rfl
  rw [h, w526300]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 ha
  exact hs m hm

theorem w398412 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    w526300 ((⇑(pderiv j))^[n] P) ≤ P.totalDegree ^ n * w526300 P := by
  calc w526300 ((⇑(pderiv j))^[n] P)
      = ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
          (P.coeff (m + Finsupp.single j n)).natAbs * (m j + n).descFactorial n := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [w840637, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs * P.totalDegree ^ n := by
        refine Finset.sum_le_sum fun m hm => Nat.mul_le_mul_left _ ?_
        have h1 := monomial_le_degreeOf j (w591771 hm)
        have h2 := degreeOf_le_totalDegree P j
        have h3 : (m + Finsupp.single j n : ι →₀ ℕ) j = m j + n := by simp
        rw [h3] at h1
        exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) n)
    _ = P.totalDegree ^ n * ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ P.totalDegree ^ n * w526300 P :=
        Nat.mul_le_mul_left _ (w498248 P _ _ fun _ hm => w591771 hm)

theorem w085623 [DecidableEq ι] (j : ι) (P : MvPolynomial ι ℤ) (hP : P ≠ 0) (y : ι → ℚ)
    (hy : aeval y ((⇑(pderiv j))^[P.degreeOf j] P) = 0) :
    ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧ Q.vars ⊆ P.vars.erase j ∧ Q.totalDegree ≤ P.totalDegree ∧
      w526300 Q ≤ w526300 P ∧ aeval y Q = 0 := by
  set K := P.degreeOf j with hK
  set D := (⇑(pderiv j))^[K] P with hD
  have w599326 : ∀ m ∈ D.support, m + Finsupp.single j K ∈ P.support :=
      fun m hm => w591771 hm
  have w579418 : ∀ m ∈ D.support, m j = 0 := by
    intro m hm
    have h := monomial_le_degreeOf j (w599326 m hm)
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
    omega
  let Q : MvPolynomial ι ℤ := ∑ m ∈ D.support, monomial m (P.coeff (m + Finsupp.single j K))
  have hcoeff : ∀ m, Q.coeff m = if m ∈ D.support then P.coeff (m + Finsupp.single j K) else 0 := by
    intro m
    simp only [Q, coeff_sum, coeff_monomial]
    simp
  have w034466 : Q.support ⊆ D.support := by
    intro m hm
    rw [mem_support_iff, hcoeff] at hm
    by_contra h
    exact hm (by simp [h])
  have w655617 : D = C ((K.factorial : ℕ) : ℤ) * Q := by
    ext m
    rw [coeff_C_mul, hcoeff]
    split_ifs with hm
    · rw [hD, w840637, w579418 m hm, zero_add, Nat.descFactorial_self, mul_comm]
    · rw [notMem_support_iff.1 hm, mul_zero]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, haK⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 hP) fun m => m j
    have haj : a j = K := by rw [hK, degreeOf_eq_sup, haK]
    obtain ⟨m, w960052⟩ : ∃ m, m + Finsupp.single j K = a :=
      ⟨a - Finsupp.single j K, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 haj.ge)⟩
    have w413249 : m ∈ D.support := by
      rw [mem_support_iff, hD, w840637, w960052]
      refine mul_ne_zero (mem_support_iff.1 ha) ?_
      exact_mod_cast (Nat.descFactorial_pos.2 (Nat.le_add_left K (m j))).ne'
    intro hQ
    have h := hcoeff m
    simp only [w413249, ↓reduceIte, w960052, hQ] at h
    exact mem_support_iff.1 ha (by simpa using h.symm)
  · intro i hi
    obtain ⟨d, hd, w759487⟩ := (mem_vars_iff_mem_support i).1 hi
    have w811978 := w034466 hd
    refine Finset.mem_erase.2 ⟨?_, w947784 j P K
        ((mem_vars_iff_mem_support i).2 ⟨d, w811978, w759487⟩)⟩
    rintro rfl
    exact Finsupp.mem_support_iff.1 w759487 (w579418 d w811978)
  · refine le_trans ?_ (w740720 j P K)
    exact Finset.sup_le fun d hd => le_totalDegree (w034466 hd)
  · calc w526300 Q = ∑ m ∈ Q.support, (P.coeff (m + Finsupp.single j K)).natAbs :=
          Finset.sum_congr rfl fun m hm => by simp [hcoeff, w034466 hm]
      _ ≤ w526300 P := w498248 P _ _ fun m hm => w599326 m (w034466 hm)
  · have h := hy
    rw [w655617, map_mul, aeval_C] at h
    refine (mul_eq_zero.1 h).resolve_left ?_
    simp [Nat.factorial_ne_zero]

theorem w780536 (X b k : ℕ) (y : ι → ℚ) (t : Fin k ↪ ι) (P : MvPolynomial ι ℤ)
    (hP : P ≠ 0)
    (hd : P.totalDegree ≤ b) (hl : w526300 P ≤ X ^ b) (hy : aeval y P = 0)
    (w573381 : ∀ i ∈ P.vars, i ∈ Set.range t) :
    w759676.w739731 X b (y ∘ t) := by
  classical
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range P t t.injective fun i hi => w573381 i hi
  refine ⟨q, fun h => hP (by rw [h, map_zero]), ⟨?_, ?_⟩, ?_⟩
  · refine le_trans (Finset.sup_le fun d hd' => ?_) hd
    have hmem : d.mapDomain t ∈ (rename t q).support := by
      rw [mem_support_iff, coeff_rename_mapDomain t t.injective]
      exact mem_support_iff.1 hd'
    have h := le_totalDegree hmem
    rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h
  · refine le_trans (le_of_eq ?_) hl
    unfold w526300
    rw [support_rename_of_injective t.injective,
      Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective t.injective h]
    exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain t t.injective]
  · rwa [aeval_rename] at hy

open Classical in
theorem w775062 (X b k : ℕ) (hX : 2 ≤ X) (y : ι → ℚ) (t : Fin k ↪ ι) (n : ℕ) :
    ∀ P : MvPolynomial ι ℤ, (P.vars.filter (· ∉ Set.range t)).card ≤ n → P ≠ 0 → P.totalDegree ≤ b →
      w526300 P ≤ X ^ b → aeval y P = 0 → w759676.w739731 X b (y ∘ t) ∨ ∃ j ∈ P.vars,
        j ∉ Set.range t ∧ ∃ R : MvPolynomial ι ℤ, w759676.v721114 X ((b + 1) ^ 2) R ∧ R.vars ⊆
            P.vars ∧
          aeval y R = 0 ∧ aeval y (pderiv j R) ≠ 0 := by
  induction n with
  | zero =>
    intro P hc hP hd hl hy
    refine Or.inl (w780536 X b k y t P hP hd hl hy fun i hi => ?_)
    by_contra w571671
    have hmem : i ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨hi, w571671⟩
    have h := Finset.card_pos.2 ⟨i, hmem⟩
    omega
  | succ n ih =>
    intro P hc hP hd hl hy
    by_cases w264725 : ∀ i ∈ P.vars, i ∈ Set.range t
    · exact Or.inl (w780536 X b k y t P hP hd hl hy w264725)
    push Not at w264725
    obtain ⟨j, w173450, w268762⟩ := w264725
    have w243701 : P.degreeOf j ≤ b := (degreeOf_le_totalDegree P j).trans hd
    by_cases w573381 : ∃ i, i ≤ P.degreeOf j ∧ aeval y ((⇑(pderiv j))^[i] P) ≠ 0
    · refine Or.inr ⟨j, w173450, w268762, ?_⟩
      have w802658 := Nat.find_spec w573381
      have w159613 := fun i (hi : i < Nat.find w573381) => Nat.find_min w573381 hi
      have hpos : Nat.find w573381 ≠ 0 := by
        intro h0
        rw [h0] at w802658
        exact w802658.2 (by simpa using hy)
      have hi : Nat.find w573381 - 1 ≤ b := by omega
      have w817308 : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
      refine ⟨(⇑(pderiv j))^[Nat.find w573381 - 1] P, ⟨?_, ?_⟩, w947784 j P _, ?_, ?_⟩
      · exact (w740720 j P _).trans (hd.trans (by nlinarith))
      · calc w526300 ((⇑(pderiv j))^[Nat.find w573381 - 1] P)
            ≤ P.totalDegree ^ (Nat.find w573381 - 1) * w526300 P := w398412 j P _
          _ ≤ (X ^ b) ^ (Nat.find w573381 - 1) * X ^ b :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (hd.trans w817308) _) hl
          _ ≤ (X ^ b) ^ b * X ^ b :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (pow_pos (by omega) b) hi)
          _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
          _ ≤ X ^ ((b + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      · have h := w159613 (Nat.find w573381 - 1) (by omega)
        push Not at h
        exact h (by omega)
      · rw [← Function.iterate_succ_apply' (⇑(pderiv j)), Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega)]
        exact w802658.2
    · push Not at w573381
      obtain ⟨Q, w307765, w715335, w308868, hQl, w611094⟩ := w085623 j P hP y (w573381 _ le_rfl)
      have hc' : (Q.vars.filter (· ∉ Set.range t)).card ≤ n := by
        have hsub : Q.vars.filter (· ∉ Set.range t) ⊆
            (P.vars.filter (· ∉ Set.range t)).erase j := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have h := w715335 hi.1
          exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase h,
            Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase h, hi.2⟩⟩
        have w410702 : j ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨w173450, w268762⟩
        have h := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem w410702] at h
        omega
      have hQP : Q.vars ⊆ P.vars := fun i hi => Finset.mem_of_mem_erase (w715335 hi)
      rcases ih Q hc' w307765 (w308868.trans hd)
          (hQl.trans hl) w611094 with h | ⟨j', hj', w480825, R, hR, w666257, w221876, hR1⟩
      · exact Or.inl h
      · exact Or.inr ⟨j', hQP hj', w480825, R, hR, w666257.trans hQP, w221876, hR1⟩

theorem w956400 [Fintype ι] [DecidableEq ι] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {y : ι → ℚ}
    (h : w991101 T ρ y) {j : ι} (hj : j ∈ T) {R : MvPolynomial ι ℤ} (hR : R.vars ⊆ T)
    (h0 : aeval y R = 0)
    (h1 : aeval y (pderiv j R) ≠ 0) : w991101 (T.erase j) (Function.update ρ j R) y := by
  have w713276 : ∀ i ∉ T, i ≠ j := fun i hi hij => hi (hij ▸ hj)
  refine ⟨fun i hi => ?_, fun v w573381 ht => ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa using h0
    · rw [Function.update_of_ne hij]
      exact h.1 i fun w941877 => hi (Finset.mem_erase.2 ⟨hij, w941877⟩)
  · have w361038 : v j = 0 := by
      have hs := ht j (by simp)
      rw [Function.update_self, Finset.sum_eq_single j] at hs
      · exact (mul_eq_zero.1 hs).resolve_right h1
      · intro l _ hlj
        by_cases hl : l ∈ T
        · rw [w573381 l (Finset.mem_erase.2 ⟨hlj, hl⟩), zero_mul]
        · rw [pderiv_eq_zero_of_notMem_vars fun hm => hl (hR hm), map_zero, mul_zero]
      · simp
    refine h.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hlj : l = j
      · rw [hlj]
        exact w361038
      · exact w573381 l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    · have h' := ht i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [Function.update_of_ne (w713276 i hi)] at h'

end w403962.w179356.v298554.w813508

namespace w403962.w179356.v298554
open w439130 w439130.V

theorem w668130 : w813508 := by
  intro X b k ι _ _ T ρ y t H hX hE hH hHT hS hy
  rcases w179356.v298554.w813508.w775062 X b k hX y t _ H le_rfl hH hS.1 hS.2 hy with
    h | ⟨j, hj, w268762, R, hR, w666257, w221876, hR1⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hHT hj, w268762, R, hR,
      w179356.v298554.w813508.w956400 hE (hHT hj) (w666257.trans hHT) w221876 hR1⟩

end w403962.w179356.v298554
