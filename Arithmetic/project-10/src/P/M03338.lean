module

public import P.M83014

public section

noncomputable section

namespace w387988

open Polynomial WeierstrassCurve

private theorem w559878 {R : Type} [CommRing R] (A B : ℤ) (c : R) (v : Fin 2 → R) :
    w026787 A B (c • v) = c ^ 4 • w026787 A B v := by
  ext k
  fin_cases k <;> simp [w026787] <;> ring

private theorem w901314 {R S : Type} [CommRing R] [CommRing S] (A B : ℤ) (f : R →+* S)
    (v : Fin 2 → R) : w026787 A B (f ∘ v) = f ∘ w026787 A B v := by
  ext k
  fin_cases k <;> simp [w026787, map_ofNat]

private theorem w687815 {R S : Type} [CommRing R] [CommRing S] (A B : ℤ)
    (f : R →+* S) (v : Fin 2 → R) (i : ℕ) :
    (w026787 A B)^[i] (f ∘ v) = f ∘ (w026787 A B)^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, w901314]

private theorem w876024 (hD : w657579) {A B : ℤ} (hAB : w160820 A B ≠ 0)
    (P : w131508 A B) (i : ℕ) :
    ∃ s : ℚ, s ≠ 0 ∧ ((2 ^ i) • P).xRep = s • (w026787 A B)^[i] P.xRep := by
  induction i with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ i ih =>
    obtain ⟨s, hs, hi⟩ := ih
    obtain ⟨t, ht, h2⟩ := hD A B hAB ((2 ^ i) • P)
    refine ⟨t * s ^ 4, mul_ne_zero ht (pow_ne_zero 4 hs), ?_⟩
    rw [pow_succ', mul_nsmul', h2, hi, w559878, Function.iterate_succ_apply', smul_smul]

private def w303227 (A B : ℤ) (i : ℕ) : Fin 2 → ℚ[X] :=
  (w026787 A B)^[i] ![X, 1]

private theorem w684989 (A B : ℤ) (i : ℕ) :
    w303227 A B (i + 1) = w026787 A B (w303227 A B i) :=
  Function.iterate_succ_apply' _ _ _

private theorem w819984 (A B : ℤ) (i : ℕ) (x : ℚ) (k : Fin 2) :
    (w303227 A B i k).eval x = (w026787 A B)^[i] ![x, 1] k := by
  have h : (evalRingHom x) ∘ ![X, (1 : ℚ[X])] = ![x, 1] := by
    ext k
    fin_cases k <;> simp
  rw [← h, w687815]
  rfl

private theorem w962342 {p q r s : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hr : r.natDegree ≤ n) (hs : s.natDegree ≤ n) :
    (p - q - r + s).natDegree ≤ n :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans (max_le hp hq)) hr)) hs)

private theorem w611663 (A B : ℤ) (i : ℕ) :
    (w303227 A B i 0).natDegree ≤ 4 ^ i ∧ (w303227 A B i 0).coeff (4 ^ i) = 1 ∧
      (w303227 A B i 1).natDegree ≤ 4 ^ i - 1 ∧
      (w303227 A B i 1).coeff (4 ^ i - 1) = 4 ^ i := by
  induction i with
  | zero => simp [w303227]
  | succ i ih =>
    obtain ⟨hu, hu1, w573381, hv1⟩ := ih
    have hD : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have hD' : 4 ^ (i + 1) = 4 * 4 ^ i := pow_succ' 4 i
    have w500368 : ((A : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast A).le
    have w044747 : ((B : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast B).le
    have w794996 : (2 * (A : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have w252859 : (8 * (B : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have w523013 : ((A : ℚ[X]) ^ 2).natDegree ≤ 0 := by compute_degree
    have w824431 : (4 : ℚ[X]).natDegree ≤ 0 := by compute_degree
    rw [w684989]
    simp only [w026787, Matrix.cons_val_zero, Matrix.cons_val_one]
    set u := w303227 A B i 0
    set v := w303227 A B i 1
    have t1 : (u ^ 4).natDegree ≤ 4 * 4 ^ i := natDegree_pow_le_of_le 4 hu
    have t2 : (2 * (A : ℚ[X]) * u ^ 2 * v ^ 2).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le w794996 (natDegree_pow_le_of_le 2 hu))
        (natDegree_pow_le_of_le 2 w573381)).trans (by omega)
    have w823203 : (8 * (B : ℚ[X]) * u * v ^ 3).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le w252859 hu)
        (natDegree_pow_le_of_le 3 w573381)).trans (by omega)
    have w748634 : ((A : ℚ[X]) ^ 2 * v ^ 4).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le w523013 (natDegree_pow_le_of_le 4 w573381)).trans (by omega)
    have w187560 : ((A : ℚ[X]) * u * v ^ 2).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le w500368 hu)
        (natDegree_pow_le_of_le 2 w573381)).trans (by omega)
    have w850106 : ((B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le w044747 (natDegree_pow_le_of_le 3 w573381)).trans (by omega)
    have hw : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i :=
      natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_pow_le_of_le 3 hu) (w187560.trans (by omega))) (w850106.trans (by omega))
    have hw1 : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).coeff (3 * 4 ^ i) = 1 := by
      rw [coeff_add, coeff_add, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (w187560.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (w850106.trans_lt (by omega))]
      norm_num
    have h4v : (4 * v).natDegree ≤ 4 ^ i - 1 :=
      (natDegree_mul_le_of_le w824431 w573381).trans (by omega)
    have w663088 : (4 * v).coeff (4 ^ i - 1) = 4 * 4 ^ i := by
      rw [coeff_ofNat_mul, hv1]
    rw [hD']
    refine ⟨w962342 t1 (t2.trans (by omega)) (w823203.trans (by omega))
      (w748634.trans (by omega)), ?_, (natDegree_mul_le_of_le h4v hw).trans (by omega), ?_⟩
    · rw [coeff_add, coeff_sub, coeff_sub, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (t2.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (w823203.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (w748634.trans_lt (by omega))]
      norm_num
    · rw [show 4 * 4 ^ i - 1 = (4 ^ i - 1) + 3 * 4 ^ i by omega,
        coeff_mul_add_eq_of_natDegree_le h4v hw, w663088, hw1]
      ring

private def w768931 (A B : ℤ) (a b : ℕ) : ℚ[X] :=
  w303227 A B b 0 * w303227 A B a 1 - w303227 A B b 1 * w303227 A B a 0

private theorem w168870 (A B : ℤ) {a b : ℕ} (hab : a < b) :
    (w768931 A B a b).natDegree ≤ 2 * 4 ^ b := by
  obtain ⟨hua, -, hva, -⟩ := w611663 A B a
  obtain ⟨w108786, -, hvb, -⟩ := w611663 A B b
  have hle : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab.le
  exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le w108786 hva)
    (natDegree_mul_le_of_le hvb hua)).trans (max_le (by omega) (by omega))

private theorem w778014 (A B : ℤ) {a b : ℕ} (hab : a < b) :
    w768931 A B a b ≠ 0 := by
  obtain ⟨hua, w714636, hva, w042452⟩ := w611663 A B a
  obtain ⟨w108786, w168831, hvb, w898272⟩ := w611663 A B b
  have ha : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hb : 1 ≤ 4 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have e : 4 ^ b + (4 ^ a - 1) = (4 ^ b - 1) + 4 ^ a := by omega
  intro h
  have hc := congrArg (fun p : ℚ[X] => p.coeff (4 ^ b + (4 ^ a - 1))) h
  simp only [w768931, coeff_sub, coeff_zero] at hc
  rw [coeff_mul_add_eq_of_natDegree_le w108786 hva, e, coeff_mul_add_eq_of_natDegree_le hvb hua,
    w168831, w042452, w898272, w714636] at hc
  have hlt : (4 : ℚ) ^ a < 4 ^ b := pow_lt_pow_right₀ (by norm_num) hab
  linarith

private theorem w710029 (hD : w657579) {A B : ℤ} (hAB : w160820 A B ≠ 0)
    {x y : ℚ} (h : (w923474 A B).toAffine.Nonsingular x y) {a b : ℕ}
    (hab : (2 ^ a) • (Affine.Point.some x y h : w131508 A B) =
      (2 ^ b) • Affine.Point.some x y h) :
    (w768931 A B a b).eval x = 0 := by
  obtain ⟨s, -, hsa⟩ := w876024 hD hAB (Affine.Point.some x y h) a
  obtain ⟨t, ht, w802162⟩ := w876024 hD hAB (Affine.Point.some x y h) b
  rw [hab, w802162, Affine.Point.xRep_some] at hsa
  have h0 := congrFun hsa 0
  have h1 := congrFun hsa 1
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
  simp only [w768931, eval_sub, eval_mul, w819984]
  have hm : t * ((w026787 A B)^[b] ![x, 1] 0 * (w026787 A B)^[a] ![x, 1] 1 -
      (w026787 A B)^[b] ![x, 1] 1 * (w026787 A B)^[a] ![x, 1] 0) = 0 := by
    linear_combination (w026787 A B)^[a] ![x, 1] 1 * h0 - (w026787 A B)^[a] ![x, 1] 0 * h1
  exact (mul_eq_zero.mp hm).resolve_left ht

private theorem w970475 {G : Type*} [AddMonoid G] {P : G}
    (hP : IsOfFinAddOrder P) {N : ℕ} (hN : addOrderOf P ≤ N) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ (2 ^ a) • P = (2 ^ b) • P := by
  classical
  have hpos := hP.addOrderOf_pos
  have hc : ((Finset.range (addOrderOf P)).image (· • P)).card < (Finset.range (N + 1)).card :=
    calc ((Finset.range (addOrderOf P)).image (· • P)).card
        ≤ (Finset.range (addOrderOf P)).card := Finset.card_image_le
      _ < (Finset.range (N + 1)).card := by simp only [Finset.card_range]; omega
  have hf : Set.MapsTo (fun i : ℕ => (2 ^ i) • P) (Finset.range (N + 1) : Set ℕ)
      ((Finset.range (addOrderOf P)).image (· • P) : Set G) := by
    intro i _
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨2 ^ i % addOrderOf P, Nat.mod_lt _ hpos, mod_addOrderOf_nsmul ..⟩
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, by omega, he⟩
  · exact ⟨j, i, h, by omega, he.symm⟩

private def w339185 {A B : ℤ} : w131508 A B → Option (ℚ × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (0 ≤ y))

private theorem w328479 {A B : ℤ} :
    Function.Injective (w339185 (A := A) (B := B)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [w339185] at h
  · simp [w339185] at h
  · simp only [w339185, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨rfl, hy⟩ := h
    obtain rfl : y₁ = y₂ := by
      rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with e | e
      · exact e
      · have e' : y₁ = -y₂ := by simpa [Affine.negY, w923474] using e
        rcases le_or_gt 0 y₂ with hy2 | hy2
        · have := hy.mpr hy2
          linarith
        · have := hy.mp (by linarith)
          linarith
    rfl

theorem w903847 : w106049 := by
  rintro hD ⟨N, hN⟩
  refine ⟨2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1, fun A B hAB s hs => ?_⟩
  classical
  set w140197 := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun w085426 => w085426.1 < w085426.2)
  set xs : Finset ℚ := w140197.biUnion fun w085426 => (w768931 A B w085426.1 w085426.2).roots.toFinset
  have hmaps : Set.MapsTo w339185 (s : Set (w131508 A B))
      (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))) := by
    intro P hP
    have w462405 := hs P hP
    obtain ⟨a, b, hab, w369194, he⟩ := w970475 w462405 (hN A B hAB P w462405)
    rcases P with _ | ⟨x, y, h⟩
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩, Finset.mem_univ _⟩))
      · simp only [w140197, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hab⟩
      · rw [Multiset.mem_toFinset, mem_roots (w778014 A B hab)]
        exact w710029 hD hAB h he
  have hxs : xs.card ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ w085426 ∈ w140197, (w768931 A B w085426.1 w085426.2).roots.toFinset.card
        ≤ ∑ _ab ∈ w140197, 2 * 4 ^ N := by
          refine Finset.sum_le_sum fun w085426 hab => ?_
          simp only [w140197, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
            ((w168870 A B hab.2).trans
              (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega)))))
      _ = w140197.card * (2 * 4 ^ N) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
          refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
          simp
  calc s.card ≤ (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))).card :=
        Finset.card_le_card_of_injOn _ hmaps w328479.injOn
    _ ≤ ((xs ×ˢ (Finset.univ : Finset Bool)).image some).card + 1 := Finset.card_insert_le _ _
    _ ≤ xs.card * 2 + 1 := by
        gcongr
        exact Finset.card_image_le.trans (by simp)
    _ ≤ 2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1 := by omega

end w387988
