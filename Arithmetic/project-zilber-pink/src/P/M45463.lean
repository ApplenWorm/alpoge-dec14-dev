module
public import P.M46160

public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w792518

section w738162
variable {K : Type} [Field K] {d r : ℕ}

def v075329 (w103971 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) (i : Fin d) :
    MvPolynomial (w667447 r × Fin d) K :=
  if j ≤ (i : ℕ) then w891719 K d r w103971 h i else w026800 K d r w103971 (E ((i : ℕ) + 1)) δ i

theorem w303584 (w103971 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    w249105 K d r w103971 E h δ j = ∏ i, v075329 (r := r) w103971 E h δ j i := by
  unfold w249105 v075329
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem w856585 (w103971 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) {j : ℕ}
    (hj : j < d) :
    w249105 K d r w103971 E h δ j = w891719 K d r w103971 h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, v075329 (r := r) w103971 E h δ j i ∧
      w249105 K d r w103971 E h δ (j + 1) = w026800 K d r w103971 (E (j + 1)) δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, v075329 (r := r) w103971 E h δ j i := by
  refine ⟨?_, ?_⟩ <;> rw [w303584, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  · simp [v075329]
  · congr 1
    · simp [v075329]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have w713276 : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [v075329]
      by_cases h1 : j ≤ (i : ℕ)
      · simp [h1, show j + 1 ≤ (i : ℕ) by omega]
      · simp [h1, show ¬j + 1 ≤ (i : ℕ) by omega]

theorem w259937 {σ : Type} {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem w722699 {σ : Type} (c : K) (n : ℕ) : (C c ^ n : MvPolynomial σ K).totalDegree ≤ 0 := by
  rw [← map_pow, totalDegree_C]

theorem w397263 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (w368838 K d r h i).totalDegree ≤ δ i := by
  have e : w368838 K d r h i = rename ![(w667447.w136368, i), (w667447.v198511, i)] (h i) := by
    unfold w368838
    congr 1
    exact algHom_ext fun k => by fin_cases k <;> simp
  rw [e]
  refine (totalDegree_rename_le _ _).trans ?_
  by_cases h0 : h i = 0
  · simp [h0]
  · exact (hh.totalDegree h0).le

theorem w085786 (s : Finset (Fin d)) :
    (∏ i ∈ s, (X (w667447.w136368, i) : MvPolynomial (w667447 r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
  · rw [totalDegree_X]
  · simpa using Finset.card_le_univ s

theorem w426068 (w103971 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (w891719 K d r w103971 h i).totalDegree ≤ w103971 + δ i :=
  w259937 (totalDegree_X_pow _ _).le (w397263 h δ i hh)

theorem w690116 (w103971 e : ℕ) (δ : Fin d → ℕ) (i : Fin d) :
    (w026800 K d r w103971 e δ i).totalDegree ≤ w103971 + δ i + e * d :=
  w259937 (totalDegree_X_pow _ _).le
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (w085786 _)))

end w738162

theorem w059951 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ} (hf : f.totalDegree ≤ n) :
    w199037 p dep K f ∈ w271546 p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine w606670.2 fun b hb => ?_
  rw [w423200.1 (w952297 (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem w562369 (q s l m κ d r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j < d) :
    w701306 q s l m ≤ w649541 q s l m κ ∧ κ + 1 ≤ w649541 q s l m κ ∧
      w649541 q s l m κ ≤ w318563 d q s l m κ (j + 1) ∧
      (∀ i < j, w318563 d q s l m κ (i + 1) ≤ w318563 d q s l m κ (j + 1)) ∧
      8 * d * w318563 d q s l m κ (j + 1) ≤ w318563 d q s l m κ (d + 1) ∧
      50 * d * w318563 d q s l m κ (d + 1) ≤ w336478 d q r s l m κ / 2 := by
  have w376869 : 1 ≤ 8 * d := by omega
  refine ⟨by unfold w649541; omega, by unfold w649541; omega, ?_, fun i hi => ?_, ?_, ?_⟩
  · simp only [w318563]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos w376869)
  · simp only [w318563]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w376869 (by omega))
  · simp only [w318563]
    calc 8 * d * ((8 * d) ^ (j + 1) * w649541 q s l m κ) = (8 * d) ^ (j + 2) * w649541 q s l m κ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w376869 (by omega))
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    unfold w336478
    calc 50 * d * w318563 d q s l m κ (d + 1) * 2 = 100 * d * 1 * w318563 d q s l m κ (d + 1) := by ring
      _ ≤ 100 * d * (q * r ^ 4) * (w182598 q m + w839360 s l m + w701306 q s l m + w318563 d q s l m κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hqr) (Nat.le_add_left _ _)
      _ = _ := by ring

theorem w465532 (w831082 : w633485) (w643153 : w867010) (p : ℕ) [Fact p.Prime] (d q r m k K' : ℕ)
    (hk : 1 ≤ k) (L : w541013 p (w080701.w702044 p) d q) (i : Fin d) :
    w199037 p (w025609 d r m) _ (w058155 (w080701.w702044 p) d r (v224228 p (w080701.w702044 p) m (L.w417306 i 2)) i) ∈
      w402618 p (w080701.w702044 p) d r m k (L.v064536 r K') := by
  obtain ⟨w428092, w640775, -⟩ := w643153 p (w080701.w702044 p) d r m k (L.v064536 r K') i
  have e : w058155 (w080701.w702044 p) d r (v224228 p (w080701.w702044 p) m (L.w417306 i 2)) i =
      rename (fun y => (y, i)) (map (v224228 p (w080701.w702044 p) m) (L.v064536 r K' i 4)) := by
    simp [w058155, w541013.v064536, v748800]
  rw [e, ← w640775]
  exact w428092 (Submodule.mem_map_of_mem (w831082 p (w080701.w702044 p) r m k (L.v064536 r K' i) 4 hk))

end w792518

open w792518 in
theorem w236449 : w792518 := by
  intro w831082 w643153 w262360 q s l m κ d r k hd hq hr hk p _ hkp L h δ hh j hj
  obtain ⟨w733795, w427857, w489823, w952469, w633919, hN⟩ := w562369 q s l m κ d r hd hq hr hj
  set i0 : Fin d := ⟨j, hj⟩
  set w702044 := w080701.w702044 p
  set w656684 := w701306 q s l m
  set E := w318563 d q s l m κ (j + 1)
  set G' := w318563 d q s l m κ (d + 1)
  set B := w649541 q s l m κ
  set N := w336478 d q r s l m κ / 2
  set c := v224228 p w702044 m (L.w417306 i0 2)
  have hc : c ≠ 0 := ((L.w528475 i0 2).map (v224228 p w702044 m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := w262360 w702044 d r h δ E c i0 (hh i0).1 (hh i0).2.1 hc
  obtain ⟨w504469, w738640⟩ := w856585 (K := w702044) (r := r) w656684 (w318563 d q s l m κ) h δ hj
  set R := ∏ i ∈ Finset.univ.erase i0, v075329 (K := w702044) (r := r) w656684 (w318563 d q s l m κ) h δ j i
  set P := ∏ i ∈ Finset.univ.erase i0, (X (w667447.w136368, i) : MvPolynomial (w667447 r × Fin d) w702044) with hP
  set a := (X (w667447.w136368, i0) : MvPolynomial (w667447 r × Fin d) w702044) with ha
  set u := (C c⁻¹ ^ E : MvPolynomial (w667447 r × Fin d) w702044) with hu
  have w728137 : (∏ i, (X (w667447.w136368, i) : MvPolynomial (w667447 r × Fin d) w702044)) ^ E = a ^ E * P ^ E := by
    rw [← mul_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hu1 : u * C c ^ E = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : w249105 w702044 d r w656684 (w318563 d q s l m κ) h δ (j + 1) =
      w249105 w702044 d r w656684 (w318563 d q s l m κ) h δ j * (u * P ^ E * Q₁) +
        (∏ i, (X (w667447.w136368, i) : MvPolynomial (w667447 r × Fin d) w702044)) ^ E * (u * a ^ w656684 * R * Q₂) +
        w058155 w702044 d r c i0 * (u * a ^ w656684 * P ^ E * R * Q₃) := by
    rw [w738640, w504469, w728137]
    simp only [w026800, w891719]
    rw [← hP, ← ha]
    linear_combination (u * (a ^ w656684 * P ^ E * R)) * hE - (a ^ δ i0 * (a ^ w656684 * P ^ E * R)) * hu1
  have hδ : δ i0 ≤ κ := (hh i0).2.2
  have hfac : ∀ i : Fin d, (v075329 (K := w702044) (r := r) w656684 (w318563 d q s l m κ) h δ j i).totalDegree ≤
      2 * B + E * d := by
    intro i
    have hi := (hh i).2.2
    unfold v075329
    split_ifs with hji
    · have := w426068 (r := r) w656684 h δ i (hh i).2.1
      nlinarith
    · have e1 := w690116 (K := w702044) (r := r) w656684 (w318563 d q s l m κ ((i : ℕ) + 1)) δ i
      have e2 := Nat.mul_le_mul_right d (w952469 i (by omega))
      omega
  have w528665 : R.totalDegree ≤ 2 * (d * B) + d * (E * d) := by
    rw [show 2 * (d * B) + d * (E * d) = d * (2 * B + E * d) by ring]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hfac i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have w513159 : (P ^ E).totalDegree ≤ E * d :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (w085786 _))
  have haK : (a ^ w656684).totalDegree ≤ w656684 := (totalDegree_X_pow _ _).le
  have hu0 : u.totalDegree ≤ 0 := w722699 _ _
  have w536701 : E ≤ G' := (Nat.le_mul_of_pos_left E (by omega)).trans w633919
  have w133543 : B ≤ G' := w489823.trans w536701
  have w426862 : E * d ≤ G' :=
    ((Nat.mul_le_mul_left E (show d ≤ 8 * d by omega)).trans (le_of_eq (by ring))).trans w633919
  have w382075 : d * (E * d) ≤ d * G' := Nat.mul_le_mul_left d w426862
  have w600512 : d * B ≤ d * G' := Nat.mul_le_mul_left d w133543
  have w624900 : G' ≤ d * G' := Nat.le_mul_of_pos_left _ hd
  have hN' : 50 * (d * G') ≤ N := (le_of_eq (by ring)).trans hN
  have h0 : ∀ y : w667447 r × Fin d, 1 ≤ w025609 d r m y := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (w667447 r × Fin d) w702044, y.totalDegree ≤ N →
      w199037 p (w025609 d r m) _ y ∈ w271546 p (w025609 d r m) _ 1 (N : ℝ) := fun y hy => w059951 h0 y hy
  have w578897 : 1 ≤ k := by
    have : 1 ≤ B := by omega
    have : 1 ≤ G' := by omega
    have : 50 * d * G' ≤ w336478 d q r s l m κ := hN.trans (Nat.div_le_self _ _)
    have : 1 ≤ d * G' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : 50 * d * G' = 50 * (d * G') := by ring
    omega
  rw [key, map_add, map_add]
  refine add_mem (add_mem ?_ ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := w259937 (w259937 hu0 w513159) h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · have := w259937 (w259937 (w259937 hu0 haK) w528665) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (w465532 w831082 w643153 p d q r m k _ w578897 L i0))
  · have := w259937 (w259937 (w259937 (w259937 hu0 haK) w513159) w528665) h3
    omega

end w439130.w000119.w851393
