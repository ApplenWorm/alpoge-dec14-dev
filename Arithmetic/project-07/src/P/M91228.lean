module
public import P.M57199

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w351061 Finset
open w938098
namespace w938098

section w093809
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem w645148 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, w759487⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w318764 i j).trans hH, fun j => (w081617 j).trans hH, w759487⟩

theorem w101610 (t y : K) (c : F) : v208099 F t y 0 (ht c) (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_,
    by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_C]
      split_ifs
      · exact le_rfl
      · simp [w552000]
    · simp [w552000]
  · rw [coeff_one]
    split_ifs <;> simp [w552000]

theorem w947328 (t y : K) : v208099 F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · rw [coeff_one]
    split_ifs <;> simp

theorem w243405 {F : Type} [Field F] [NumberField F] (n : ℕ) {p : F[X]}
    {w448691 : ℝ} (h : ∀ j, ht (p.coeff j) ≤ w448691) : w999789 n p ≤ (n + 1) * w448691 := by
  refine (w082763 n p).trans ?_
  calc ∑ i : Fin (n + 1), ht (p.coeff i) ≤ ∑ _i : Fin (n + 1), w448691 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (n + 1) * w448691 := by simp

theorem w540418 {a b L : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    Real.log ((a * b : ℕ)) ≤ 2 * Real.log (L : ℕ) := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    have := Real.log_natCast_nonneg L
    linarith
  · have h2 : a * b ≤ L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul ha hb
    have h3 : Real.log ((L : ℝ) ^ 2) = 2 * Real.log (L : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [← h3]
    apply Real.log_le_log (by exact_mod_cast h)
    exact_mod_cast h2

theorem w981800 {c g H Hc w435135 : ℝ} (hc : 0 ≤ c) (hg : 1 ≤ g) (hH : 0 ≤ H)
    (w069535 : 0 ≤ Hc) (hL : 0 ≤ w435135) :
    2 * Hc + (c * ((g + 1) * H) + c * (2 * w435135)) + 2 * w435135 ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * w435135) ∧
      c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * w435135)) + c * (2 * w435135) ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * w435135) := by
  have hcg : 0 ≤ c * g := mul_nonneg hc (by linarith)
  have w429106 : 0 ≤ (g + 1) * H := mul_nonneg (by linarith) hH
  constructor
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * w435135) -
        (2 * Hc + (c * ((g + 1) * H) + c * (2 * w435135)) + 2 * w435135) =
        Hc * (c * g + c + (g - 1)) + (g + 1) * H * (c ^ 2 + c + 1) + 2 * (c + 1) ^ 2 * w435135 := by
      ring
    have t1 : 0 ≤ Hc * (c * g + c + (g - 1)) := mul_nonneg w069535 (by linarith)
    have t2 : 0 ≤ (g + 1) * H * (c ^ 2 + c + 1) :=
      mul_nonneg w429106 (add_nonneg (add_nonneg (sq_nonneg c) hc) zero_le_one)
    have w823203 : 0 ≤ 2 * (c + 1) ^ 2 * w435135 := mul_nonneg (by positivity) hL
    linarith
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * w435135) -
        (c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * w435135)) + c * (2 * w435135)) =
        (g + 1) * Hc + (c + 1) * ((g + 1) * H) + 4 * w435135 := by
      ring
    have t1 : 0 ≤ (g + 1) * Hc := mul_nonneg (by linarith) w069535
    have t2 : 0 ≤ (c + 1) * ((g + 1) * H) := mul_nonneg (by linarith) w429106
    linarith

theorem w952110 {ι : Type} [Fintype ι] {t y : K}
    (w592256 : Transcendental F t) {g : ℕ} (hg : 1 ≤ g) {H Hc : ℝ} (hH : 0 ≤ H) (w069535 : 0 ≤ Hc)
    (f : ι → K) (hf : ∀ l, v208099 F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (w627885 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (w076856 : E ≠ 0) (hE : E.natDegree ≤ 1)
    (w515585 : ∀ j, ht (E.coeff j) ≤ Hc) :
    v208099 F t y ((Fintype.card ι + 2) * g + 1)
      ((Fintype.card ι + 1) * ((g + 1) * (Hc + (Fintype.card ι + 1) * H) +
        2 * (Fintype.card ι + 2) * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))))
      ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  choose A B hB hA w259668 w318764 w081617 w759487 using hf
  obtain ⟨Q, hQ⟩ : ∃ Q : ι → F[X], Q = fun l => ∏ l', if l' = l then (1 : F[X]) else B l' :=
    ⟨_, rfl⟩
  have w553300 : aeval t E ≠ 0 := fun h => w592256 ⟨E, w076856, h⟩
  have hcard : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  have w290141 : ∀ l, Q l * B l = ∏ l', B l' := by
    intro l
    have h1 : B l = ∏ l', if l' = l then B l' else 1 := by simp
    rw [hQ, h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l' _ => ?_
    split_ifs with h <;> simp [h]
  have w308868 : ∀ l, (Q l).natDegree ≤ Fintype.card ι * g := by
    intro l
    rw [hQ]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => by
      split_ifs <;> simp [w259668]).trans (by simp))
  have w664128 : (∏ l', B l').natDegree ≤ Fintype.card ι * g :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => w259668 l').trans
      (by simp))
  have w639332 : ∀ i, (∑ l, C (P l * Q l) * A l).coeff i = ∑ l, P l * Q l * (A l).coeff i := by
    intro i
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
  have w966157 : ∀ i l, (P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
    fun i l => natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (hP l) (w308868 l))) ((hA l).2 i))
  have hpQ : ∀ l, w999789 (Fintype.card ι * g) (Q l) ≤ Fintype.card ι * ((g + 1) * H) +
      Fintype.card ι * Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) := by
    intro l
    have h := w146749 Finset.univ (fun l' => if l' = l then (1 : F[X]) else B l') g
      (fun l' _ => by split_ifs <;> simp [w259668])
    rw [hcard] at h
    have h2 : ∑ l' ∈ Finset.univ, w999789 g (if l' = l then (1 : F[X]) else B l') ≤
        ∑ _l' ∈ (Finset.univ : Finset ι), (g + 1) * H := by
      refine Finset.sum_le_sum fun l' _ => ?_
      split_ifs
      · exact w243405 g fun j => by rw [coeff_one]; split_ifs <;> simp [hH]
      · exact w243405 g (w081617 l')
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
    rw [hQ]
    beta_reduce at h ⊢
    linarith
  refine ⟨∑ l, C (P l * Q l) * A l, E * ∏ l, B l,
    mul_ne_zero w076856 (Finset.prod_ne_zero_iff.mpr fun l _ => hB l), ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (natDegree_C_mul_le _ _).trans ((hA l).1.trans (by nlinarith))
  · rw [w639332 i]
    exact natDegree_sum_le_of_forall_le _ _ fun l _ => (w966157 i l).trans (by nlinarith)
  · exact natDegree_mul_le.trans (by nlinarith)
  · rw [w639332 i]
    have w077179 : (∑ l, P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
      natDegree_sum_le_of_forall_le _ _ fun l _ => w966157 i l
    have h1 := w786565 w077179 j
    have h2 := w407093 Finset.univ (fun l => P l * Q l * (A l).coeff i)
      (g + Fintype.card ι * g + g)
    rw [hcard] at h2
    have w859586 := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have w053395 : Real.log (((g + Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      w540418 (by nlinarith) (by nlinarith)
    have w635617 : Real.log (((g + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      w540418 (by nlinarith) (by nlinarith)
    have w082622 : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      w540418 (by nlinarith) (by nlinarith)
    have w900349 : Real.log (((g + Fintype.card ι * g + g + 2) * (g + Fintype.card ι * g + g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      w540418 (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have w220495 : ∀ l, w999789 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        (g + 1) * Hc + Fintype.card ι * ((g + 1) * H) + (g + 1) * H +
          (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))) := by
      intro l
      have m1 := w189413 (natDegree_mul_le.trans (add_le_add (hP l) (w308868 l)))
        ((hA l).2 i)
      have w066881 := w189413 (hP l) (w308868 l)
      have q := hpQ l
      have p1 := w243405 g (w627885 l)
      have a1 := w243405 g (fun j => w318764 l i j)
      have w889129 := mul_le_mul_of_nonneg_left w082622 hc0
      linarith
    have hs : ∑ l ∈ Finset.univ, w999789 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        ∑ _l ∈ (Finset.univ : Finset ι), ((g + 1) * Hc + Fintype.card ι * ((g + 1) * H) +
          (g + 1) * H + (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)))) :=
      Finset.sum_le_sum fun l _ => w220495 l
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hs
    have w910371 := mul_le_mul_of_nonneg_left w900349 hc0
    have hb := (w981800 (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH w069535 w859586).2
    linarith
  · have hN : (E * ∏ l', B l').natDegree ≤ 1 + Fintype.card ι * g :=
      natDegree_mul_le.trans (add_le_add hE w664128)
    have h1 := w786565 hN j
    have h2 := w189413 hE w664128
    have h3 := w146749 Finset.univ B g (fun l _ => w259668 l)
    rw [hcard] at h3
    have h4 : ∑ l ∈ Finset.univ, w999789 g (B l) ≤ ∑ _l ∈ (Finset.univ : Finset ι), (g + 1) * H :=
      Finset.sum_le_sum fun l _ => w243405 g (w081617 l)
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h4
    have h5 := w243405 1 w515585
    norm_num at h5
    have w859586 := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have l1 : Real.log (((1 + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      w540418 (by nlinarith) (by nlinarith)
    have w079641 : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      w540418 (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have w166225 := mul_le_mul_of_nonneg_left w079641 hc0
    have hb := (w981800 (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH w069535 w859586).1
    linarith
  · have key : ∀ l, aeval t (P l * Q l) * (aeval t (B l) * f l) =
        aeval t (∏ l', B l') * (aeval t (P l) * f l) := by
      intro l
      rw [← w290141 l]
      simp only [map_mul]
      ring
    rw [eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C]
    simp only [← w759487]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [key]
    rw [← Finset.mul_sum, map_mul]
    field_simp

theorem w039759 {F : Type} [Field F] [NumberField F] {p : F[X]} {H : ℝ}
    (hH : 0 ≤ H) (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) : ht ((X * p).coeff j) ≤ H := by
  cases j with
  | zero => simpa [coeff_X_mul_zero] using hH
  | succ n => rw [coeff_X_mul]; exact hp n

theorem w092766 {F : Type} [Field F] [NumberField F] {E p : F[X]}
    {H w891873 : ℝ} (hH : 0 ≤ H) (hE : E.natDegree ≤ 1) (w515585 : ∀ j, ht (E.coeff j) ≤ w891873)
    (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) :
    ht ((E * p).coeff j) ≤ 2 * (H + w891873) + Real.log 2 := by
  have w748464 := Polynomial.eq_X_add_C_of_natDegree_le_one hE
  have h2 : (C (E.coeff 1) * X + C (E.coeff 0)) * p = C (E.coeff 1) * (X * p) + C (E.coeff 0) * p := by
    ring
  rw [w748464, h2, coeff_add, coeff_C_mul, coeff_C_mul]
  have h3 := w080101 (E.coeff 1 * (X * p).coeff j) (E.coeff 0 * p.coeff j)
  have h4 := w748277 (E.coeff 1) ((X * p).coeff j)
  have h5 := w748277 (E.coeff 0) (p.coeff j)
  have w911673 := w039759 hH hp j
  linarith [w515585 0, w515585 1, hp j]

theorem w521409 {t y f₀ : K} (w592256 : Transcendental F t) {g : ℕ} {H w891873 : ℝ}
    (hH : 0 ≤ H) (w528251 : 0 ≤ w891873) (hf : v208099 F t y g H f₀) (c : F) (E : F[X]) (w076856 : E ≠ 0)
    (hE : E.natDegree ≤ 1) (w515585 : ∀ j, ht (E.coeff j) ≤ w891873) :
    v208099 F t y (g + 1) (2 * (H + w891873) + ht c + Real.log 2) (algebraMap F K c * f₀ / aeval t E) := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, w759487⟩ := hf
  have w553300 : aeval t E ≠ 0 := fun h => w592256 ⟨E, w076856, h⟩
  have w667311 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc := w552000 c
  refine ⟨C (C c) * A, E * B, mul_ne_zero w076856 hB, ⟨?_, fun i => ?_⟩, ?_, fun i j => ?_,
    fun j => ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (Nat.le_succ g))
  · rw [coeff_C_mul]
    exact (natDegree_C_mul_le _ _).trans ((hA.2 i).trans (Nat.le_succ _))
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_C_mul, coeff_C_mul]
    have := w748277 c ((A.coeff i).coeff j)
    linarith [w318764 i j]
  · have := w092766 hH hE w515585 w081617 j
    linarith
  · rw [eval₂_mul, eval₂_C, ← w759487, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    field_simp

end w093809

end w938098
end w387988.w897473
