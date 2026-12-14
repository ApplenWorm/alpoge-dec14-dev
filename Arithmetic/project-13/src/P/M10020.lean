import P.M99866
import P.M85888
import P.M01568

noncomputable section
namespace w439130.w000119
open MvPolynomial

namespace w574053

variable {R : Type} [CommRing R]

lemma w171882 (j : R) : w381272 j (X 0) = X 0 - C j * X 1 := by
  simp [w381272]

lemma w340558 (j : R) : w381272 j (X 1) = X 1 := by
  simp [w381272]

lemma w680900 (j a : R) : w381272 j (C a) = C a := by
  simp [w381272, algebraMap_eq]

lemma w507403 (j : R) (p q : MvPolynomial (Fin 2) R) : w381272 j (p + q) =
    w381272 j p + w381272 j q := by
  simp [w381272]

lemma w914731 (j : R) (p q : MvPolynomial (Fin 2) R) : w381272 j (p * q) =
    w381272 j p * w381272 j q := by
  simp [w381272]

lemma w363425 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma w675732 (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    w009707 (w381272 j G) (x + j * y) y = w009707 G x y := by
  unfold w009707 w381272
  rw [w363425]
  congr 2
  funext i
  fin_cases i <;> simp

lemma w628773 (j : R) (G : MvPolynomial (Fin 2) R) :
    w009707 (w381272 j G) 0 1 = w009707 G (-j) 1 := by
  have h := w675732 j G (-j) 1
  simpa using h

lemma w740934 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (w381272 j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1)
      (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold w381272
  exact h

lemma w990622 {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (w381272 j G) = w381272 (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [w680900]
  | add p q hp hq => simp [w507403, hp, hq]
  | mul_X p n hp =>
    rw [w914731, map_mul, hp, map_mul, w914731, map_X]
    fin_cases n <;> simp [w171882, w340558]

lemma w721008 (j : R) : w381272 (-j) (w381272 j (X 0)) = X 0 := by
  rw [w171882]
  simp [w381272, algebraMap_eq]

lemma w381866 (j : R) (G : MvPolynomial (Fin 2) R) : w381272 (-j) (w381272 j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [w680900]
  | add p q hp hq => simp [w507403, hp, hq]
  | mul_X p n hp =>
    rw [w914731, w914731, hp]
    fin_cases n
    · show p * w381272 (-j) (w381272 j (X 0)) = p * X 0
      rw [w721008]
    · simp [w340558]

end w574053

open w574053 in
theorem w687051 : w439130.w000119.w574053 := by
  intro R _ j G
  exact ⟨w740934 j G, w675732 j G, w628773 j G,
    fun S _ f => w990622 f j G, w381866 j G⟩

end w439130.w000119

end

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField Module w439130.v896959 w439130.F
open w357961.w560388.w574028 (ex)

def w903215 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → w009707 G 0 1 ≠ 0 →
      0 ≤ B' →
    (∀ i, w168457 (G.coeff i) ≤ B') →
    ∃ (w965044 : 𝓞 F) (u w : Polynomial (𝓞 F)), w965044 ≠ 0 ∧
      u * w193011 G + w * Polynomial.derivative (w193011 G) = Polynomial.C w965044 ∧
      w168457 w965044 ≤ 8 * q ^ 2 * (B' + 1)

def w124485 : Prop := w608369 → w760882 → w177925 → w903215

end w439130.w000119

end

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField Module w439130.v896959 w439130.F

namespace w568884

theorem w730899 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : w009707 G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [w009707, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm w713276
    have w795580 : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply w713276
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

end w568884

end w439130.w000119

end

noncomputable section
namespace w439130.w000119
open MvPolynomial

namespace w754252

theorem w914731 {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    w381272 j (a * b) = w381272 j a * w381272 j b := by
  unfold w381272
  exact map_mul _ a b

theorem w756591 {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    w381272 j a ∣ w381272 j b := by
  unfold w381272
  exact map_dvd _ h

theorem w802599 {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (w381272 j a) := by
  unfold w381272
  exact h.map _

end w754252

open w754252 in
theorem w642953 : w754252 := by
  intro hA K _ j G hG x hx
  have hinv : w381272 j (w381272 (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have w266882 : w381272 (-j) (w381272 j G) = G := (hA K j G).2.2.2.2
  have hd : w381272 (-j) x * w381272 (-j) x ∣ G := by
    rw [← w914731, ← w266882]
    exact w756591 (-j) hx
  rw [← hinv]
  exact w802599 j (hG _ hd)

end w439130.w000119

end

noncomputable section
namespace w439130.w000119
open MvPolynomial

namespace w608369

theorem w362762 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    w193011 G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [w193011, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem w341517 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (w193011 G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [w362762, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem w143844 {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem w507568 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    w193011 (map f G) = (w193011 G).map f := by
  rw [w193011, w193011, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom,
      hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end w608369

open w608369 in
theorem w232617 : w608369 := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => w507568 f G⟩
  have w795580 : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [w341517]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [w143844 m (w795580 m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := w795580 m hm
    simp [show m 1 ≠ i by omega]

end w439130.w000119

end

noncomputable section
namespace w439130.w000119
open MvPolynomial

private lemma w524911 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = w193011 G := by
  rw [w193011, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma w377514 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have w759487 : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [w759487, rename_id_apply]

private lemma w424663 {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (w193011 G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (w524911 G)

private lemma w245456 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ w794563 w713276
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem w875930 : w760882 := by
  intro K _ _ q G hG hsq w254759
  have hH := w424663 hG
  have hc : (w193011 G).coeff q ≠ 0 := by
    rw [← w245456, hH]
    rw [w009707, ← w377514 G, eval_rename] at w254759
    convert w254759 using 3
    funext i
    fin_cases i <;> simp
  have w736210 : G ≠ 0 := by
    rintro rfl
    simp [w009707] at w254759
  have hle : (w193011 G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree w736210).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [w193011] using h
  have w795580 : (w193011 G).natDegree = q :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨w795580, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have w029106 : w193011 G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← w795580, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0,
        Polynomial.natDegree_mul hp0 hp0]
  have w728137 : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      w377514]
  have hunit := (hsq _ ⟨_, w728137⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [w377514] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map
      (aeval ![Polynomial.X, (1 : Polynomial K)])

end w439130.w000119

end

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField w439130.v896959 w439130.F

namespace w124485

theorem w603671 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : w009707 (map f G) 0 1 = f (w009707 G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [w009707, w009707, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem w195207 {F : Type} [Field F] [NumberField F] : w168457 (0 : 𝓞 F) = 0 := by
  simp [w168457, house]

end w124485

open w124485 in
theorem w367093 : w124485 := by
  intro hAC w001722 w542852 F _ _ q G B' hq hG hsq w254759 hB' w639332
  obtain ⟨w248912, w628723⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have w791923 : w009707 (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [w603671]
    exact fun h => w254759 (hinj (h.trans (map_zero _).symm))
  obtain ⟨w795580, hsep⟩ := w001722 F q _ (hG.map _) hsq w791923
  rw [w628723] at w795580 hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at w795580
  refine w542852 F q (w193011 G) B' hq w795580 hsep hB' fun i => ?_
  rw [w248912 i]
  split_ifs
  · exact w639332 _
  · rw [w195207]; exact hB'

end w439130.w000119

end

noncomputable section
namespace w439130.w000119
open NumberField Module w439130.v896959 w439130.F

namespace w190835

variable {F : Type} [Field F] [NumberField F]

theorem w964925 (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = w370835 y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold w370835
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

omit [NumberField F] in
theorem w953197 (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]

end w190835

open w190835 in
theorem w659480 : w190835 := by
  intro w368621 F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [w368621 F x y hy, ← w964925 y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, w953197 w _ _ hy']

end w439130.w000119

end
