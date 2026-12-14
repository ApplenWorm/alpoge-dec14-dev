import P.M90662

noncomputable section

namespace w439130.w705092.w897473

open NumberField Height Module Polynomial
open v746865
open w439130.w705092.v746865

namespace w903095

def w798461 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one₀ hx (w.1.nonneg y) hy
  one_mem' := by simp
  add_mem' {x y} hx hy := (w.add_le x y).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa [map_neg_eq_map] using hx

lemma w439223 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (P : F[X]) :
    P ∈ lifts (w798461 w).subtype ↔ ∀ i, w (P.coeff i) ≤ 1 := by
  rw [lifts_iff_coeff_lifts]
  refine forall_congr' fun i => ⟨?_, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rintro ⟨y, hy⟩
  rw [← hy]
  exact y.2

lemma w568194 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (p r : F) (hp : w p ≤ 1)
    (hr : w r ≤ 1) : C p * X + C r ∈ lifts (w798461 w).subtype :=
  add_mem (mul_mem (C_mem_lifts (w798461 w).subtype ⟨p, hp⟩) (X_mem_lifts _))
    (C_mem_lifts (w798461 w).subtype ⟨r, hr⟩)

lemma w713358 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (Φ : MvPolynomial (Fin 2) F) (hΦ : ∀ n, w (Φ.coeff n) ≤ 1) (x : Fin 2 → F[X])
    (hx : ∀ i, x i ∈ lifts (w798461 w).subtype) :
    MvPolynomial.aeval x Φ ∈ lifts (w798461 w).subtype := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine sum_mem fun n _ => mul_mem ?_ (prod_mem fun i _ => pow_mem (hx i) _)
  rw [Polynomial.algebraMap_eq]
  exact C_mem_lifts (w798461 w).subtype ⟨_, hΦ n⟩

lemma v259204 {F K : Type} [Field F] [Field K] [Algebra F K] (Φ : MvPolynomial (Fin 2) F)
    (U V : F[X]) : (MvPolynomial.aeval ![U, V] Φ).map (algebraMap F K) =
      MvPolynomial.eval₂ ((C : K →+* K[X]).comp (algebraMap F K))
        ![U.map (algebraMap F K), V.map (algebraMap F K)] Φ := by
  have h := MvPolynomial.eval₂_comp_left (Polynomial.mapRingHom (algebraMap F K))
    (algebraMap F F[X]) ![U, V] Φ
  have e1 : (Polynomial.mapRingHom (algebraMap F K)).comp (algebraMap F F[X]) =
      (C : K →+* K[X]).comp (algebraMap F K) := by
    ext x; simp
  have e2 : (Polynomial.mapRingHom (algebraMap F K)) ∘ ![U, V] =
      ![U.map (algebraMap F K), V.map (algebraMap F K)] := by
    ext1 i; fin_cases i <;> simp
  rw [e1, e2] at h
  rw [MvPolynomial.aeval_def]
  exact h

lemma w760788 {F K : Type} [Field F] [Field K] [Algebra F K] (P : F[X]) (d : ℕ) (l : K)
    (β : Fin d → K) (hP : P.map (algebraMap F K) = C l * ∏ i, (X - C (β i))) (U V : K[X]) :
    MvPolynomial.eval₂ ((C : K →+* K[X]).comp (algebraMap F K)) ![U, V] (P.homogenize d) =
      C l * ∏ i, (U - C (β i) * V) := by
  rw [← MvPolynomial.eval₂_map, ← Polynomial.homogenize_map, hP, Polynomial.homogenize_C_mul]
  have h1 := Polynomial.homogenize_finsetProd (s := Finset.univ)
    (p := fun i => X - C (β i)) (n := fun _ => 1) (by intro i _; simp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  rw [h1]
  simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_prod, Polynomial.homogenize_sub,
    Polynomial.homogenize_X one_ne_zero]

lemma w574149 {F K : Type} [Field F] [Field K] [Algebra F K] (f : F[X]) (hm : f.Monic)
    (hs : (f.map (algebraMap F K)).Splits) :
    ∃ α : Fin f.natDegree → K, f.map (algebraMap F K) = ∏ i, (X - C (α i)) := by
  have hinj : Function.Injective (algebraMap F K) := (algebraMap F K).injective
  have w795580 : (f.map (algebraMap F K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  obtain ⟨l, hl⟩ : ∃ l : List K, (l : Multiset K) = (f.map (algebraMap F K)).roots :=
    ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = f.natDegree := by
    rw [← w795580, hs.natDegree_eq_card_roots, ← hl, Multiset.coe_card]
  refine ⟨fun i => l[(Fin.cast hlen.symm i : Fin l.length)], ?_⟩
  conv_lhs => rw [hs.eq_prod_roots]
  rw [(hm.map _).leadingCoeff, C_1, one_mul]
  rw [← hl, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr hlen) _ _ (fun i => rfl)

lemma w004690 {K : Type} [Field K] (x β P R Q U : K) :
    C x * ((C P * X + C R) - C β * (C Q * X + C U)) =
      C (x * P - x * β * Q) * X + C (x * R - x * β * U) := by
  simp only [map_sub, map_mul]; ring

lemma w344939 {K : Type} [Field K] (k P R α : K) :
    C k * ((C P * X + C R) - C α) = C (k * P) * X + C (k * R - k * α) := by
  simp only [map_sub, map_mul]; ring

lemma w886909 {K : Type} [Field K] (x y : K) (hx : x ≠ 0) :
    C x * X + C y = C x * (X - C (-y / x)) := by
  rw [mul_sub, ← C_mul, show x * (-y / x) = -y by field_simp]
  simp [sub_eq_add_neg]

lemma w207523 {K : Type} [Field K] {d : ℕ} (l : Fin d → K) :
    ∏ i, ∏ j ∈ Finset.Ioi i, (l i * l j) = ∏ i, l i ^ (d - 1) := by
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_comm' (t' := (Finset.univ : Finset (Fin d))) (s' := fun j => Finset.Iio j)
    (by intro i j; simp)]
  simp_rw [Finset.prod_const, ← Finset.prod_mul_distrib, ← pow_add]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.card_Ioi, Fin.card_Iio]
  congr 1
  have := i.isLt
  omega

lemma w826781 {K : Type} [Field K] {d : ℕ} (l : Fin d → K) :
    ∏ i, ∏ j ∈ Finset.Ioi i, (l i * l j) ^ 2 = (∏ i, l i) ^ (2 * d - 2) := by
  calc ∏ i, ∏ j ∈ Finset.Ioi i, (l i * l j) ^ 2
      = (∏ i, ∏ j ∈ Finset.Ioi i, (l i * l j)) ^ 2 := by simp [Finset.prod_pow]
    _ = (∏ i, l i ^ (d - 1)) ^ 2 := by rw [w207523]
    _ = (∏ i, l i) ^ (2 * d - 2) := by
        rw [Finset.prod_pow, ← pow_mul]
        congr 1
        omega

lemma w629752 {K : Type} [Field K] {d : ℕ} (A δ : K) (z α β : Fin d → K)
    (hz : ∀ i, z i ≠ 0) (hβ : ∀ i j, β i - β j = (α i - α j) * δ / (z i * z j)) :
    (A * ∏ i, z i) ^ (2 * d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (β i - β j) ^ 2 =
      A ^ (2 * d - 2) *
        ((∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2) *
          ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, δ ^ 2) := by
  have hP0 : (∏ i, z i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hz i
  have hP : (∏ i, z i) ^ (2 * d - 2) ≠ 0 := pow_ne_zero _ hP0
  have e1 : ∏ i, ∏ j ∈ Finset.Ioi i, (β i - β j) ^ 2 =
      (∏ i, ∏ j ∈ Finset.Ioi i, ((α i - α j) * δ) ^ 2) / (∏ i, z i) ^ (2 * d - 2) := by
    simp_rw [hβ, div_pow, Finset.prod_div_distrib]
    rw [w826781]
  have e2 : ∏ i, ∏ j ∈ Finset.Ioi i, ((α i - α j) * δ) ^ 2 =
      (∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2) *
        ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, δ ^ 2 := by
    simp_rw [mul_pow, Finset.prod_mul_distrib]
  rw [e1, e2, mul_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hP]

lemma v915987 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a b c e : F)
    (w557112 : a * e - b * c ≠ 0) :
    ∃ p q r u l : F, w p ≤ 1 ∧ w q ≤ 1 ∧ w r ≤ 1 ∧ w u ≤ 1 ∧ l ≠ 0 ∧
      a * p + b * q = l * (a * e - b * c) ∧ c * p + e * q = 0 ∧ c * r + e * u = l⁻¹ := by
  rcases le_total (w c) (w e) with hce | hce
  · have he : e ≠ 0 := by
      rintro rfl
      have hc : c = 0 := by
        by_contra hc
        have := (FinitePlace.pos_iff (w := w)).mpr hc
        simp at hce
        linarith
      apply w557112; simp [hc]
    refine ⟨1, -c / e, 0, 1, e⁻¹, by simp, ?_, by simp, by simp, inv_ne_zero he,
      by field_simp; ring, by field_simp; ring, by simp⟩
    rw [map_div₀, map_neg_eq_map]
    exact div_le_one_of_le₀ hce ((FinitePlace.pos_iff (w := w)).mpr he).le
  · have hc : c ≠ 0 := by
      rintro rfl
      have he : e = 0 := by
        by_contra he
        have := (FinitePlace.pos_iff (w := w)).mpr he
        simp at hce
        linarith
      apply w557112; simp [he]
    refine ⟨-e / c, 1, -1, 0, -c⁻¹, ?_, by simp, by simp, by simp, by simpa using hc,
      by field_simp; ring, by field_simp; ring, by simp⟩
    rw [map_div₀, map_neg_eq_map]
    exact div_le_one_of_le₀ hce ((FinitePlace.pos_iff (w := w)).mpr hc).le

lemma w949261 {F : Type} [Field F] [NumberField F] (m : ℕ) (f : F[X]) (hdisc : f.discr ≠ 0) :
    {w | ¬ w354212 m f w}.Finite := by
  have key : ∀ w : FinitePlace F, (∀ i, w (f.coeff i) ≤ 1) → w f.discr = 1 →
      w354212 m f w := by
    intro w h1 h2
    refine ⟨1, 0, 0, 1, 1, f, by simp, ?_, rfl, h1, h2⟩
    simp
  have hfin : ((⋃ i ∈ (f.support : Set ℕ), Function.mulSupport fun w : FinitePlace F =>
      w (f.coeff i)) ∪ Function.mulSupport fun w : FinitePlace F => w f.discr).Finite := by
    refine Set.Finite.union (Set.Finite.biUnion f.support.finite_toSet fun i hi => ?_) ?_
    · exact FinitePlace.hasFiniteMulSupport (mem_support_iff.mp (Finset.mem_coe.mp hi))
    · exact FinitePlace.hasFiniteMulSupport hdisc
  refine hfin.subset fun w hw => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or, not_exists,
    not_not] at hc
  refine hw (key w (fun i => ?_) hc.2)
  by_cases hi : f.coeff i = 0
  · simp [hi]
  · exact (hc.1 i (Finset.mem_coe.mpr (mem_support_iff.mpr hi))).le

lemma v044035 (hD : w056826) {F : Type} [Field F] [NumberField F] (m : ℕ) (f : F[X])
    (w295639 : f.Monic) (w424745 : m ∣ f.natDegree) (w : FinitePlace F) (a b c e s : F) (g : F[X])
    (w557112 : a * e - b * c ≠ 0)
    (hg : g = C (s ^ m) * MvPolynomial.aeval ![C a * X + C b, C c * X + C e]
      (f.homogenize f.natDegree))
    (hgd : g.natDegree = f.natDegree) (hgi : ∀ i, w (g.coeff i) ≤ 1) (w003901 : w g.discr = 1)
    (hpos : 0 < f.natDegree) :
    ∃ (a b t : F) (g : F[X]), a ≠ 0 ∧ t ≠ 0 ∧
      g = C (t ^ m / a ^ f.natDegree) * f.comp (C a * X + C b) ∧ (∀ i, w (g.coeff i) ≤ 1) ∧
        w g.discr = 1 := by
  obtain ⟨p, q, r, u, l, hp, hq, hr, hu, hl, h1, h2, h3⟩ := v915987 w a b c e w557112
  set d := f.natDegree with hd
  set D := a * e - b * c with w134855
  set B := a * r + b * u with w332491
  have hm0 : m ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at w424745; omega
  have hg0 : g ≠ 0 := by rintro rfl; rw [natDegree_zero] at hgd; omega
  have hs : s ≠ 0 := by
    rintro rfl; apply hg0; rw [hg, zero_pow hm0, map_zero, zero_mul]
  have ha' : l ^ 2 * D ≠ 0 := mul_ne_zero (pow_ne_zero _ hl) w557112
  have ht : s * (l * D) ^ (d / m) ≠ 0 :=
    mul_ne_zero hs (pow_ne_zero _ (mul_ne_zero hl w557112))
  have htm : (s * (l * D) ^ (d / m)) ^ m / (l ^ 2 * D) ^ d = s ^ m * l⁻¹ ^ d := by
    rw [mul_pow, ← pow_mul, Nat.div_mul_cancel w424745, div_eq_iff (pow_ne_zero _ ha'), mul_assoc,
      ← mul_pow]
    congr 2
    rw [pow_two, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
  set g' := C ((s * (l * D) ^ (d / m)) ^ m / (l ^ 2 * D) ^ d) *
    f.comp (C (l ^ 2 * D) * X + C (l * B)) with hg'
  set h := MvPolynomial.aeval ![C p * X + C r, C q * X + C u] (g.homogenize d) with hh
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have : FaithfulSMul F (AlgebraicClosure F) :=
    (faithfulSMul_iff_algebraMap_injective F _).mpr (algebraMap F (AlgebraicClosure F)).injective
  obtain ⟨α, hα⟩ := w574149 (K := AlgebraicClosure F) f w295639 (IsAlgClosed.splits _)
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hinj : Function.Injective ι := ι.injective
  obtain ⟨x, w099048⟩ : ∃ x : Fin d → AlgebraicClosure F, ∀ i, x i = ι a - α i * ι c :=
    ⟨_, fun _ => rfl⟩
  have w745081 : ∀ (y z : F), (C y * X + C z : F[X]).map ι = C (ι y) * X + C (ι z) := by
    intro y z; simp
  have w333139 : g.map ι = C (ι (s ^ m)) * ∏ i, (C (x i) * X + C (ι b - α i * ι e)) := by
    rw [hg, Polynomial.map_mul, map_C, v259204, w745081, w745081,
      w760788 f d 1 α (by rw [hα, C_1, one_mul])]
    rw [C_1, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [w099048]
    simp only [map_sub, map_mul]
    ring
  have hx : ∀ i, x i ≠ 0 := by
    have w639332 := congrArg (fun P => P.coeff d) w333139
    have w728137 : (∏ i, (C (x i) * X + C (ι b - α i * ι e))).coeff d = ∏ i, x i := by
      have := coeff_prod_of_natDegree_le (s := Finset.univ)
        (fun i => C (x i) * X + C (ι b - α i * ι e)) 1 (fun i _ => natDegree_linear_le)
      simpa using this
    simp only [coeff_map, coeff_C_mul, w728137] at w639332
    have hlc : g.coeff d ≠ 0 := by
      rw [← hgd]; exact leadingCoeff_ne_zero.mpr hg0
    have : ι (s ^ m) * (∏ i, x i) ≠ 0 := by
      rw [← w639332]; exact (map_ne_zero ι).mpr hlc
    intro i
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul this) i (Finset.mem_univ _)
  obtain ⟨β, w499597⟩ : ∃ β : Fin d → AlgebraicClosure F,
      ∀ i, β i = -(ι b - α i * ι e) / x i :=
    ⟨_, fun _ => rfl⟩
  have w294734 : g.map ι = C (ι (s ^ m) * ∏ i, x i) * ∏ i, (X - C (β i)) := by
    rw [w333139, C_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [w499597, w886909 _ _ (hx i)]
  have hmonic : ∀ γ : Fin d → AlgebraicClosure F, (∏ i, (X - C (γ i))).Monic := fun γ =>
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have w644990 : ι g.leadingCoeff = ι (s ^ m) * ∏ i, x i := by
    rw [← leadingCoeff_map_of_injective hinj, w294734, leadingCoeff_mul, leadingCoeff_C,
      (hmonic β).leadingCoeff, mul_one]
  have w939040 : w905247 g β := by
    show g.map ι = C (ι g.leadingCoeff) * _
    rw [w644990]; exact w294734
  have hβ : ∀ i j, β i - β j = (α i - α j) * ι D / (x i * x j) := by
    intro i j
    rw [w499597, w499597, div_sub_div _ _ (hx i) (hx j)]
    congr 1
    rw [w099048, w099048, w134855]
    simp only [map_sub, map_mul]
    ring
  have hk : ι l⁻¹ * ι l = 1 := by rw [← map_mul, inv_mul_cancel₀ hl, map_one]
  have e1 : ι a * ι p + ι b * ι q = ι l * ι D := by
    simpa only [map_add, map_mul] using congrArg ι h1
  have e2 : ι c * ι p + ι e * ι q = 0 := by
    simpa only [map_add, map_mul, map_zero] using congrArg ι h2
  have w694113 : ι c * ι r + ι e * ι u = ι l⁻¹ := by
    simpa only [map_add, map_mul] using congrArg ι h3
  have eB : ι a * ι r + ι b * ι u = ι B := by
    rw [w332491]; simp only [map_add, map_mul]
  have w382148 : h.map ι =
      C (ι (s ^ m)) * ∏ i, (C (ι l * ι D) * X + C (ι B - ι l⁻¹ * α i)) := by
    rw [hh, v259204, w745081, w745081, w760788 g d _ β w294734, C_mul, map_prod, mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have w332909 : x i * β i = α i * ι e - ι b := by
      rw [w499597, mul_div_assoc', mul_div_cancel_left₀ _ (hx i)]; ring
    rw [w004690]
    have w456038 : x i * ι p - x i * β i * ι q = ι l * ι D := by
      rw [w099048] at w332909 ⊢; linear_combination e1 - α i * e2 - ι q * w332909
    have w475049 : x i * ι r - x i * β i * ι u = ι B - ι l⁻¹ * α i := by
      rw [w099048] at w332909 ⊢; linear_combination eB - α i * w694113 - ι u * w332909
    rw [w456038, w475049]
  have hcst : C (ι ((s * (l * D) ^ (d / m)) ^ m / (l ^ 2 * D) ^ d)) =
      C (ι (s ^ m)) * ∏ _i : Fin d, C (ι l⁻¹) := by
    rw [htm, map_mul, C_mul, Fin.prod_const, ← C_pow, ← map_pow]
  have w274783 : g'.map ι =
      C (ι (s ^ m)) * ∏ i, (C (ι l * ι D) * X + C (ι B - ι l⁻¹ * α i)) := by
    rw [hg', Polynomial.map_mul, map_C, Polynomial.map_comp, w745081, hα, Polynomial.prod_comp,
      hcst, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sub_comp, X_comp, C_comp, w344939]
    have w456038 : ι l⁻¹ * ι (l ^ 2 * D) = ι l * ι D := by
      simp only [map_mul, map_pow]; linear_combination ι l * ι D * hk
    have w475049 : ι l⁻¹ * ι (l * B) - ι l⁻¹ * α i = ι B - ι l⁻¹ * α i := by
      simp only [map_mul]; linear_combination ι B * hk
    rw [w456038, w475049]
  have w922449 : h = g' := map_injective ι hinj (w382148.trans w274783.symm)
  have hint : ∀ i, w (g'.coeff i) ≤ 1 := by
    rw [← w922449]
    refine (w439223 w h).mp (w713358 w _ (fun n => ?_) _ (fun i => ?_))
    · rw [Polynomial.coeff_homogenize]
      split_ifs
      · exact hgi _
      · simp
    · fin_cases i
      · simpa using w568194 w p r hp hr
      · simpa using w568194 w q u hq hu
  obtain ⟨γ, w228540⟩ : ∃ γ : Fin d → AlgebraicClosure F,
      ∀ i, γ i = -(ι B - ι l⁻¹ * α i) / (ι l * ι D) := ⟨_, fun _ => rfl⟩
  have w970660 : ι l * ι D ≠ 0 := mul_ne_zero ((map_ne_zero ι).mpr hl) ((map_ne_zero ι).mpr w557112)
  have w657407 : g'.map ι =
      C (ι (s ^ m) * ∏ _i : Fin d, (ι l * ι D)) * ∏ i, (X - C (γ i)) := by
    rw [w274783, C_mul (a := ι (s ^ m)), map_prod, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [w228540, w886909 _ _ w970660]
  have w860110 : ι g'.leadingCoeff = ι (s ^ m) * ∏ _i : Fin d, (ι l * ι D) := by
    rw [← leadingCoeff_map_of_injective hinj, w657407, leadingCoeff_mul, leadingCoeff_C,
      (hmonic γ).leadingCoeff, mul_one]
  have w568271 : g' ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero, map_zero] at w860110
    exact (mul_ne_zero ((map_ne_zero ι).mpr (pow_ne_zero _ hs))
      (Finset.prod_ne_zero_iff.mpr fun i _ => w970660)) w860110.symm
  have w418684 : w905247 g' γ := by
    show g'.map ι = C (ι g'.leadingCoeff) * _
    rw [w860110]; exact w657407
  have hγ : ∀ i j, γ i - γ j = (α i - α j) * ι D / ((ι l * ι D) * (ι l * ι D)) := by
    intro i j
    rw [w228540, w228540, div_sub_div _ _ w970660 w970660]
    congr 1
    linear_combination (α i - α j) * ι D * hk
  have w375690 := (hD F (AlgebraicClosure F) g d β hg0 w939040).2
  have w245804 := (hD F (AlgebraicClosure F) g' d γ w568271 w418684).2
  rw [← hι] at w375690 w245804
  have heq : ι g'.discr = ι g.discr := by
    rw [w375690, w245804, w644990, w860110, w629752 _ _ _ α β hx hβ,
      w629752 _ _ (fun _ => ι l * ι D) α γ (fun _ => w970660) hγ]
  refine ⟨l ^ 2 * D, l * B, s * (l * D) ^ (d / m), g', ha', ht, hg', hint, ?_⟩
  rw [hinj heq]; exact w003901

end w903095

theorem w903095 : w105111 := by
  intro hD F _ _ m f w295639 w424745 hdisc
  refine ⟨w903095.w949261 m f hdisc, fun w hw => ?_⟩
  obtain ⟨a, b, c, e, s, g, w557112, hg, hgd, hgi, w003901⟩ := hw
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · have hf1 : f = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      have : f.coeff 0 = 1 := by
        have := w295639.leadingCoeff; rwa [leadingCoeff, h0] at this
      rw [this, C_1]
    refine ⟨1, 0, 1, C ((1 : F) ^ m / 1 ^ f.natDegree) * f.comp (C 1 * X + C 0), one_ne_zero,
      one_ne_zero, rfl, fun i => ?_, ?_⟩
    · simp only [hf1, one_comp, one_pow, div_one, map_one, one_mul, coeff_one]
      split_ifs <;> simp
    · simp only [hf1, one_comp, one_pow, div_one, map_one, one_mul]
      rw [← C_1, discr_C, map_one]
  · exact w903095.v044035 hD m f w295639 w424745 w a b c e s g w557112 hg hgd hgi w003901 hpos

end w439130.w705092.w897473
