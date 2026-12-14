import P.M83051

namespace w439130.w902588

open scoped Classical
open Polynomial IntermediateField

section w569116

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w797962 (hM : w458836) (hA : w290944) (P : w877358 k F) {n : ℤ} {a b : F}
    (h : P.v494659 n (a - b)) (hb : b ≠ 0) (w872332 : P.v121985 b < n) : a ≠ 0 ∧ P.v121985 a = P.v121985 b := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact hb (neg_eq_zero.mp h)
    · rw [P.v755959 hM] at h
      omega
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : P.v494659 (P.v121985 b + 1) a := Or.inr (by omega)
    have h2 : P.v494659 (P.v121985 b + 1) (a - b) := P.w826404 (by omega) h
    have h3 := P.w305260 hM hA h1 h2
    rw [sub_sub_cancel] at h3
    rcases h3 with h3 | h3
    · exact hb h3
    · omega
  · have h1 : P.v494659 (P.v121985 b) (a - b) := P.w826404 w872332.le h
    have h2 := hA k F P (P.v121985 b) _ _ h1 (Or.inr le_rfl)
    rw [sub_add_cancel] at h2
    exact (P.w428718 ha).mp h2

private theorem w656026 (hM : w458836) (P : w877358 k F) {ι : Type} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, x i ≠ 0) : P.v121985 (∏ i ∈ s, x i) = ∑ i ∈ s, P.v121985 (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.v976526 hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k F P _ _ (hx j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

private theorem w898232 (hM : w458836) (hA : w290944) (hP : w478370)
    (hW : w014210) (S : Finset (w877358 k F)) (Q : w877358 k F) :
    ∃ π : F, π ≠ 0 ∧ Q.v121985 π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.v121985 π = 0 := by
  obtain ⟨π, hπ⟩ := hW k F (insert Q S) (fun R => if R = Q then R.v901826 else 1)
    (fun R => if R = Q then 2 else 1)
  have hQ := hπ Q (Finset.mem_insert_self Q S)
  simp only [↓reduceIte] at hQ
  have w484628 := Q.w768506 hP
  obtain ⟨w452736, w899444⟩ := w797962 hM hA Q hQ (Q.w211839 hP) (by omega)
  refine ⟨π, w452736, w899444.trans w484628, fun Q' hQ' w713276 => ?_⟩
  have h := hπ Q' (Finset.mem_insert_of_mem hQ')
  simp only [w713276, ↓reduceIte] at h
  have h1 := Q'.v976526 hM
  rw [(w797962 hM hA Q' h one_ne_zero (by omega)).2, h1]

private theorem w046893 (hM : w458836) (hR : w420554) (hP : w478370)
    (P : w877358 k F) (W : ValuationSubring F) (hle : P.R ≤ W) (hW : W ≠ ⊤) : W = P.R := by
  by_contra w713276
  obtain ⟨a, w437021, w745873⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle (Ne.symm w713276))
  have ha0 : a ≠ 0 := fun h => w745873 (h ▸ P.R.zero_mem)
  have w459547 : P.v121985 a < 0 := by
    have h := (hR k F P a).not.mp w745873
    simp only [w877358.v494659, not_or, not_le] at h
    exact h.2
  have w038255 : P.v121985 P.v901826 = 1 := P.w768506 hP
  have w846707 : P.v901826 ≠ 0 := P.w211839 hP
  have hmem : ∀ x : F, x ≠ 0 → 0 ≤ P.v121985 x → x ∈ P.R :=
    fun x _ h => (hR k F P x).mpr (Or.inr h)
  have w064040 : ∀ n : ℕ, P.v901826 ^ n ∈ P.R := fun n =>
    hmem _ (pow_ne_zero _ w846707) (by rw [P.v182947 hM w846707, w038255]; positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -P.v121985 a := ⟨(-P.v121985 a).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hu0 : a * P.v901826 ^ (m + 1) ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ w846707)
  have w074567 : P.v121985 (a * P.v901826 ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ ha0 (pow_ne_zero _ w846707), P.v182947 hM w846707, w038255]
    omega
  have w457044 : (a * P.v901826 ^ (m + 1))⁻¹ ∈ P.R :=
    hmem _ (inv_ne_zero hu0) (by rw [P.w926864 hM hu0, w074567]; simp)
  have w132991 : P.v901826⁻¹ ∈ W := by
    have h : P.v901826⁻¹ = a * P.v901826 ^ m * (a * P.v901826 ^ (m + 1))⁻¹ := by
      field_simp
      ring
    rw [h]
    exact mul_mem (mul_mem w437021 (hle (w064040 _))) (hle w457044)
  apply hW
  rw [eq_top_iff]
  intro b _
  by_cases w055743 : b = 0
  · rw [w055743]
    exact W.zero_mem
  by_cases w994911 : 0 ≤ P.v121985 b
  · exact hle (hmem b w055743 w994911)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -P.v121985 b := ⟨(-P.v121985 b).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hbt : b * P.v901826 ^ j ∈ P.R :=
    hmem _ (mul_ne_zero w055743 (pow_ne_zero _ w846707))
      (by rw [hM k F P _ _ w055743 (pow_ne_zero _ w846707), P.v182947 hM w846707, w038255]; omega)
  have h : b = b * P.v901826 ^ j * P.v901826⁻¹ ^ j := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ w846707, one_pow, mul_one]
  rw [h]
  exact mul_mem (hle hbt) (pow_mem w132991 j)

end w569116

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F] [w030724 k E]

omit [w030724 k F] [w030724 k E] in
private theorem w788865 {P : w877358 k F} {Q : w877358 k E} (hQ : Q.v746011 F = P) (a : F) :
    a ∈ P.R ↔ algebraMap F E a ∈ Q.R := by
  subst hQ
  exact ValuationSubring.mem_comap

omit [w030724 k E] in
private theorem w992303 (hM : w458836) (hR : w420554) (hP : w478370)
    (P : w877358 k F) [Algebra P.R E] [IsScalarTower P.R F E] (f : E)
    (hf : ∀ Q : w877358 k E, Q.v746011 F = P → f ∈ Q.R) : IsIntegral P.R f := by
  by_contra hfi
  have w860469 : f ∉ (integralClosure P.R E).toSubring := fun h => hfi h
  obtain ⟨V, w433252, w118556⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn w860469
  have w102701 : ∀ a : F, a ∈ P.R → algebraMap F E a ∈ V := by
    intro a ha
    apply w433252
    have h : algebraMap F E a = algebraMap P.R E ⟨a, ha⟩ := by
      rw [IsScalarTower.algebraMap_apply P.R F E]
      rfl
    rw [h]
    exact isIntegral_algebraMap
  let Q : w877358 k E :=
    { R := V
      w329091 := fun c => by
        rw [IsScalarTower.algebraMap_apply k F E]
        exact w102701 _ (P.w329091 c)
      ne_top := fun h => w118556 (h ▸ ValuationSubring.mem_top f) }
  have hQ : Q.v746011 F = P := by
    apply w877358.w906786
    exact w046893 hM hR hP P _
      (fun a ha => ValuationSubring.mem_comap.mpr (w102701 a ha)) (v263973 Q)
  exact w118556 (hf Q hQ)

private theorem w271476 (hM : w458836) (hR : w420554) (hP : w478370)
    (w298347 : w898008) (P : w877358 k F) {f : E} (w029106 : f ≠ 0)
    (hf : ∀ Q : w877358 k E, Q.v746011 F = P → f ∈ Q.R) :
    0 ≤ P.v121985 (Algebra.norm F f) ∧
      ∀ Q : w877358 k E, Q.v746011 F = P → 0 < Q.v121985 f → 0 < P.v121985 (Algebra.norm F f) := by
  let : Algebra P.R E := ((algebraMap F E).comp (algebraMap P.R F)).toAlgebra
  have : IsScalarTower P.R F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : IsIntegral P.R f := w992303 hM hR hP P f hf
  have hxF : IsIntegral F f := hx.tower_top
  have w159613 : minpoly F f = (minpoly P.R f).map (algebraMap P.R F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hx
  have hcoeff : (minpoly F f).coeff 0 = algebraMap P.R F ((minpoly P.R f).coeff 0) := by
    rw [w159613, Polynomial.coeff_map]
  set c : F := algebraMap P.R F ((minpoly P.R f).coeff 0) with hc
  have hc0 : c ≠ 0 := by rw [← hcoeff]; exact minpoly.coeff_zero_ne_zero hxF w029106
  have hnorm : Algebra.norm F f =
      ((-1) ^ (minpoly F f).natDegree * c) ^ Module.finrank F⟮f⟯ E := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hxF,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hxF, minpoly_gen,
      adjoin.powerBasis_dim, hcoeff]
  have hm : 0 < Module.finrank F⟮f⟯ E := Module.finrank_pos
  have w997474 : ((-1 : F) ^ (minpoly F f).natDegree) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have w472461 : P.v121985 (Algebra.norm F f) = (Module.finrank F⟮f⟯ E : ℤ) * P.v121985 c := by
    rw [hnorm, P.v182947 hM (mul_ne_zero w997474 hc0), hM k F P _ _ w997474 hc0,
      P.v182947 hM (neg_ne_zero.mpr one_ne_zero), P.w007814 hM]
    ring
  have hcR : c ∈ P.R := ((minpoly P.R f).coeff 0).2
  have w251833 : 0 ≤ P.v121985 c := ((hR k F P c).mp hcR).resolve_left hc0
  refine ⟨by rw [w472461]; positivity, fun Q hQ hpos => ?_⟩
  set g : E := aeval f (minpoly P.R f).divX with hg
  have heq : f * g + algebraMap F E c = 0 := by
    have h := minpoly.aeval P.R f
    rw [← X_mul_divX_add (minpoly P.R f), map_add, map_mul, aeval_X, aeval_C,
      IsScalarTower.algebraMap_apply P.R F E] at h
    exact h
  have w939040 : g ∈ Q.R := by
    rw [hg, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply P.R F E]
    refine mul_mem ?_ (pow_mem ?_ _)
    · exact (w788865 hQ _).mp ((minpoly P.R f).divX.coeff i).2
    · exact hf Q hQ
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add, map_eq_zero_iff _ (algebraMap F E).injective] at heq
    exact hc0 heq
  have w189015 : 0 ≤ Q.v121985 g := ((hR k E Q g).mp w939040).resolve_left hg0
  have w613851 : algebraMap F E c = -(f * g) := by linear_combination heq
  have h1 : Q.v121985 (algebraMap F E c) = Q.v121985 f + Q.v121985 g := by
    rw [w613851, Q.v755959 hM, hM k E Q f g w029106 hg0]
  have h2 : Q.v121985 (algebraMap F E c) = (Q.w444202 F : ℤ) * P.v121985 c := by
    rw [w298347 k F E Q c hc0, hQ]
  have hcpos : 0 < P.v121985 c := by
    rcases w251833.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at h2
      omega
  rw [w472461]
  positivity

end Ext

theorem w425782 : w783817 := by
  intro hSR w298347 _ hM hA _ hR hP _ hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  refine ⟨S, hS, ?_⟩
  have w740481 : ∀ x y : E, x ≠ 0 → y ≠ 0 → P.v121985 (Algebra.norm F (x * y)) =
      P.v121985 (Algebra.norm F x) + P.v121985 (Algebra.norm F y) := fun x y hx hy => by
    rw [map_mul]
    exact hM k F P _ _ (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy)
  have w492248 : ∀ x : E, Algebra.norm F x⁻¹ = (Algebra.norm F x)⁻¹ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  have w764353 : ∀ (x : E) (n : ℤ), x ≠ 0 → P.v121985 (Algebra.norm F (x ^ n)) =
      n * P.v121985 (Algebra.norm F x) := fun x n hx => by
    rw [map_zpow' (Algebra.norm F) w492248, P.w674486 hM (Algebra.norm_ne_zero_iff.mpr hx)]
  have hreg : ∀ g : E, (∀ Q ∈ S, 0 ≤ Q.v121985 g) → ∀ Q : w877358 k E, Q.v746011 F = P → g ∈ Q.R :=
    fun g h Q hQ => (hR k E Q g).2 (Or.inr (h Q ((hS Q).1 hQ)))
  have hunit : ∀ u : E, u ≠ 0 → (∀ Q ∈ S, Q.v121985 u = 0) → P.v121985 (Algebra.norm F u) = 0 := by
    intro u hu h
    have h1 := (w271476 hM hR hP w298347 P hu
      (hreg u fun Q hQ => (h Q hQ).ge)).1
    have h2 := (w271476 hM hR hP w298347 P (inv_ne_zero hu)
      (hreg u⁻¹ fun Q hQ => by rw [Q.w926864 hM hu, h Q hQ]; rfl)).1
    rw [w492248, P.w926864 hM (Algebra.norm_ne_zero_iff.mpr hu)] at h2
    omega
  have hπ : ∀ Q ∈ S, ∃ π : E, π ≠ 0 ∧ Q.v121985 π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.v121985 π = 0 :=
    fun Q _ => w898232 hM hA hP hW S Q
  choose! π w452736 w237831 w790510 using hπ
  have w525868 : ∀ Q ∈ S, ∀ Q' ∈ S, Q'.v121985 (π Q) = if Q' = Q then 1 else 0 := by
    intro Q hQ Q' hQ'
    split_ifs with h
    · rw [h, w237831 Q hQ]
    · exact w790510 Q hQ Q' hQ' h
  have hc1 : ∀ Q ∈ S, 1 ≤ P.v121985 (Algebra.norm F (π Q)) := by
    intro Q hQ
    have := (w271476 hM hR hP w298347 P (w452736 Q hQ)
      (hreg _ fun Q' hQ' => by rw [w525868 Q hQ Q' hQ']; split_ifs <;> norm_num)).2 Q
      ((hS Q).2 hQ) (by rw [w237831 Q hQ]; norm_num)
    omega
  have w036682 : ∀ g : E, g ≠ 0 → P.v121985 (Algebra.norm F g) =
      ∑ Q ∈ S, Q.v121985 g * P.v121985 (Algebra.norm F (π Q)) := by
    intro g hg
    set w : E := ∏ Q ∈ S, π Q ^ Q.v121985 g with hw
    have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q hQ => zpow_ne_zero _ (w452736 Q hQ)
    have w823039 : ∀ Q' ∈ S, Q'.v121985 w = Q'.v121985 g := by
      intro Q' hQ'
      rw [hw, w656026 hM Q' S _ fun Q hQ => zpow_ne_zero _ (w452736 Q hQ)]
      rw [Finset.sum_eq_single Q']
      · rw [Q'.w674486 hM (w452736 Q' hQ'), w237831 Q' hQ', mul_one]
      · intro Q hQ w713276
        rw [Q'.w674486 hM (w452736 Q hQ), w790510 Q hQ Q' hQ' (Ne.symm w713276), mul_zero]
      · intro h; exact absurd hQ' h
    have hu0 : g * w⁻¹ ≠ 0 := mul_ne_zero hg (inv_ne_zero hw0)
    have hu : P.v121985 (Algebra.norm F (g * w⁻¹)) = 0 := by
      refine hunit _ hu0 fun Q' hQ' => ?_
      rw [hM k E Q' _ _ hg (inv_ne_zero hw0), Q'.w926864 hM hw0, w823039 Q' hQ']
      ring
    have w731111 : P.v121985 (Algebra.norm F g) = P.v121985 (Algebra.norm F (g * w⁻¹ * w)) := by
      rw [inv_mul_cancel_right₀ hw0]
    rw [w731111, w740481 _ _ hu0 hw0, hu, zero_add, hw, map_prod,
      w656026 hM P S _ fun Q hQ => Algebra.norm_ne_zero_iff.mpr (zpow_ne_zero _ (w452736 Q hQ))]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    exact w764353 _ _ (w452736 Q hQ)
  set t : F := P.v901826 with ht
  have w038255 : P.v121985 t = 1 := P.w768506 hP
  have w846707 : t ≠ 0 := P.w211839 hP
  have w351318 : ∀ Q ∈ S, Q.v121985 (algebraMap F E t) = Q.w444202 F := by
    intro Q hQ
    rw [w298347 k F E Q t w846707, (hS Q).2 hQ, w038255, mul_one]
  have w092302 : ∀ Q ∈ S, 0 < Q.w444202 F := by
    intro Q hQ
    by_contra h0
    have w918091 : Q.w444202 F = 0 := by omega
    have w472461 : Q.v121985 (algebraMap F E t) = 0 := by rw [w351318 Q hQ, w918091]; rfl
    have hmem : algebraMap F E t⁻¹ ∈ Q.R := by
      rw [map_inv₀]
      refine (hR k E Q _).2 (Or.inr ?_)
      rw [Q.w926864 hM ((_root_.map_ne_zero _).mpr w846707), w472461]; rfl
    have hP' := (hR k F P t⁻¹).1 ((w788865 ((hS Q).2 hQ) t⁻¹).2 hmem)
    rcases hP' with h | h
    · exact inv_ne_zero w846707 h
    · rw [P.w926864 hM w846707, w038255] at h; omega
  have w795580 := w036682 (algebraMap F E t) ((_root_.map_ne_zero _).mpr w846707)
  rw [Algebra.norm_algebraMap, P.v182947 hM w846707, w038255, mul_one] at w795580
  have hsum' : ∑ Q ∈ S, (Q.w444202 F : ℤ) * (P.v121985 (Algebra.norm F (π Q)) - 1) = 0 := by
    have h1 : ((∑ Q ∈ S, Q.w444202 F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by rw [hsum]
    push_cast at h1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h1, w795580]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun Q hQ => by rw [w351318 Q hQ]
  have hc : ∀ Q ∈ S, P.v121985 (Algebra.norm F (π Q)) = 1 := by
    intro Q hQ
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ =>
      mul_nonneg (by positivity) (sub_nonneg.mpr (hc1 Q hQ))).1 hsum' Q hQ
    rcases mul_eq_zero.1 h with h | h
    · have := w092302 Q hQ; omega
    · omega
  rw [w036682 f hf]
  exact Finset.sum_congr rfl fun Q hQ => by rw [hc Q hQ, mul_one]

end w439130.w902588
