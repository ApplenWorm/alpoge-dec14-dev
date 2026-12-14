module
public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace w948294

def w581921 {K : Type*} [Field K] (S T : Subring K) (z : K) : Prop := ∃ b ∈ S, b ≠ 0 ∧ b * z ∈ T

section w581921
variable {K : Type*} [Field K] {S T : Subring K}

theorem w581921.v850030 {z : K} (h : z ∈ T) : w581921 S T z :=
  ⟨1, S.one_mem, one_ne_zero, by simpa using h⟩

theorem w581921.mono {S' T' : Subring K} (hS : S ≤ S') (hT : T ≤ T') {z : K} (h : w581921 S T z) :
    w581921 S' T' z := by
  obtain ⟨b, hb, w055743, hbz⟩ := h
  exact ⟨b, hS hb, w055743, hT hbz⟩

theorem w581921.add (hST : S ≤ T) {z w : K} (hz : w581921 S T z) (hw : w581921 S T w) :
    w581921 S T (z + w) := by
  obtain ⟨b, hb, w055743, hbz⟩ := hz
  obtain ⟨c, hc, hc0, w351557⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero w055743 hc0, ?_⟩
  have e : b * c * (z + w) = c * (b * z) + b * (c * w) := by ring
  rw [e]
  exact T.add_mem (T.mul_mem (hST hc) hbz) (T.mul_mem (hST hb) w351557)

theorem w581921.mul {z w : K} (hz : w581921 S T z) (hw : w581921 S T w) :
    w581921 S T (z * w) := by
  obtain ⟨b, hb, w055743, hbz⟩ := hz
  obtain ⟨c, hc, hc0, w351557⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero w055743 hc0, ?_⟩
  have e : b * c * (z * w) = (b * z) * (c * w) := by ring
  rw [e]
  exact T.mul_mem hbz w351557

theorem w581921.v308409 {z : K} (hz : w581921 S S z) : w581921 S S z⁻¹ := by
  obtain ⟨b, hb, w055743, hbz⟩ := hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact w581921.v850030 (by simp)
  · refine ⟨b * z, hbz, mul_ne_zero w055743 h0, ?_⟩
    rwa [mul_assoc, mul_inv_cancel₀ h0, mul_one]

theorem w581921.v735358 (hST : S ≤ T) {ι : Type*} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, w581921 S T (g i)) : ∃ b ∈ S, b ≠ 0 ∧ ∀ i ∈ s, b * g i ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨b, hb, w055743, hbs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨c, hc, hc0, hcj⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨c * b, S.mul_mem hc hb, mul_ne_zero hc0 w055743, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_comm c b, mul_assoc]
      exact T.mul_mem (hST hb) hcj
    · rw [mul_assoc]
      exact T.mul_mem (hST hc) (hbs i hi)

end w581921

section Indep
variable {f : w260135}

theorem w608775 (hd : 1 ≤ f.natDegree) {a : w260135} (h : a.comp f = 0) : a = 0 := by
  rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
  · exact h
  · have := congrArg natDegree h
    rw [natDegree_C] at this
    omega

theorem w201942 (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : Fin f.natDegree → w260135)
    (h : ∑ j, (a j).comp f * X ^ (j : ℕ) = 0) : ∀ j, a j = 0 := by
  classical
  by_contra w713276
  push Not at w713276
  have hs : (Finset.univ.filter (fun j => a j ≠ 0)).Nonempty := by
    obtain ⟨j, hj⟩ := w713276
    exact ⟨j, by simp [hj]⟩
  obtain ⟨w271445, hj0, hmax⟩ := (Finset.univ.filter (fun j => a j ≠ 0)).exists_max_image
    (fun j => (a j).natDegree * f.natDegree + j) hs
  have w853608 : a w271445 ≠ 0 := (Finset.mem_filter.1 hj0).2
  have w795580 : ∀ j, a j ≠ 0 →
      ((a j).comp f * X ^ (j : ℕ)).natDegree = (a j).natDegree * f.natDegree + j := by
    intro j hj
    have hc : (a j).comp f ≠ 0 := fun h' => hj (w608775 hd h')
    rw [natDegree_mul_X_pow _ hc, natDegree_comp]
  have w245098 : ∀ (n : ℕ) (j : Fin f.natDegree), (n * f.natDegree + j) % f.natDegree = j := by
    intro n j
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have key := congrArg (fun p => p.coeff ((a w271445).natDegree * f.natDegree + w271445)) h
  simp only [finsetSum_coeff, coeff_zero] at key
  rw [Finset.sum_eq_single w271445] at key
  · rw [coeff_mul_X_pow, ← natDegree_comp] at key
    have hlc : ((a w271445).comp f).leadingCoeff = (a w271445).leadingCoeff := by
      rw [leadingCoeff_comp (by omega), hf.leadingCoeff, one_pow, mul_one]
    have h0 : (a w271445).leadingCoeff = 0 := by rw [← hlc]; exact key
    exact w853608 (leadingCoeff_eq_zero.1 h0)
  · intro j _ hj
    by_cases haj : a j = 0
    · simp [haj]
    · apply coeff_eq_zero_of_natDegree_lt
      rw [w795580 j haj]
      have h1 := hmax j (by simp [haj])
      have h2 : (a j).natDegree * f.natDegree + j ≠ (a w271445).natDegree * f.natDegree + w271445 := by
        intro heq
        apply hj
        ext
        have := congrArg (· % f.natDegree) heq
        simp only [w245098] at this
        exact this
      omega
  · simp

end Indep

section Setup
variable (f : w260135)

def w711283 : Subring E := ((algebraMap w260135 E).comp ((compRingHom f).comp (mapRingHom C))).range

def w352809 : Subring E := ((algebraMap w260135 E).comp (compRingHom f)).range

def w782830 : Subring E := (algebraMap w260135 E).range

theorem w054636 : w711283 f ≤ w352809 f := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.map C, rfl⟩

theorem w410817 : w352809 f ≤ w782830 := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.comp f, rfl⟩

theorem w561570 : w711283 f ≤ w782830 :=
  (w054636 f).trans (w410817 f)

theorem w467144 (q : ℚ) : algebraMap w260135 E (C (C q)) = algebraMap ℚ E q := by
  exact RingHom.congr_fun (RingHom.ext_rat ((algebraMap w260135 E).comp ((C : ℚ[X] →+* w260135).comp C))
    (algebraMap ℚ E)) q

theorem w156780 {z : E} (hz : z ∈ w711283 f) : z ∈ ℚ⟮ι f⟯ := by
  obtain ⟨r, rfl⟩ := hz
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    simp only [RingHom.comp_apply, coe_mapRingHom, map_monomial, coe_compRingHom, monomial_comp,
      map_mul, map_pow]
    refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self ℚ (ι f)) n)
    rw [w467144]
    exact IntermediateField.algebraMap_mem _ q

theorem w256714 {z : E} (hz : z ∈ ℚ⟮ι f⟯) : w581921 (w711283 f) (w711283 f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact w581921.v850030 ⟨X, by simp [ι]⟩
  | algebraMap q => exact w581921.v850030 ⟨C q, by simp [w467144]⟩
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.v308409
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem w336926 {z : E} (hz : z ∈ IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}) :
    w581921 (w352809 f) (w352809 f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact w581921.v850030 ⟨C X, by simp [ι]⟩
  | algebraMap q =>
    exact (w256714 f q.2).mono (w054636 f) (w054636 f)
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.v308409
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem w179342 {z : E} (hz : z ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X}) :
    w581921 (w711283 f) w782830 z := by
  induction hz using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with rfl | rfl
    · exact w581921.v850030 ⟨C X, rfl⟩
    · exact w581921.v850030 ⟨X, rfl⟩
  | algebraMap q => exact (w256714 f q.2).mono le_rfl (w561570 f)
  | add _ _ _ _ h1 h2 => exact h1.add (w561570 f) h2
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem w872875 (h : ℚ[X]) : algebraMap w260135 E (C h) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    have hx : algebraMap w260135 E (C X) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_pow]
    refine mul_mem ?_ (pow_mem hx n)
    have hq : algebraMap ℚ E q ∈ ℚ⟮ι f⟯ := IntermediateField.algebraMap_mem _ q
    have := Subalgebra.algebraMap_mem (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (⟨_, hq⟩ : ℚ⟮ι f⟯)
    rw [IntermediateField.algebraMap_apply] at this
    rw [w467144]
    exact this

end Setup

section Main
variable {f : w260135}

theorem w550478 (a : w260135) : a.eval₂ ((algebraMap w260135 E).comp C) (ι X) = ι a := by
  rw [ι, ι, ← hom_eval₂, eval₂_C_X]

theorem w473571 {B : Type*} [CommRing B] [Nontrivial B] (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (ψ : ℚ[X] →+* B) (τ : B) :
    (f.map ψ - C τ).Monic ∧ (f.map ψ - C τ).natDegree = f.natDegree := by
  refine ⟨(hf.map ψ).sub_of_left ?_, by rw [natDegree_sub_C, hf.natDegree_map]⟩
  refine degree_C_le.trans_lt ?_
  rw [degree_eq_natDegree (hf.map ψ).ne_zero, hf.natDegree_map]
  exact_mod_cast hd

theorem w483655 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (ι X) := by
  let A := Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}
  let ψ : ℚ[X] →+* A := ((algebraMap w260135 E).comp C).codRestrict A (fun h => w872875 f h)
  have ht : ι f ∈ A := Subalgebra.algebraMap_mem A (⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩ : ℚ⟮ι f⟯)
  refine ⟨f.map ψ - C ⟨ι f, ht⟩, (w473571 hf hd ψ _).1, ?_⟩
  rw [eval₂_sub, eval₂_C, eval₂_map]
  have e : (algebraMap A E).comp ψ = (algebraMap w260135 E).comp C := RingHom.ext fun _ => rfl
  rw [e, w550478, sub_eq_zero]
  rfl

theorem v210651 (hd : 1 ≤ f.natDegree) : Transcendental (ℚ⟮ι f⟯) (ι (C X)) := by
  classical
  rintro ⟨G, w736210, hG⟩
  have hden : ∀ n ∈ Finset.range (G.natDegree + 1),
      w581921 (w711283 f) (w711283 f) (G.coeff n : E) :=
    fun n _ => w256714 f (G.coeff n).2
  obtain ⟨b, hb, w055743, hbG⟩ := w581921.v735358 le_rfl _ _ hden
  choose! r hr using fun n hn => RingHom.mem_range.1 (hbG n hn)
  let B : w260135 := ∑ n ∈ Finset.range (G.natDegree + 1), (r n).map C * C (X ^ n)
  have hB : algebraMap w260135 E (B.comp f) = 0 := by
    have e1 : b * aeval (ι (C X)) G = 0 := by rw [hG, mul_zero]
    rw [aeval_eq_sum_range, Finset.mul_sum] at e1
    rw [← e1, ← coe_compRingHom_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [coe_compRingHom_apply, mul_comp, C_comp, map_mul, Algebra.smul_def, ← mul_assoc]
    congr 1
    · exact hr n hn
    · rw [C_pow, map_pow]
      rfl
  have hB0 : B = 0 := w608775 hd ((map_eq_zero_iff _ (IsFractionRing.injective w260135 E)).1 hB)
  apply w736210
  refine Polynomial.ext fun n => ?_
  rw [coeff_zero]
  by_cases hn : n ∈ Finset.range (G.natDegree + 1)
  · have hr0 : r n = 0 := by
      ext m
      have := congrArg (fun p : w260135 => (p.coeff m).coeff n) hB0
      simp only [B, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_zero] at this
      simpa [coeff_C_mul, coeff_X_pow, hn] using this
    have := hr n hn
    rw [hr0, map_zero, eq_comm, mul_eq_zero] at this
    exact_mod_cast this.resolve_left w055743
  · exact coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn)

end Main

section w233111
variable {f : w260135}

abbrev w859513 (f : w260135) : IntermediateField (ℚ⟮ι f⟯) E :=
  IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}

def w344656 (f : w260135) : ℚ[X] →+* w859513 f := ((algebraMap w260135 E).comp C).codRestrict (w859513 f)
  (fun h => IntermediateField.algebra_adjoin_le_adjoin _ _ (w872875 f h))

theorem w644107 : ι f ∈ w859513 f :=
  (w859513 f).algebraMap_mem ⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩

def w103370 (f : w260135) : (w859513 f)[X] := f.map (w344656 f) - C ⟨ι f, w644107⟩

theorem w628440 : aeval (ι X) (w103370 f) = 0 := by
  rw [w103370, map_sub, aeval_C, aeval_def, eval₂_map]
  have e : (algebraMap (w859513 f) E).comp (w344656 f) = (algebraMap w260135 E).comp C :=
    RingHom.ext fun _ => rfl
  rw [e, w550478, sub_eq_zero]
  rfl

theorem w624366 (hf : f.Monic) (hd : 1 ≤ f.natDegree) : IsIntegral (w859513 f) (ι X) :=
  ⟨w103370 f, (w473571 hf hd _ _).1, w628440⟩

theorem v980292 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    minpoly (w859513 f) (ι X) = w103370 f := by
  classical
  obtain ⟨hm, w795580⟩ := w473571 hf hd (w344656 f) ⟨ι f, w644107⟩
  have hint := w624366 hf hd
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm
    (minpoly.dvd _ _ w628440) ?_).symm
  rw [w795580]
  by_contra hlt
  push Not at hlt
  set m := minpoly (w859513 f) (ι X) with w206037
  have hden : ∀ j ∈ Finset.range f.natDegree,
      w581921 (w352809 f) (w352809 f) (m.coeff j : E) :=
    fun j _ => w336926 f (m.coeff j).2
  obtain ⟨b, hb, w055743, w367314⟩ := w581921.v735358 le_rfl _ _ hden
  choose! a ha using fun j hj => RingHom.mem_range.1 (w367314 j hj)
  have hsum : ∑ j : Fin f.natDegree, (a j).comp f * X ^ (j : ℕ) = 0 := by
    apply IsFractionRing.injective w260135 E
    rw [map_zero, map_sum]
    have e1 : b * aeval (ι X) m = 0 := by rw [w206037, minpoly.aeval, mul_zero]
    rw [aeval_eq_sum_range' hlt, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range] at e1
    rw [← e1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Algebra.smul_def, ← mul_assoc]
    congr 1
    exact ha j (Finset.mem_range.2 j.isLt)
  have h0 := w201942 hf hd (fun j => a j) hsum ⟨m.natDegree, hlt⟩
  have := ha m.natDegree (Finset.mem_range.2 hlt)
  simp only [h0, map_zero] at this
  rw [coeff_natDegree, (minpoly.monic hint).leadingCoeff] at this
  simp only [OneMemClass.coe_one, mul_one] at this
  exact w055743 this.symm

theorem w159303 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Algebra.adjoin (w859513 f) {ι X} = ⊤ := by
  have hmem : ∀ a : w260135, algebraMap w260135 E a ∈ IntermediateField.adjoin (w859513 f) {ι X} := by
    intro a
    apply IntermediateField.algebra_adjoin_le_adjoin
    have e : aeval (ι X) (a.map (w344656 f)) = algebraMap w260135 E a := by
      rw [aeval_def, eval₂_map]
      exact w550478 a
    rw [← e]
    exact aeval_mem_adjoin_singleton _ _
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (w624366 hf hd).isAlgebraic, eq_top_iff]
  intro z _
  rw [IntermediateField.mem_toSubalgebra]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := w260135) z
  exact div_mem (hmem a) (hmem b)

def w508523 (hf : f.Monic) (hd : 1 ≤ f.natDegree) : PowerBasis (w859513 f) E :=
  (Algebra.adjoin.powerBasis (w624366 hf hd)).map
    ((Subalgebra.equivOfEq _ _ (w159303 hf hd)).trans Subalgebra.topEquiv)

theorem w645632 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    (w508523 hf hd).gen = ι X := by
  simp [w508523]

theorem v596929 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Module.finrank (w859513 f) E = f.natDegree := by
  rw [(w508523 hf hd).finrank, ← (w508523 hf hd).natDegree_minpoly,
    w645632, v980292 hf hd]
  exact (w473571 hf hd _ _).2

end w233111

end w948294
end w439130.v648205.w308999
