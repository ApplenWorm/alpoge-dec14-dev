import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w755310

open Polynomial

variable {L E : Type} [Field L] [Field E] [Algebra L E]

theorem w713358 (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) {s : E}
    (hs : s ∈ D) (f : L[X]) : aeval s f ∈ D := by
  induction f using Polynomial.induction_on with
  | C a => simpa using hL a
  | add p q hp hq => simpa using D.add_mem _ _ hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact D.mul_mem _ _ h hs

theorem w510699 [CharZero L] (s : E) (hs : Transcendental L s)
    (hE : ∀ x : E, ∃ r q : L[X], x = aeval s r / aeval s q)
    (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) (w599326 : s ∈ D)
    (hT : D.valuation (s ^ 6 - 1) < 1) : w812490 D (s ^ 6 - 1) := by
  have w000881 : ∀ f : L[X], f ≠ 0 → aeval s f ≠ 0 := fun f hf h0 => hs ⟨f, hf, h0⟩
  have hle : ∀ f : L[X], D.valuation (aeval s f) ≤ 1 :=
    fun f => (D.valuation_le_one_iff _).2 (w713358 D hL w599326 f)
  set T : L[X] := X ^ 6 - C 1 with w954161
  have hTs : aeval s T = s ^ 6 - 1 := by simp [w954161]
  have w404670 : T ≠ 0 := fun h => w000881 _ (X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1)
    (by rw [← w954161, h, map_zero])
  rw [← hTs] at hT ⊢
  obtain ⟨P, hirr, w790002, hP⟩ : ∃ P : L[X], Irreducible P ∧ P ∣ T ∧ D.valuation (aeval s P) < 1 := by
    refine WfDvdMonoid.induction_on_irreducible (motive := fun a : L[X] => a ≠ 0 →
      D.valuation (aeval s a) < 1 → ∃ P : L[X], Irreducible P ∧ P ∣ a ∧
        D.valuation (aeval s P) < 1) T (fun h => absurd rfl h) ?_ ?_ w404670 hT
    · intro u hu _ hlt
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have h1 : D.valuation (aeval s u) * D.valuation (aeval s w) = 1 := by
        rw [← map_mul, ← map_mul, hw, map_one, map_one]
      exfalso
      have := mul_le_of_le_one_right (zero_le (a := D.valuation (aeval s u))) (hle w)
      rw [h1] at this
      exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)
    · intro a i ha hi ih _ hlt
      by_cases hiv : D.valuation (aeval s i) < 1
      · exact ⟨i, hi, dvd_mul_right i a, hiv⟩
      · have h1 : D.valuation (aeval s i) = 1 := le_antisymm (hle i) (not_lt.1 hiv)
        rw [map_mul, map_mul, h1, one_mul] at hlt
        obtain ⟨P, hP1, hP2, w169846⟩ := ih ha hlt
        exact ⟨P, hP1, dvd_mul_of_dvd_right hP2 i, w169846⟩
  have w157548 : ∀ f : L[X], D.valuation (aeval s f) < 1 → P ∣ f := by
    intro f hf
    by_contra hnd
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).2 hnd
    have h1 : D.valuation (aeval s (a * P + b * f)) < 1 := by
      rw [map_add]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle a)) hP
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle b)) hf
    rw [hab, map_one, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨Q, hQ⟩ := w790002
  have hsq : Squarefree T :=
    (separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
  have w715335 : D.valuation (aeval s Q) = 1 := by
    refine le_antisymm (hle Q) (not_lt.1 fun hlt => hirr.not_isUnit (hsq P ?_))
    obtain ⟨R, hR⟩ := w157548 Q hlt
    exact ⟨R, by rw [hQ, hR, mul_assoc]⟩
  set γ := D.valuation (aeval s P) with hγ
  have w675313 : D.valuation (aeval s T) = γ := by rw [hQ, map_mul, map_mul, w715335, mul_one]
  have w528902 : 0 < γ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (w000881 P hirr.ne_zero))
  have hfac : ∀ f : L[X], f ≠ 0 → ∃ k : ℕ, D.valuation (aeval s f) = γ ^ k := by
    intro f hf
    obtain ⟨k, f', hnd, rfl⟩ := WfDvdMonoid.max_power_factor hf hirr
    refine ⟨k, ?_⟩
    have h1 : D.valuation (aeval s f') = 1 :=
      le_antisymm (hle f') (not_lt.1 fun hlt => hnd (w157548 f' hlt))
    rw [map_mul, map_mul, h1, mul_one, map_pow, map_pow]
  refine ⟨w000881 T w404670, fun x => ⟨fun hx => ?_, fun hx => lt_of_le_of_lt hx hT⟩⟩
  rw [w675313]
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
    exact zero_le
  obtain ⟨r, q, hrq⟩ := hE x
  have hq : q ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, div_zero])
  have hr : r ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, zero_div])
  have hmul : x * aeval s q = aeval s r := by rw [hrq, div_mul_cancel₀ _ (w000881 q hq)]
  obtain ⟨w595371, w370123⟩ := hfac r hr
  obtain ⟨w433707, w649193⟩ := hfac q hq
  have w107972 : D.valuation x * γ ^ w433707 = γ ^ w595371 := by rw [← w649193, ← w370123, ← map_mul, hmul]
  have w591162 : γ < 1 := hP
  have hpos : 0 < γ ^ w433707 := pow_pos w528902 w433707
  have hk : w433707 + 1 ≤ w595371 := by
    by_contra hlt
    have h1 : γ ^ w433707 ≤ γ ^ w595371 :=
      (pow_le_pow_iff_right_of_lt_one₀ w528902 w591162).2 (by omega)
    have h2 : γ ^ w595371 < 1 * γ ^ w433707 := by
      rw [← w107972]
      exact (mul_lt_mul_iff_left₀ hpos).2 hx
    rw [one_mul] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  have h3 : γ ^ w595371 ≤ γ ^ (w433707 + 1) := (pow_le_pow_iff_right_of_lt_one₀ w528902 w591162).2 hk
  rw [← w107972, pow_succ, mul_comm (γ ^ w433707) γ] at h3
  exact (mul_le_mul_iff_left₀ hpos).1 h3


theorem v110816 {D : ValuationSubring E} {c z : E} (hc : c ∈ D) (hz : z ∈ D) :
    w818004 L 1 2 (D : Set E)
      (c • (PiTensorProduct.tprod E fun _ : Fin 2 => w172914 L 1 ![z] : w187923 L E 1 2)) :=
  ⟨1, fun _ => c, fun _ _ => ![z], fun _ => hc, fun _ _ j => by fin_cases j; exact hz, by simp⟩

theorem v925346 {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ ^ 2 * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp

theorem v672740 {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    t * (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp


variable (L) in
def v489398 (s : E) : w187923 L E 1 2 := PiTensorProduct.tprod E fun _ : Fin 2 => w172914 L 1 ![s]

def coeff (s : E) : Fin 2 → E := ![(s ^ 6 - 1)⁻¹, s * (s ^ 6 - 1)⁻¹]

theorem w758421 {D : ValuationSubring E} {s : E} (hs : s ∈ D) (w404670 : s ^ 6 - 1 ≠ 0)
    (i : Fin 2) : w818004 L 1 2 (D : Set E) ((s ^ 6 - 1) ^ 1 • (coeff s i • v489398 L s)) := by
  have hmem : (s ^ 6 - 1) ^ 1 * coeff s i ∈ D := by
    fin_cases i
    · simp [coeff, mul_inv_cancel₀ w404670]
    · have : (s ^ 6 - 1) * (s * (s ^ 6 - 1)⁻¹) = s := by field_simp
      simpa [coeff, this] using hs
  rw [smul_smul]
  exact v110816 hmem hs

theorem w529863 {D : ValuationSubring E} {s π : E} (hs : s ∈ D) (w836543 : (s ^ 6 - 1)⁻¹ ∈ D)
    (i : Fin 2) : w818004 L 1 2 (D : Set E) (π ^ 0 • (coeff s i • v489398 L s)) := by
  have hmem : π ^ 0 * coeff s i ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · simpa [coeff] using w836543
    · simpa [coeff] using mul_mem hs w836543
  rw [smul_smul]
  exact v110816 hmem hs

theorem w627382 (s : E) : v489398 L s = s ^ 4 • v489398 L s⁻¹ := by
  have hd : KaehlerDifferential.D L E s = (-s ^ 2) • KaehlerDifferential.D L E s⁻¹ := by
    have := Derivation.leibniz_inv (KaehlerDifferential.D L E) s⁻¹
    simpa only [inv_inv] using this
  have w333555 : w172914 L 1 ![s] = (-s ^ 2) • w172914 L 1 ![s⁻¹] := by
    have hf : (fun i : Fin 1 => KaehlerDifferential.D L E (![s] i)) =
        fun i => (fun _ => -s ^ 2) i • KaehlerDifferential.D L E (![s⁻¹] i) := by
      funext i
      fin_cases i
      exact hd
    unfold w172914
    rw [hf, AlternatingMap.map_smul_univ]
    simp
  unfold v489398
  rw [w333555, MultilinearMap.map_smul_univ (PiTensorProduct.tprod E) (fun _ => -s ^ 2)
    (fun _ : Fin 2 => w172914 L 1 ![s⁻¹])]
  congr 1
  simp
  ring

theorem w725906 {D : ValuationSubring E} {s π : E} (hs0 : s ≠ 0) (w404670 : s ^ 6 - 1 ≠ 0)
    (hs : s⁻¹ ∈ D) (hs1 : D.valuation s⁻¹ < 1) (i : Fin 2) :
    w818004 L 1 2 (D : Set E) (π ^ 0 • (coeff s i • v489398 L s)) := by
  have h1s : (1 - s⁻¹ ^ 6)⁻¹ ∈ D := by
    refine (D.valuation_le_one_iff _).1 ?_
    rw [map_inv₀, Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le hs1 (by norm_num)), inv_one]
  have hmem : π ^ 0 * coeff s i * s ^ 4 ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · have h := v925346 hs0 w404670
      simp only [coeff, Fin.zero_eta, Matrix.cons_val_zero] at h ⊢
      rw [h]
      exact mul_mem (pow_mem hs 2) h1s
    · have h := v672740 hs0 w404670
      simp only [coeff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
      rw [h]
      exact mul_mem hs h1s
  rw [w627382, smul_smul, smul_smul]
  exact v110816 hmem hs

theorem v847862 {K : Type} [Field K] [Algebra L K] (w840653 : v342224) {t : K}
    (hyp : ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) →
      O.valuation (t ^ 6 - 1) < 1 →
        ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2)
    {F : IntermediateField L K} (X : v827334 L K) (D : ValuationSubring F) {t' : F}
    (w677562 : algebraMap F K t' = t) (hU : w812490 D (t' ^ 6 - 1)) :
    2 ≤ w260606 X 1 F D := by
  refine le_iInf fun O => le_iInf fun e => le_iInf fun w241061 => ?_
  obtain ⟨hO, hcomap, π', u, hπ', hu, he⟩ := w241061
  have w820497 := (w840653 L K X O hO).1
  have hT := hU.v277543
  have w000959 : D.valuation (t' ^ 6 - 1) = D.valuation u := hU.eq hu
  rw [← hcomap] at w000959 hT
  have hTK : algebraMap F K (t' ^ 6 - 1) = t ^ 6 - 1 := by
    rw [map_sub, map_pow, map_one, w677562]
  have h1 := (w637928 (algebraMap F K) O _ _).1 w000959.le
  have h2 := (w637928 (algebraMap F K) O _ _).1 w000959.ge
  rw [hTK] at h1 h2
  have w382930 : O.valuation (t ^ 6 - 1) < 1 := by
    have := (w108203 (algebraMap F K) O _).1 hT
    rwa [hTK] at this
  obtain ⟨ξ, hξ, w514293⟩ := hyp O w820497 w382930
  have w263457 : O.valuation ξ ≤ O.valuation π' := (hπ'.2 ξ).1 hξ
  have hpos : 0 < O.valuation π' := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ'.1)
  have w107972 : O.valuation (u : K) = O.valuation (t ^ 6 - 1) := le_antisymm h2 h1
  have hle : O.valuation π' ^ e ≤ O.valuation π' ^ 2 := by
    rw [← he, w107972]
    exact w514293.trans (pow_le_pow_left₀ zero_le w263457 2)
  have w032940 : 2 ≤ e := (pow_le_pow_iff_right_of_lt_one₀ hpos hπ'.v277543).1 hle
  simp only [Pi.one_apply, mul_one]
  exact_mod_cast w032940

end w755310

theorem w755310 : w425467 := by
  intro w782524 w840653 L K _ _ _ _ t ht hyp
  set E := IntermediateField.adjoin L {t} with w730890
  obtain ⟨t', w654578⟩ : ∃ t' : E, (t' : K) = t :=
    ⟨⟨t, IntermediateField.mem_adjoin_simple_self L t⟩, rfl⟩
  have w677562 : algebraMap E K t' = t := w654578
  have ht' : Transcendental L t' := by
    rw [← w677562] at ht
    exact (transcendental_algebraMap_iff (algebraMap E K).injective).1 ht
  have w846707 : t' ≠ 0 := ht'.ne_zero
  have w404670 : t' ^ 6 - 1 ≠ 0 := fun h => ht' ⟨Polynomial.X ^ 6 - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1, by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one]; exact h⟩
  have hE : ∀ x : E, ∃ r q : Polynomial L,
      x = Polynomial.aeval t' r / Polynomial.aeval t' q := by
    intro x
    obtain ⟨r, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff L (x : K)).1 x.2
    refine ⟨r, q, (algebraMap E K).injective ?_⟩
    rw [map_div₀, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply, w677562]
    exact h
  have hind : AlgebraicIndependent L ![t'] := algebraicIndependent_unique_type_iff.2 ht'
  have w835976 : ∀ (S : Subalgebra L E), t' ∈ S → ∀ f : Polynomial L, Polynomial.aeval t' f ∈ S :=
    fun S hS f => Algebra.adjoin_le (Set.singleton_subset_iff.2 hS)
      (Polynomial.aeval_mem_adjoin_singleton L t')
  have htop : IntermediateField.adjoin L (Set.range ![(1 : E), t']) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨r, q, rfl⟩ := hE y
    have hmem : t' ∈ IntermediateField.adjoin L (Set.range ![(1 : E), t']) :=
      IntermediateField.subset_adjoin L _ ⟨1, rfl⟩
    exact div_mem (w835976 _ hmem r) (w835976 _ hmem q)
  have w592256 : IsTranscendenceBasis L ![t'] := by
    refine (AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic hind).2 ⟨fun y => ?_⟩
    obtain ⟨r, q, rfl⟩ := hE y
    have h : ∀ f : Polynomial L,
        IsAlgebraic (Algebra.adjoin L (Set.range ![t'])) (Polynomial.aeval t' f) := fun f =>
      isAlgebraic_algebraMap (⟨_, w835976 _ (show t' ∈ Algebra.adjoin L (Set.range ![t']) from
        Algebra.subset_adjoin ⟨0, rfl⟩) f⟩ :
        Algebra.adjoin L (Set.range ![t']))
    rw [div_eq_mul_inv]
    exact (h r).mul (h q).inv
  obtain ⟨h1, -, h3⟩ := w782524 L E 1
  obtain ⟨w385141, w675665⟩ := h1 ![t'] hind
  obtain ⟨ev, w000881⟩ := h3 2 w385141
  have w959934 : ev (w755310.v489398 L t') = 1 := by
    have h := w000881 fun _ => ![t']
    refine h.trans ?_
    have hD0 : w385141 0 t' = 1 := by simpa using w675665 0 0
    simp [v015178, hD0]
  refine ⟨⟨⟨1, ![1, t'], rfl, by intro b; fin_cases b <;> simp [w846707], htop⟩⟩, 1, one_pos,
    ⟨![t'], w592256⟩, fun X Y _ _ _ =>
      ⟨2, fun i => w755310.coeff t' i • w755310.v489398 L t',
      ⟨?_, ![t'], hind, ?_⟩, ?_⟩⟩
  · intro h
    have := congrArg ev h
    rw [map_smul, w959934, map_zero, smul_eq_mul, mul_one] at this
    exact inv_ne_zero w404670 (by simpa [w755310.coeff] using this)
  · intro i
    have hc1 : w755310.coeff t' (Fin.succ 0) = ![t'] 0 * w755310.coeff t' 0 := by
      simp [w755310.coeff]
    rw [Fin.fin_one_eq_zero i]
    beta_reduce
    rw [smul_smul, hc1]
  intro i D hD
  beta_reduce
  obtain ⟨w114902, π, hπ⟩ := w840653 L E Y D hD
  have hμ1 : 1 ≤ w260606 X 1 E D := w869510 (fun _ => le_rfl) E D
  have w842117 : ((0 : ℕ) : ENNReal) + ((2 : ℕ) : ENNReal) / w260606 X 1 E D ≤
      ((2 : ℕ) : ENNReal) := by
    have : (2 : ENNReal) / w260606 X 1 E D ≤ 2 :=
      ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hμ1)
    simpa using this
  by_cases w250137 : t' ∈ D
  · have w467158 : t' ^ 6 - 1 ∈ D := sub_mem (pow_mem w250137 6) (one_mem D)
    by_cases hT : D.valuation (t' ^ 6 - 1) < 1
    · have hU := w755310.w510699 t' ht' hE D w114902 w250137 hT
      have w989617 := w755310.v847862 w840653 hyp X D w677562 hU
      refine ⟨t' ^ 6 - 1, 1, hU, ?_, w755310.w758421 w250137 w404670 i⟩
      have : (2 : ENNReal) / w260606 X 1 E D ≤ 1 :=
        ENNReal.div_le_of_le_mul (a := 2) (b := 1) (c := w260606 X 1 E D)
          (by rw [one_mul]; exact w989617)
      have h2 : (1 : ENNReal) + 2 / w260606 X 1 E D ≤ 2 :=
        calc (1 : ENNReal) + 2 / w260606 X 1 E D ≤ 1 + 1 := add_le_add le_rfl this
          _ = 2 := one_add_one_eq_two
      simpa using h2
    · have w836543 : (t' ^ 6 - 1)⁻¹ ∈ D := by
        refine (D.valuation_le_one_iff _).1 ?_
        rw [map_inv₀, le_antisymm ((D.valuation_le_one_iff _).2 w467158) (not_lt.1 hT), inv_one]
      exact ⟨π, 0, hπ.1, w842117, w755310.w529863 w250137 w836543 i⟩
  · have hs : t'⁻¹ ∈ D := (D.mem_or_inv_mem t').resolve_left w250137
    have hs1 : D.valuation t'⁻¹ < 1 :=
      (Valuation.one_lt_val_iff _ w846707).1 (not_le.1 fun h => w250137 ((D.valuation_le_one_iff _).1 h))
    exact ⟨π, 0, hπ.1, w842117, w755310.w725906 w846707 w404670 hs hs1 i⟩

end w439130.w633140
