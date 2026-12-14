import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w304355

open w439130.V.w052580

theorem w748187 {L κ ι : Type} [Field L] [Field κ] [Algebra L κ] [CharZero κ]
    {x : ι → κ} (hx : IsTranscendenceBasis L x) :
    Submodule.span κ (Set.range fun i => KaehlerDifferential.D L κ (x i)) = ⊤ := by
  set F := IntermediateField.adjoin L (Set.range x)
  have : Algebra.IsAlgebraic F κ := hx.isAlgebraic_field
  have : Algebra.IsSeparable F κ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified F κ := Algebra.FormallyUnramified.of_isSeparable F κ
  set S := Submodule.span κ (Set.range fun i => KaehlerDifferential.D L κ (x i))
  have hF : ∀ f : κ, f ∈ F → KaehlerDifferential.D L κ f ∈ S := by
    intro f hf
    induction hf using IntermediateField.adjoin_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, rfl⟩
    | algebraMap r => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | inv a _ ha => rw [Derivation.leibniz_inv]; exact S.smul_mem _ ha
    | mul a b _ _ ha hb =>
      rw [Derivation.leibniz]; exact add_mem (S.smul_mem _ hb) (S.smul_mem _ ha)
  rw [eq_top_iff]
  rintro ω -
  have hk : ω ∈ LinearMap.ker (KaehlerDifferential.map L F κ κ) := by
    rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  rw [← KaehlerDifferential.range_mapBaseChange] at hk
  obtain ⟨t, rfl⟩ := hk
  induction t using TensorProduct.inductionOn with
  | tmul b m =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    apply S.smul_mem
    have hm : m ∈ Submodule.span F (Set.range (KaehlerDifferential.D L F)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, rfl⟩ := hy
      rw [KaehlerDifferential.map_D]; exact hF _ f.2
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c y _ h =>
      rw [map_smul, ← algebraMap_smul κ c]; exact S.smul_mem _ h
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end w304355

namespace w304355

open w439130.V.w052580

theorem v525716 {L κ : Type} [Field L] [Field κ] [Algebra L κ] {n : ℕ}
    (D' : Fin n → Derivation L κ κ) (s : Fin n → κ)
    (hD : ∀ a b, D' a (s b) = if a = b then 1 else 0)
    (g : Fin n → κ) (b : Fin n) :
    (D' b).liftKaehlerDifferential (∑ a, g a • KaehlerDifferential.D L κ (s a)) = g b := by
  simp [map_sum, Derivation.liftKaehlerDifferential_comp_D, hD]

theorem w307768 {L κ : Type} [Field L] [Field κ] [Algebra L κ] [CharZero κ] {n : ℕ}
    (D' : Fin n → Derivation L κ κ) (s : Fin n → κ)
    (hD : ∀ a b, D' a (s b) = if a = b then 1 else 0)
    (w578199 : ∀ y : Fin (n + 1) → κ, ¬ AlgebraicIndependent L y) :
    w502629 L κ n ∧ w101243 D' s := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' L κ
  have w477261 := w748187 hx
  have hli : LinearIndependent κ fun a => KaehlerDifferential.D L κ (s a) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have := v525716 D' s hD g b
    rw [hg, map_zero] at this
    exact this.symm
  have hfin : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let e : Fin (n + 1) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
    exact w578199 _ (hx.1.comp _ e.injective)
  have := Fintype.ofFinite ι
  have hcard : Fintype.card ι ≤ n := by
    by_contra h
    push Not at h
    have hinj : Function.Injective ((Fintype.equivFin ι).symm ∘ Fin.castLE h) :=
      (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h)
    exact w578199 _ (hx.1.comp _ hinj)
  have hfr : Module.finrank κ Ω[κ⁄L] ≤ Fintype.card ι := by
    have := finrank_range_le_card (R := κ) (b := fun i => KaehlerDifferential.D L κ (x i))
    rwa [Set.finrank, w477261, finrank_top] at this
  have : Module.Finite κ Ω[κ⁄L] := by
    rw [Module.finite_def, ← w477261]
    exact Submodule.fg_span (Set.finite_range _)
  have hn := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hn
  have w487726 := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin]; omega)
  refine ⟨⟨x ∘ (Fintype.equivFinOfCardEq (by omega : Fintype.card ι = n)).symm,
    hx.comp_equiv _⟩, hD, fun w => ?_⟩
  have hw : KaehlerDifferential.D L κ w ∈
      Submodule.span κ (Set.range fun a => KaehlerDifferential.D L κ (s a)) := by
    rw [w487726]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun κ |>.mp hw
  have hcb : ∀ b, c b = D' b w := by
    intro b
    have := v525716 D' s hD c b
    rw [hc, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this.symm
  rw [← hc]
  simp only [hcb]

end w304355

namespace w304355

open IsLocalRing

section w507421

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)

def lift (x : IsLocalRing.ResidueField O) : O := Function.surjInv residue_surjective x

theorem w253188 (x : IsLocalRing.ResidueField O) : residue O (lift O x) = x :=
  Function.surjInv_eq residue_surjective x

theorem w279128 (w : O) : residue O w = 0 ↔ O.valuation (w : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem w806011 (w109557 : Derivation L K K) (hO : ∀ w ∈ O, w109557 w ∈ O) {π : K}
    (hπ : w812490 O π) (h0 : w109557 π = 0) (w : K) (w573381 : O.valuation w < 1) :
    O.valuation (w109557 w) < 1 := by
  have w237831 : O.valuation π < 1 := (hπ.2 π).2 le_rfl
  have w452736 : O.valuation π ≠ 0 := by simpa using hπ.1
  have hu : w / π ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ ((hπ.2 w).1 w573381) zero_le
  have hw' : w = π * (w / π) := by field_simp [hπ.1]
  rw [hw', Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul, map_mul]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 (hO _ hu))) w237831

variable (w109557 : Derivation L K K) (hO : ∀ w ∈ O, w109557 w ∈ O)
  (hm : ∀ w ∈ O, O.valuation w < 1 → O.valuation (w109557 w) < 1)

include hm in
theorem w160813 {w w' : O} (h : residue O w = residue O w') :
    residue O ⟨w109557 w, hO _ w.2⟩ = residue O ⟨w109557 w', hO _ w'.2⟩ := by
  rw [← sub_eq_zero, ← map_sub, w279128] at h ⊢
  have := hm _ (w - w').2 h
  simpa [map_sub] using this

def w040357 (x : IsLocalRing.ResidueField O) : IsLocalRing.ResidueField O :=
  residue O ⟨w109557 (lift O x), hO _ (lift O x).2⟩

include hm in
theorem w984141 (w : O) : w040357 O w109557 hO (residue O w) = residue O ⟨w109557 w, hO _ w.2⟩ :=
  w160813 O w109557 hO hm (w253188 O _)

variable [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

def v467982 : Derivation L (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O) where
  toFun := w040357 O w109557 hO
  map_add' x y := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨b, rfl⟩ := residue_surjective y
    rw [← map_add, w984141 O w109557 hO hm, w984141 O w109557 hO hm,
      w984141 O w109557 hO hm, ← map_add]
    congr 1; ext; simp
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    rw [Algebra.smul_def, halg, ← map_mul, w984141 O w109557 hO hm,
      w984141 O w109557 hO hm, RingHom.id_apply, Algebra.smul_def, halg, ← map_mul]
    congr 1; ext
    simp [Derivation.leibniz, Derivation.map_algebraMap]
  map_one_eq_zero' := by
    change w040357 O w109557 hO 1 = 0
    rw [← map_one (residue O), w984141 O w109557 hO hm]
    have h1 : (⟨w109557 ((1 : O) : K), hO _ (1 : O).2⟩ : O) = 0 := Subtype.ext (by simp)
    rw [h1, map_zero]
  leibniz' x y := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨b, rfl⟩ := residue_surjective y
    change w040357 O w109557 hO _ = _ • w040357 O w109557 hO _ + _ • w040357 O w109557 hO _
    rw [← map_mul, w984141 O w109557 hO hm, w984141 O w109557 hO hm,
      w984141 O w109557 hO hm, smul_eq_mul, smul_eq_mul, ← map_mul, ← map_mul, ← map_add]
    congr 1; ext
    simp [Derivation.leibniz]

theorem w627207 (w : O) :
    v467982 O w109557 hO hm hL halg (residue O w) = residue O ⟨w109557 w, hO _ w.2⟩ :=
  w984141 O w109557 hO hm w

end w507421

end w304355

namespace w304355

open IsLocalRing w439130.V.w052580

section Model

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
  [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

include halg in
theorem w037352 (X : v827334 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.w667821 b))
    (w385587 : (O : Set K) = X.w461946 b q) : Nonempty (v827334 L (IsLocalRing.ResidueField O)) := by
  classical
  have hsub : ∀ a ∈ X.w667821 b, a ∈ O := fun a ha => by
    rw [← SetLike.mem_coe, w385587]; exact w784135 q ha
  let c : Fin (X.M + 1) → IsLocalRing.ResidueField O := fun j =>
    residue O ⟨X.x j / X.x b, hsub _ (w752264 X b j)⟩
  let x' : Fin (X.M + 1 + 1) → IsLocalRing.ResidueField O :=
    Fin.cons 1 fun j => if c j = 0 then 1 else c j
  set E := IntermediateField.adjoin L (Set.range x')
  have hc : ∀ j, c j ∈ E := by
    intro j
    by_cases h : c j = 0
    · rw [h]; exact zero_mem E
    · have : x' j.succ = c j := by simp [x', h]
      rw [← this]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have w003287 : ∀ a (ha : a ∈ X.w667821 b), residue O ⟨a, hsub a ha⟩ ∈ E := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hc j
    | algebraMap r =>
      have := halg r
      rw [← this]; exact IntermediateField.algebraMap_mem E r
    | add y w hy hw h1 h2 =>
      have : (⟨y + w, hsub _ (add_mem hy hw)⟩ : O) = ⟨y, hsub _ hy⟩ + ⟨w, hsub _ hw⟩ := rfl
      rw [this, map_add]; exact add_mem h1 h2
    | mul y w hy hw h1 h2 =>
      have : (⟨y * w, hsub _ (mul_mem hy hw)⟩ : O) = ⟨y, hsub _ hy⟩ * ⟨w, hsub _ hw⟩ := rfl
      rw [this, map_mul]; exact mul_mem h1 h2
  refine ⟨{ M := X.M + 1, x := x', x_zero := rfl, x_ne := ?_, w501751 := ?_ }⟩
  · intro j
    refine Fin.cases one_ne_zero (fun j => ?_) j
    by_cases h : c j = 0 <;> simp [x', h]
  · rw [eq_top_iff]
    intro y _
    obtain ⟨w, rfl⟩ := residue_surjective y
    have hw : (w : K) ∈ X.w461946 b q := by rw [← w385587]; exact w.2
    obtain ⟨s, hs, w221939⟩ := hw
    have hs0 : (s : K) ≠ 0 := w475423 hs
    have hsi : (s : K)⁻¹ ∈ O := by rw [← SetLike.mem_coe, w385587]; exact w085385 hs
    have hunit : residue O ⟨s, hsub _ s.2⟩ * residue O ⟨(s : K)⁻¹, hsi⟩ = 1 := by
      rw [← map_mul, ← map_one (residue O)]
      congr 1; ext; simp [hs0]
    have w713276 : residue O ⟨s, hsub _ s.2⟩ ≠ 0 := left_ne_zero_of_mul_eq_one hunit
    have w728137 : residue O w = residue O ⟨(s : K) * w, hsub _ w221939⟩ / residue O ⟨s, hsub _ s.2⟩ := by
      rw [eq_div_iff w713276, mul_comm, ← map_mul]
      rfl
    rw [w728137]
    exact div_mem (w003287 _ w221939) (w003287 _ s.2)

end Model

end w304355

namespace w304355

open IsLocalRing w439130.V.w052580

section Eval

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
  [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

omit [Algebra L (IsLocalRing.ResidueField O)] in
include hL in
theorem w713358 {m : ℕ} (y : Fin m → O) (Q : MvPolynomial (Fin m) L) :
    MvPolynomial.aeval (fun j => (y j : K)) Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact hL a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (y j).2

include halg in
theorem w643550 {m : ℕ} (y : Fin m → O) (Q : MvPolynomial (Fin m) L) :
    residue O ⟨MvPolynomial.aeval (fun j => (y j : K)) Q, w713358 O hL y Q⟩ =
      MvPolynomial.aeval (fun j => residue O (y j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (MvPolynomial.C a), w713358 O hL y _⟩ : O) =
        ⟨algebraMap L K a, hL a⟩ := Subtype.ext (MvPolynomial.aeval_C _ _)
    rw [this, ← halg, MvPolynomial.aeval_C]
  | add p q hp hq =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (p + q), w713358 O hL y _⟩ : O) =
        ⟨_, w713358 O hL y p⟩ + ⟨_, w713358 O hL y q⟩ := Subtype.ext (map_add _ _ _)
    rw [this, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (p * MvPolynomial.X j), w713358 O hL y _⟩ :
        O) = ⟨_, w713358 O hL y p⟩ * y j := Subtype.ext (by simp)
    rw [this, map_mul, hp, map_mul, MvPolynomial.aeval_X]

end Eval

end w304355

theorem w304355 : w095262 := by
  intro discrete dependent L K _ _ _ _ X n O D z i hD w592256 hprime w637352 hunif
  classical
  have hL : ∀ a : L, algebraMap L K a ∈ O := (discrete L K X O hprime).1
  let alg : Algebra L (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp ((algebraMap L K).codRestrict O hL)).toAlgebra
  have halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a =
      IsLocalRing.residue O ⟨algebraMap L K a, hL a⟩ := fun _ => rfl
  have : CharZero (IsLocalRing.ResidueField O) :=
    charZero_of_injective_algebraMap (algebraMap L (IsLocalRing.ResidueField O)).injective
  have h0 : ∀ a : Fin n, D (i.succAbove a) (z i) = 0 := fun a => by
    rw [w637352.1]; simp [Fin.succAbove_ne]
  have hm : ∀ a : Fin n, ∀ w ∈ O, O.valuation w < 1 → O.valuation (D (i.succAbove a) w) < 1 :=
    fun a w _ w573381 => w304355.w806011 O _ (hD _) hunif (h0 a) w w573381
  let D' : Fin n → Derivation L (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O) :=
    fun a => w304355.v467982 O (D (i.succAbove a)) (hD _) (hm a) hL halg
  have hD' : ∀ a (w : O), D' a (IsLocalRing.residue O w) =
      IsLocalRing.residue O ⟨D (i.succAbove a) w, hD _ _ w.2⟩ := fun a w =>
    w304355.w627207 O _ (hD _) (hm a) hL halg w
  have w223204 : ∀ a b, D' a (IsLocalRing.residue O (z (i.succAbove b))) = if a = b then 1 else 0 := by
    intro a b
    rw [hD']
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [← map_one (IsLocalRing.residue O)]
      congr 1; ext; simp [w637352.1]
    · simp only [hab, ↓reduceIte]
      rw [← map_zero (IsLocalRing.residue O)]
      congr 1; ext
      simp [w637352.1, (Fin.succAbove_right_injective (p := i)).ne hab]
  have w578199 : ∀ y : Fin (n + 1) → IsLocalRing.ResidueField O, ¬ AlgebraicIndependent L y := by
    intro y hy
    obtain ⟨P, j, hP, hP'⟩ := dependent L K (n + 1) O
      (fun j => (w304355.lift O (y j) : K))
      w592256 hprime.1 hL (fun j => (w304355.lift O (y j)).2)
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp at hP'
    have w107972 := w304355.w643550 O hL halg
      (fun j => w304355.lift O (y j)) P
    have hz : IsLocalRing.residue O ⟨_, w304355.w713358 O hL
        (fun j => w304355.lift O (y j)) P⟩ = 0 :=
      (w304355.w279128 O _).2 hP
    simp only [w304355.w253188] at w107972
    rw [hz] at w107972
    exact hP0 (hy (by rw [map_zero]; exact w107972.symm))
  obtain ⟨w046262, w111750⟩ := w304355.w307768 D'
    (fun a => IsLocalRing.residue O (z (i.succAbove a))) w223204 w578199
  obtain ⟨b, q, w385587⟩ := hprime.2
  exact ⟨IsLocalRing.ResidueField O, inferInstance, alg, IsLocalRing.residue O, D',
    IsLocalRing.residue_surjective, w304355.w279128 O, fun _ _ => rfl,
    w304355.w037352 O hL halg X b q w385587, w046262, w111750, hD'⟩

end w439130.w691679
