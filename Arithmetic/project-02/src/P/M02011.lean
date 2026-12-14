module

public import P.M86713

@[expose] public section

noncomputable section
namespace w439130.V.w121505.w060923
open Finset

theorem w503076 {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ}
    (𝒲 : v413650 O N) {y : Ω} (h : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h0 => 𝒲.ne_zero (h0 ▸ h)

theorem w461538 {Ω : Type} [Field Ω] {n : ℕ} (F : Fin n → Ω) (α : Fin 1 →₀ ℕ) :
    (∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) :
      MvPolynomial (Fin 1) Ω).coeff α =
      (∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff (α 0) := by
  set P : MvPolynomial (Fin 1) Ω :=
    ∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) with w799076
  have hC : ∀ r : Ω, MvPolynomial.finSuccEquiv Ω 0 (MvPolynomial.C r) =
      Polynomial.C (MvPolynomial.C r) := fun r => by simp [MvPolynomial.finSuccEquiv_apply]
  have hg : (MvPolynomial.finSuccEquiv Ω 0 P).map MvPolynomial.constantCoeff =
      ∏ l, (1 - Polynomial.X * Polynomial.C (F l)) := by
    simp [w799076, hC, Polynomial.map_prod, MvPolynomial.finSuccEquiv_X_zero]
  have hα : α = Finsupp.cons (α 0) 0 := by
    refine Finsupp.ext fun j => ?_
    rw [Fin.fin_one_eq_zero j, Finsupp.cons_zero]
  rw [← hg, Polynomial.coeff_map, MvPolynomial.constantCoeff_eq,
    MvPolynomial.finSuccEquiv_coeff_coeff, ← hα]

theorem v948391 {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω) {y y' : Ω}
    (hy : y ≠ 0) (hy' : y' ≠ 0) : D (y * y') / (y * y') = D y / y + D y' / y' := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ hy hy']
  congr 1
  ring

theorem w368531 {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst :=
  map_prod (TrivSqZeroExt.fstHom R R R) f s

section Dual

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ}
  {R : Type} [CommRing R] (ρ : O →+* R) (χ : Ω →*₀ R) (𝒲 : v413650 O N)
  (D : Derivation ℚ Ω Ω)

open Classical in
def w915798 (y : Ω) : R := if h : y ∈ O then ρ ⟨y, h⟩ else 0

def w316019 (y : Ω) : Ω := D y / y - 𝒲.ch y

def w116401 (y : Ω) : Prop := y = 0 ∨ y ∈ 𝒲.H ∧ D y / y ∈ O

def w954022 (y : Ω) : DualNumber R :=
  TrivSqZeroExt.inl (χ y) + TrivSqZeroExt.inr (χ y * w915798 ρ (w316019 𝒲 D y))

omit [CharZero Ω] in
theorem w807353 {y : Ω} (h : y ∈ O) : w915798 ρ y = ρ ⟨y, h⟩ := by simp [w915798, h]

omit [CharZero Ω] in
theorem w647733 {y y' : Ω} (hy : y ∈ O) (hy' : y' ∈ O) :
    w915798 ρ (y + y') = w915798 ρ y + w915798 ρ y' := by
  rw [w807353 ρ hy, w807353 ρ hy', w807353 ρ (add_mem hy hy'),
    ← map_add]
  rfl

omit [CharZero Ω] in
theorem w037551 {ι : Type} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, f i ∈ O) :
    w915798 ρ (∑ i ∈ s, f i) = ∑ i ∈ s, w915798 ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, w807353 ρ O.zero_mem]; exact map_zero ρ
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, w647733 ρ (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

omit [CharZero Ω] in
theorem w689520 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (h : y ∈ O) : w915798 ρ y = 0 ↔ O.valuation y < 1 := by
  rw [w807353 ρ h, hρ]

theorem w020638 {y : Ω} (hy : y ∈ 𝒲.H) (hD : D y / y ∈ O) : w316019 𝒲 D y ∈ O :=
  sub_mem hD (𝒲.integral y hy)

theorem w272767 : w116401 𝒲 D 1 :=
  Or.inr ⟨(𝒲.unit 1 (map_one _)).1, by simp⟩

theorem w153824 {y y' : Ω} (hy : w116401 𝒲 D y)
    (hy' : w116401 𝒲 D y') : w116401 𝒲 D (y * y') := by
  rcases hy with rfl | ⟨w157985, w598112⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨w403679, w452849⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y w157985 y' w403679).1, ?_⟩
  rw [v948391 D (w503076 𝒲 w157985) (w503076 𝒲 w403679)]
  exact add_mem w598112 w452849

@[simp] theorem w110291 (y : Ω) : (w954022 ρ χ 𝒲 D y).fst = χ y := by simp [w954022]

@[simp] theorem w418581 (y : Ω) :
    (w954022 ρ χ 𝒲 D y).snd = χ y * w915798 ρ (w316019 𝒲 D y) := by simp [w954022]

theorem w383112 : w954022 ρ χ 𝒲 D 0 = 0 :=
  TrivSqZeroExt.ext (by simp) (by simp)

theorem w658764 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) :
    w954022 ρ χ 𝒲 D 1 = 1 := by
  have hu := 𝒲.unit 1 (map_one _)
  have hm : w316019 𝒲 D 1 = -𝒲.ch 1 := by simp [w316019]
  have hO : -𝒲.ch 1 ∈ O := neg_mem (𝒲.integral 1 hu.1)
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [w418581, hm, (w689520 ρ hρ hO).2 (by rw [Valuation.map_neg]; exact hu.2),
    mul_zero, TrivSqZeroExt.snd_one]

theorem w232624 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y y' : Ω}
    (hy : w116401 𝒲 D y) (hy' : w116401 𝒲 D y') :
    w954022 ρ χ 𝒲 D (y * y') = w954022 ρ χ 𝒲 D y * w954022 ρ χ 𝒲 D y' := by
  rcases hy with rfl | ⟨w157985, w598112⟩
  · rw [zero_mul, w383112, zero_mul]
  rcases hy' with rfl | ⟨w403679, w452849⟩
  · rw [mul_zero, w383112, mul_zero]
  obtain ⟨hH, hκ⟩ := 𝒲.mul y w157985 y' w403679
  have hl := v948391 D (w503076 𝒲 w157985) (w503076 𝒲 w403679)
  have w384269 : 𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y' ∈ O := (O.valuation_le_one_iff _).1 hκ.le
  have hd : w316019 𝒲 D (y * y') + (𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') =
      w316019 𝒲 D y + w316019 𝒲 D y' := by
    simp only [w316019, hl]; ring
  have h1 : w316019 𝒲 D (y * y') ∈ O := w020638 𝒲 D hH (by rw [hl]; exact add_mem w598112 w452849)
  have hres := congrArg (w915798 ρ) hd
  rw [w647733 ρ h1 w384269, (w689520 ρ hρ w384269).2 hκ, add_zero,
    w647733 ρ (w020638 𝒲 D w157985 w598112) (w020638 𝒲 D w403679 w452849)] at hres
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [DualNumber.snd_mul, w418581, w418581, w418581, w110291, w110291, hres,
    map_mul]
  ring

theorem w745369 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {ι : Type}
    (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, w116401 𝒲 D (f i)) :
    w116401 𝒲 D (∏ i ∈ s, f i) ∧
      w954022 ρ χ 𝒲 D (∏ i ∈ s, f i) = ∏ i ∈ s, w954022 ρ χ 𝒲 D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w272767 𝒲 D, by rw [prod_empty, prod_empty, w658764 ρ χ 𝒲 D hρ]⟩
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    have ha' := hf a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, w232624 ρ χ 𝒲 D hρ ha' h1, h2]
    exact ⟨w153824 𝒲 D ha' h1, rfl⟩

theorem w069208 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (hy : w116401 𝒲 D y) (k : ℕ) :
    w116401 𝒲 D (y ^ k) ∧ w954022 ρ χ 𝒲 D (y ^ k) = w954022 ρ χ 𝒲 D y ^ k := by
  induction k with
  | zero =>
    refine ⟨by rw [pow_zero]; exact w272767 𝒲 D, ?_⟩
    rw [pow_zero, pow_zero, w658764 ρ χ 𝒲 D hρ]
  | succ k ih =>
    rw [pow_succ, pow_succ, w232624 ρ χ 𝒲 D hρ ih.1 hy, ih.2]
    exact ⟨w153824 𝒲 D ih.1 hy, rfl⟩

theorem w880017 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {n : ℕ}
    (q : Fin n → Ω) (hq : ∀ m, w116401 𝒲 D (q m)) (e : Fin n → ℕ) :
    w116401 𝒲 D (∏ m, q m ^ e m) ∧
      w954022 ρ χ 𝒲 D (∏ m, q m ^ e m) = ∏ m, w954022 ρ χ 𝒲 D (q m) ^ e m := by
  obtain ⟨h1, h2⟩ := w745369 ρ χ 𝒲 D hρ univ (fun m => q m ^ e m)
    fun m _ => (w069208 ρ χ 𝒲 D hρ (hq m) (e m)).1
  exact ⟨h1, h2.trans (prod_congr rfl fun m _ => (w069208 ρ χ 𝒲 D hρ (hq m) (e m)).2)⟩

theorem w847413 [Nontrivial R] [IsAlgClosed Ω] (w914480 : w235238)
    (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1)
    (hχ : ∀ y y' : Ω, y' ≠ 0 → (χ y = χ y' ↔ O.valuation (y / y' - 1) < 1)) {n : ℕ}
    (F : Fin n → Ω) (hF : ∀ l, w116401 𝒲 D (F l))
    (hP : ∀ j, 𝒲.w623087 D ((∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff j)) :
    ∑ l, (w954022 ρ χ 𝒲 D (F l)).snd = 0 := by
  classical
  simp only [w418581]
  rw [← sum_fiberwise_of_maps_to (t := univ.image fun l => χ (F l)) (g := fun l => χ (F l))
    (fun l _ => mem_image_of_mem _ (mem_univ l))]
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨l₀, -, rfl⟩ := mem_image.1 hc
  by_cases h0 : F l₀ = 0
  · refine sum_eq_zero fun l hl => ?_
    rw [(mem_filter.1 hl).2, h0, map_zero, zero_mul]
  have hH := (hF l₀).resolve_left h0
  have hcan := w914480 Ω O N n 1 𝒲 D (fun l _ => F l) (fun _ => F l₀) l₀ 0 (fun l _ => hF l)
    (fun _ => ⟨hH.1, by rw [div_self h0]; exact O.one_mem⟩) (by rw [div_self h0, map_one])
    (fun α => by
      have := hP (α 0)
      rw [← w461538] at this
      exact this)
  obtain ⟨T, hT, hcan⟩ : ∃ T : Finset (Fin n),
      (∀ l, l ∈ T ↔ ∀ _ : Fin 1, O.valuation ((F l - F l₀) / F l₀) < 1) ∧
        O.valuation (∑ l ∈ T, (D (F l) / F l - 𝒲.ch (F l))) < 1 :=
    ⟨_, fun l => by simp, hcan⟩
  have w971312 : T = univ.filter fun l => χ (F l) = χ (F l₀) := by
    ext l
    rw [hT, mem_filter, hχ _ _ h0, sub_div, div_self h0]
    simp
  have w172530 : ∀ l ∈ T, F l ≠ 0 := by
    intro l hl w308160
    rw [w971312, mem_filter, w308160, map_zero] at hl
    exact (map_ne_zero χ).2 h0 hl.2.symm
  have w633301 : ∀ l ∈ T, w316019 𝒲 D (F l) ∈ O := fun l hl =>
    w020638 𝒲 D ((hF l).resolve_left (w172530 l hl)).1 ((hF l).resolve_left (w172530 l hl)).2
  have hrw : ∀ l ∈ univ.filter (fun l => χ (F l) = χ (F l₀)),
      χ (F l) * w915798 ρ (w316019 𝒲 D (F l)) = χ (F l₀) * w915798 ρ (w316019 𝒲 D (F l)) :=
    fun l hl => by rw [(mem_filter.1 hl).2]
  rw [sum_congr rfl hrw, ← mul_sum, ← w971312, ← w037551 ρ T _ w633301,
    (w689520 ρ hρ (sum_mem w633301)).2 hcan, mul_zero]

end Dual

def w488886 {n c : ℕ} (M : Finset (Fin n)) (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ)
    (o : Option (Fin n)) (m : Fin n) : ℕ :=
  (if m ∈ M then 1 else 0) + (if o = some m then 1 else 0) + ∑ j, if m ∈ T j then a j else 0

theorem w311795 {A : Type} [CommMonoid A] {n c : ℕ} (M : Finset (Fin n))
    (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ) (o : Option (Fin n)) (z : Fin n → A) :
    ∏ m, z m ^ w488886 M T a o m =
      (∏ m ∈ M, z m) * o.elim 1 z * ∏ j, (∏ m ∈ T j, z m) ^ a j := by
  classical
  simp only [w488886, pow_add, prod_mul_distrib]
  congr 1
  · congr 1
    · simp [pow_ite, prod_ite_mem]
    · cases o <;> simp [pow_ite, prod_ite_eq]
  · simp_rw [← prod_pow_eq_pow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun j _ => ?_
    simp [pow_ite, prod_ite_mem, prod_pow]

theorem w980511 {R : Type} [CommRing R] {n c : ℕ}
    (z : Fin n → Fin n → DualNumber R) (M : Finset (Fin n)) (T : Fin c → Finset (Fin n))
    (o : Option (Fin n)) (P : MvPolynomial (Fin c) R)
    (h : ∀ a ∈ P.support, ∑ l, (∏ m, z l m ^ w488886 M T (⇑a) o m).snd = 0) :
    ∑ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd = 0 := by
  have hl : ∀ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd =
        ∑ a ∈ P.support, P.coeff a * (∏ m, z l m ^ w488886 M T (⇑a) o m).snd := by
    intro l
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', mul_sum, TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [w311795, mul_left_comm, TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
  rw [sum_congr rfl fun l _ => hl l, sum_comm]
  exact sum_eq_zero fun a ha => by rw [← mul_sum, h a ha, mul_zero]

end w439130.V.w121505.w060923
