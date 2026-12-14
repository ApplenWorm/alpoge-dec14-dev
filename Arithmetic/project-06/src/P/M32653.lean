module

public import P.M09024

@[expose] public section

noncomputable section

namespace w439130.V.w052580.w552718

open w439130.V.w052580 MvPolynomial NumberField Module w439130.V.w618655 w351061

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w211533 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F}
    (h : w536890 e t) (he : e ≤ e') : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w586498 hb he, hz⟩

theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x :=
  w211533 h hg

theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_one]; exact Nat.zero_le _, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ).support = {0} from support_one]
  simpa using Nat.one_le_two_pow

theorem w864954 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab =>
    Finsupp.mapDomain_injective hf hab]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

theorem w446235 {τ τ' K : Type} [CommRing K] (e : τ' ≃ τ) {y : τ → K}
    {x : K} {g : ℕ} (h : w854558 g y x) : w854558 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hinj (by simpa using h0)),
    ⟨(totalDegree_rename_le _ _).trans hb.1, (w864954 hinj H).le.trans hb.2⟩, ?_⟩
  rw [aeval_rename]
  convert hz using 3
  funext o
  cases o <;> simp

theorem w581217 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => by simp [coeff_mul_X]

theorem w021661 {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ} (j : Fin n → σ)
    (s : Finset (Fin n)) :
    ∑ a ∈ (P * ∏ l ∈ s, X (j l)).support, ((P * ∏ l ∈ s, X (j l)).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, show P * (X (j a) * ∏ l ∈ s, X (j l)) =
      (P * ∏ l ∈ s, X (j l)) * X (j a) by ring, w581217, ih]

theorem w077223 {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ}
    (j : Fin n → σ) (m : ℕ) :
    ∑ a ∈ (P * (∏ l, X (j l)) ^ m).support, ((P * (∏ l, X (j l)) ^ m).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, w021661, ih]

theorem w639473 {σ : Type} {n : ℕ} (j : Fin n → σ) (s : Finset (Fin n)) :
    (∏ l ∈ s, (X (j l) : MvPolynomial σ ℤ)).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    omega

theorem w981746 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P)
    {n : ℕ} (j : Fin n → σ) (m : ℕ) : v992012 (g + m * n) (P * (∏ l, X (j l)) ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.1 ((totalDegree_pow _ _).trans ?_)), ?_⟩
  · have := w639473 j Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact Nat.mul_le_mul_left m this
  · rw [w077223]
    exact h.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have h2 := hG.2 b
  omega

theorem w205599 {G : ℕ → ℕ} (hG : w767388 G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a + b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : 2 * c ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem w063314 {G : ℕ → ℕ} (hG : w767388 G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a * b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : a * b ≤ (c + 2) ^ 2 := by
    calc a * b ≤ c * c := Nat.mul_le_mul ha hb
      _ ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hd : ∀ c, c ≤ G^[d] c := by
    intro c
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact (ih (Nat.le_add_right _ _)).trans (w424165 hG _)
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (hd b'))

abbrev w704610 {ι K : Type} [Zero K] (w : ι → K) : Type := {i // w i ≠ 0}

def v812463 {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L) :
    Fin (Nat.card (w704610 w) + 1) → L :=
  Fin.cons 1 fun j => w' ((Finite.equivFin (w704610 w)).symm j).1

def w835044 {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) (h : w i ≠ 0) :
    Fin (Nat.card (w704610 w) + 1) :=
  ((Finite.equivFin (w704610 w)) ⟨i, h⟩).succ

theorem w720682 {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L)
    (i : ι) (h : w i ≠ 0) : v812463 w w' (w835044 w i h) = w' i := by
  simp only [v812463, w835044, Fin.cons_succ, Equiv.symm_apply_apply]

theorem w144240 {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (j) :
    v812463 w w j ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [v812463]
  · simp only [v812463, Fin.cons_succ]
    exact ((Finite.equivFin (w704610 w)).symm j).2

theorem w100665 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (w : ι → K) :
    gen (v812463 w w) = gen w := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [v812463, Fin.cons_zero]
      exact (IntermediateField.adjoin ℚ (Set.range w)).one_mem
    · simp only [v812463, Fin.cons_succ]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    by_cases h : w i = 0
    · rw [h]
      exact zero_mem _
    · rw [← w720682 w w i h]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩

def w258928 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K)) : Pair where
  K := K
  M := Nat.card (w704610 w)
  x := v812463 w w
  x_zero := Fin.cons_zero _ _
  x_ne := w144240 w
  w501751 := (w100665 w).trans hw
  n := n
  w107538 := w107538
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem w318111 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K)) :
    (w258928 w hw w107538).M ≤ Fintype.card ι :=
  (Finite.card_subtype_le _).trans (Nat.card_eq_fintype_card).le

theorem w579559 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (w : ι → K) (hw : gen w = ⊤) {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K)) {F : Type}
    [Field F] [NumberField F] (y : Fin ((w258928 w hw w107538).M + 1) → F) :
    (w258928 w hw w107538).w372658 y = 0 := by
  unfold Pair.w372658
  have h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), ¬ (∀ j, ∃ b,
      v.valuation F (aeval y ((w258928 w hw w107538).g j)) <
        v.valuation F (y b) ^ (w258928 w hw w107538).deg j) := by
    intro v w573381
    obtain ⟨b, hb⟩ := w573381 ⟨0, by simp [w258928]⟩
    have h1 : aeval y ((w258928 w hw w107538).g ⟨0, by simp [w258928]⟩) = 1 := map_one _
    rw [h1, map_one] at hb
    simp [w258928] at hb
  rw [finsum_eq_zero_of_forall_eq_zero fun v => ?_, zero_div]
  have : IsEmpty _ := ⟨h v⟩
  exact finsum_of_isEmpty _

theorem w329408 {ι K F : Type} [Fintype ι] [Field K] [Field F] {w : ι → K}
    {w' : ι → F} (h : w440010 w w') : w440010 (v812463 w w) (v812463 w w') := by
  intro f hf
  have key : ∀ {R : Type} [CommRing R] (v : ι → R), v812463 w v =
      fun j => aeval v ((Fin.cons 1 fun j => X ((Finite.equivFin (w704610 w)).symm j).1 :
        Fin (Nat.card (w704610 w) + 1) → MvPolynomial ι ℤ) j) := by
    intro R _ v
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [v812463]
  rw [key] at hf ⊢
  rw [← aeval_bind₁] at hf ⊢
  exact h _ hf

theorem w009673 {ι K F κ : Type} [Fintype ι] [Finite κ] [Field K] [Field F]
    [NumberField F] (w : ι → K) (w' : ι → F) (v : κ → F)
    (w573381 : ∀ l, v l ≠ 0 → ∃ i, ∃ _ : w i ≠ 0, v l = w' i) :
    Height.logHeight v ≤ Height.logHeight (v812463 w w') := by
  rw [Height.logHeight_eq_logHeight_restrict_support v]
  have hc : ∀ l : Function.support v, ∃ j, v l.1 = v812463 w w' j := by
    intro l
    obtain ⟨i, hi, e⟩ := w573381 l.1 l.2
    exact ⟨w835044 w i hi, by rw [w720682, e]⟩
  choose f hf using hc
  have hvf : (fun l : Function.support v => v l.1) = v812463 w w' ∘ f := funext hf
  rw [hvf]
  exact Height.logHeight_comp_le f _

theorem w261923 {k : Type} [Field k] (V : w475708 k) (i : Fin (V.M + 1)) :
    V.v724479 i = 0 ↔ X i ∈ V.ideal := by
  rw [w475708.v724479, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem w835915 {k : Type} [Field k] [NumberField k] (V : w475708 k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    gen (w223371 V θ hb) = ⊤ := by
  set w := w223371 V θ hb with hw
  have hb' : V.v724479 b ≠ 0 := fun h => hb ((w261923 V b).1 h)
  have hk : ∀ c : k, algebraMap k V.v777681 c ∈ gen w := by
    intro c
    have hle : IntermediateField.adjoin ℚ {θ} ≤
        (gen w).comap (algebraMap k V.v777681).toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    rw [hθ] at hle
    exact hle IntermediateField.mem_top
  let w528174 : IntermediateField k V.v777681 := (gen w).toSubfield.toIntermediateField hk
  have hle : V.v777681 ≤ w528174.map V.v777681.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro y ⟨i, j, hj, rfl⟩
    have hj' : V.v724479 j ≠ 0 := fun h => hj ((w261923 V j).1 h)
    refine ⟨w (some i) / w (some j), ?_, ?_⟩
    · change _ ∈ gen w
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩)
        (IntermediateField.subset_adjoin ℚ _ ⟨some j, rfl⟩)
    · change ((w (some i) / w (some j) : V.v777681) : V.w045115) = _
      rw [IntermediateField.coe_div]
      change V.v724479 i / V.v724479 b / (V.v724479 j / V.v724479 b) = V.v724479 i / V.v724479 j
      field_simp
  rw [eq_top_iff]
  intro a _
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]
  exact ha'

theorem w889050 {k : Type} [Field k] (V : w475708 k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (i : Fin (V.M + 1)) :
    w223371 V θ hb (some i) = 0 ↔ X i ∈ V.ideal := by
  have hb' : V.v724479 b ≠ 0 := fun h => hb ((w261923 V b).1 h)
  have key : ((w223371 V θ hb (some i) : V.v777681) : V.w045115) =
      V.v724479 i / V.v724479 b := rfl
  rw [← w261923 V i, ← ZeroMemClass.coe_eq_zero, key, div_eq_zero_iff, or_iff_left hb']

theorem w306758 {σ S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (g : σ → S)
    (p : MvPolynomial σ ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  rw [map_aeval, RingHom.ext_int (φ.comp (algebraMap ℤ S)) (algebraMap ℤ T)]
  rfl

section Evaluation

variable {k : Type} [Field k] (V : w475708 k)

noncomputable def w069021 : MvPolynomial (Fin (V.M + 1)) k →+* V.w045115 :=
  (algebraMap (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.w045115).comp
    (Ideal.Quotient.mk V.ideal)

theorem w856549 (P : MvPolynomial (Fin (V.M + 1)) k) :
    w069021 V P = 0 ↔ P ∈ V.ideal := by
  rw [w069021, RingHom.comp_apply,
    map_eq_zero_iff _ (IsFractionRing.injective _ V.w045115), Ideal.Quotient.eq_zero_iff_mem]

theorem w472960 (c : k) : w069021 V (C c) = algebraMap k V.w045115 c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.w045115,
    ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
  rfl

variable {F : Type} [Field F] [Algebra k F]

theorem w315375 {x : Fin (V.M + 1) → F} (hx : V.w884527 x)
    {Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) : w069021 V Q ≠ 0 :=
  fun h => hQ (hx.2 Q ((w856549 V Q).1 h))

theorem w827523 {x : Fin (V.M + 1) → F} (hx : V.w884527 x)
    {P Q P' Q' : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) (hQ' : aeval x Q' ≠ 0)
    (h : w069021 V P / w069021 V Q = w069021 V P' / w069021 V Q') :
    aeval x P / aeval x Q = aeval x P' / aeval x Q' := by
  rw [div_eq_div_iff (w315375 V hx hQ) (w315375 V hx hQ'), ← map_mul,
    ← map_mul, ← sub_eq_zero, ← map_sub, w856549] at h
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact hx.2 _ h

noncomputable def w473384 (x : Fin (V.M + 1) → F) (hx : V.w884527 x) :
    Subring V.w045115 where
  carrier := {f | ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
    f = w069021 V P / w069021 V Q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ (w315375 V hx hQ) (w315375 V hx hQ')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩

noncomputable def w492717 (x : Fin (V.M + 1) → F) (f : V.w045115) : F := by
  classical
  exact if h : ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
      f = w069021 V P / w069021 V Q then
    aeval x h.choose / aeval x h.choose_spec.choose else 0

theorem w685870 {x : Fin (V.M + 1) → F} (hx : V.w884527 x)
    {P Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) :
    w492717 V x (w069021 V P / w069021 V Q) = aeval x P / aeval x Q := by
  have h : ∃ P' Q' : MvPolynomial (Fin (V.M + 1)) k, aeval x Q' ≠ 0 ∧
      w069021 V P / w069021 V Q = w069021 V P' / w069021 V Q' := ⟨P, Q, hQ, rfl⟩
  unfold w492717
  split_ifs with h'
  · exact w827523 V hx h'.choose_spec.choose_spec.1 hQ h'.choose_spec.choose_spec.2.symm
  · exact absurd h h'

noncomputable def w021680 (x : Fin (V.M + 1) → F) (hx : V.w884527 x) :
    w473384 V x hx →+* F where
  toFun f := w492717 V x f
  map_one' := by
    have h := w685870 V hx (P := 1) (Q := 1) (by simp)
    simpa using h
  map_zero' := by
    have h := w685870 V hx (P := 0) (Q := 1) (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have w038899 : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change w492717 V x (w069021 V P / w069021 V Q * (w069021 V P' / w069021 V Q'))
      = w492717 V x (w069021 V P / w069021 V Q) *
        w492717 V x (w069021 V P' / w069021 V Q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, w685870 V hx w038899, w685870 V hx hQ,
      w685870 V hx hQ', map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have w038899 : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change w492717 V x (w069021 V P / w069021 V Q + w069021 V P' / w069021 V Q')
      = w492717 V x (w069021 V P / w069021 V Q) +
        w492717 V x (w069021 V P' / w069021 V Q')
    rw [div_add_div _ _ (w315375 V hx hQ) (w315375 V hx hQ'), ← map_mul,
      ← map_mul, ← map_mul, ← map_add, w685870 V hx w038899, w685870 V hx hQ,
      w685870 V hx hQ', div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]

theorem w196334 {x : Fin (V.M + 1) → F} (hx : V.w884527 x)
    (P Q : MvPolynomial (Fin (V.M + 1)) k) (hQ : aeval x Q ≠ 0) :
    w021680 V x hx ⟨w069021 V P / w069021 V Q, P, Q, hQ, rfl⟩ = aeval x P / aeval x Q :=
  w685870 V hx hQ

end Evaluation

theorem w672583 {k : Type} [Field k] (V : w475708 k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {F : Type} [Field F] [Algebra k F]
    (x : Fin (V.M + 1) → F) (hx : V.w884527 x) (hxb : x b ≠ 0) :
    w440010 (w223371 V θ hb) (fun o => o.elim (algebraMap k F θ) fun i => x i / x b) := by
  intro f hf
  have h1 : aeval x (1 : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simp
  have w755456 : aeval x (X b : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simpa using hxb
  let z : Option (Fin (V.M + 1)) → w473384 V x hx := fun o => o.elim
    ⟨w069021 V (C θ) / w069021 V 1, C θ, 1, h1, rfl⟩
    fun i => ⟨w069021 V (X i) / w069021 V (X b), X i, X b, w755456, rfl⟩
  have hz : ∀ o, (w473384 V x hx).subtype (z o) =
      (V.v777681.val : V.v777681 →+* V.w045115) (w223371 V θ hb o) := by
    rintro (_ | i)
    · change w069021 V (C θ) / w069021 V 1 = _
      rw [w472960, map_one, div_one]
      rfl
    · rfl
  have w000881 : ∀ o, w021680 V x hx (z o) = o.elim (algebraMap k F θ) fun i => x i / x b := by
    rintro (_ | i)
    · change w021680 V x hx ⟨w069021 V (C θ) / w069021 V 1, C θ, 1, h1, rfl⟩ = _
      rw [w196334 V hx _ _ h1]
      simp
    · change w021680 V x hx ⟨w069021 V (X i) / w069021 V (X b), X i, X b, w755456, rfl⟩ = _
      rw [w196334 V hx _ _ w755456]
      simp
  have h2 := w306758 (V.v777681.val : V.v777681 →+* V.w045115)
    (w223371 V θ hb) f
  have h3 := w306758 (w473384 V x hx).subtype z f
  rw [show (fun i => (w473384 V x hx).subtype (z i)) =
    fun i => (V.v777681.val : V.v777681 →+* V.w045115) (w223371 V θ hb i) from
      funext hz, ← h2, hf, map_zero] at h3
  have w579418 : aeval z f = 0 := Subtype.ext h3
  have w694113 := w306758 (w021680 V x hx) z f
  rw [w579418, map_zero] at w694113
  rw [show (fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b) =
    fun i => w021680 V x hx (z i) from funext fun o => (w000881 o).symm]
  exact w694113.symm


end w439130.V.w052580.w552718
