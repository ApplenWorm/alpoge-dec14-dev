import P.M84950

noncomputable section
open scoped Classical

namespace w403962.w179356.v298554.w638307
open w439130 w439130.V w439130.V.w704960 MvPolynomial w439130.V.w618655

variable {ι : Type} [Fintype ι]

theorem w266774 {κ : Type} (φ : ι → MvPolynomial κ ℤ) (p : MvPolynomial ι ℤ) (j : κ) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (bind₁ φ), ite_mul,
      Finset.sum_ite_eq]

omit [Fintype ι] in
theorem w922060 {κ : Type} (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (p : MvPolynomial ι ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem w499235 {κ : Type} (x : κ → ℚ) (j m : κ) :
    aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  by_cases h : m = j
  · subst h; simp
  · simp [pderiv_X_of_ne (Ne.symm h), h]

theorem w936606 {κ : Type} (x : κ → ℚ) (j m : κ) (c : ℤ) :
    aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  rw [map_add, pderiv_C, add_zero, w499235]

theorem w932281 {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) :
    ∑ m, u m * aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = u j := by
  simp only [w499235, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem w636580 {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) (c : ℤ) :
    ∑ m, u m * aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = u j := by
  simp only [w936606, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem w232889 {κ : Type} [Fintype κ] (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (y : ι → ℚ)
    (coord : ι → κ) (hy : ∀ l, aeval x (φ l) = y l)
    (hφ : ∀ l m, aeval x (pderiv m (φ l)) = if m = coord l then 1 else 0) (u : κ → ℚ)
    (p : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval x (pderiv m (aeval φ p)) = w578634 y (u ∘ coord) p := by
  have w107972 : ∀ q, aeval x (aeval φ q) = aeval y q := fun q => by
    rw [w922060]; simp only [hy]
  simp only [w266774, map_sum, map_mul, w107972, hφ, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, w578634, Function.comp_apply]

theorem w729053 {κ : Type} (j : κ) (c : ℤ) :
    (X j + C c : MvPolynomial κ ℤ).totalDegree ≤ 1 ∧ w526300 (X j + C c : MvPolynomial κ ℤ) ≤
        1 + c.natAbs := by
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; omega
  · refine (w187810 _ _).trans ?_
    have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
    rw [h1, C_apply, w289370, w289370]
    simp

theorem w354196 {κ : Type} {N : ℕ} (hN : 2 ≤ N) (j : κ) : w759676.v721114 N 1 (X j : MvPolynomial κ
    ℤ) := by
  have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
  refine ⟨by rw [totalDegree_X], ?_⟩
  show w526300 (X j : MvPolynomial κ ℤ) ≤ _
  rw [h1, w289370]
  simp; omega

theorem w071623 {κ : Type} {N c : ℕ} (hN : 2 ≤ N) {P : MvPolynomial κ ℤ}
    (h : v992012 c P) :
    w759676.v721114 N c P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hN c)⟩

section System
variable {Φ : Type} [Fintype Φ] {s : ℕ} (e : Fin s ↪ ι) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)

abbrev w932892 := {l : ι // l ∉ Set.range e}

abbrev w383403 := {i : Φ // aeval y (ξ i) ≠ 0}

abbrev v262029 := w932892 e ⊕ Unit ⊕ w383403 y ξ

def shift (l : ι) : ℤ := if y l = 0 then 1 else 0

omit [Fintype ι] in
theorem w848253 (l : ι) : y l + shift y l ≠ 0 := by
  unfold shift; split_ifs with h <;> simp [h]

omit [Fintype ι] in
theorem w456878 (l : ι) : (shift y l).natAbs ≤ 1 := by
  unfold shift; split_ifs <;> simp

theorem v547014 : Fintype.card ι = s + Fintype.card (w932892 e) := by
  have := Fintype.card_congr ((Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl (w932892 e))).trans (Equiv.sumCompl fun l => l ∈ Set.range e))
  rw [Fintype.card_sum, Fintype.card_fin] at this
  exact this.symm

variable {r : ℕ} (E : Fin r ≃ v262029 e y ξ)

def v724479 (l : ι) : Fin s ⊕ Fin r :=
  if h : l ∈ Set.range e then .inl ((Equiv.ofInjective e e.injective).symm ⟨l, h⟩) else .inr
      (E.symm (.inl ⟨l, h⟩))

omit [Fintype ι] [Fintype Φ] in
theorem v761953 (a : Fin s) : v724479 e y ξ E (e a) = .inl a := by
  have h : e a ∈ Set.range e := ⟨a, rfl⟩
  rw [v724479, dif_pos h]
  exact congrArg Sum.inl (Equiv.ofInjective_symm_apply e.injective a)

omit [Fintype ι] [Fintype Φ] in
theorem w616013 (l : w932892 e) : v724479 e y ξ E l = .inr (E.symm (.inl l)) := by
  rw [v724479, dif_neg l.2]

def v080867 : v262029 e y ξ → ℚ
  | .inl l => y l + shift y l
  | .inr (.inl _) => 2
  | .inr (.inr i) => aeval y (ξ i)

def v779970 : Fin s ⊕ Fin r → ℚ := Sum.elim (fun a => y (e a)) fun k => v080867 e y ξ (E k)

def subst (l : ι) : MvPolynomial (Fin s ⊕ Fin r) ℤ := X (v724479 e y ξ E l) + C (-shift y l)

omit [Fintype ι] [Fintype Φ] in
theorem w164211 (hy : ∀ a, y (e a) ≠ 0) (l : ι) : aeval (v779970 e y ξ E) (subst e y ξ E l) =
    y l := by
  by_cases h : l ∈ Set.range e
  · obtain ⟨a, rfl⟩ := h
    simp [subst, v761953, v779970, shift, hy a]
  · have := w616013 e y ξ E ⟨l, h⟩
    simp only at this
    simp [subst, this, v779970, v080867]

omit [Fintype ι] [Fintype Φ] in
theorem w918350 (hy : ∀ a, y (e a) ≠ 0) (P : MvPolynomial ι ℤ) :
    aeval (v779970 e y ξ E) (aeval (subst e y ξ E) P) = aeval y P := by
  rw [w922060]; simp only [w164211 e y ξ E hy]

omit [Fintype Φ] in
theorem w951037 (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (P : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval (v779970 e y ξ E) (pderiv m (aeval (subst e y ξ E) P)) =
        w578634 y (u ∘ v724479 e y ξ E) P :=
  w232889 _ _ _ _ (w164211 e y ξ E hy) (fun _ _ => w936606 _ _ _ _) u P

variable (ρ : ι → MvPolynomial ι ℤ)

def w399135 : v262029 e y ξ → MvPolynomial (Fin s ⊕ Fin r) ℤ
  | .inl l => aeval (subst e y ξ E) (ρ l)
  | .inr (.inl u) => X (.inr (E.symm (.inr (.inl u)))) + C (-2)
  | .inr (.inr i) => X (.inr (E.symm (.inr (.inr i)))) - aeval (subst e y ξ E) (ξ i)

omit [Fintype Φ] in
theorem w970019 (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (l : w932892 e) :
    ∑ m, u m * aeval (v779970 e y ξ E) (pderiv m (w399135 e y ξ E ρ (.inl l))) =
      w578634 y (u ∘ v724479 e y ξ E) (ρ l) :=
  w951037 e y ξ E hy u (ρ l)

omit [Fintype ι] [Fintype Φ] in
theorem w266443 (u : Fin s ⊕ Fin r → ℚ) (t : Unit) :
    ∑ m, u m * aeval (v779970 e y ξ E) (pderiv m (w399135 e y ξ E ρ (.inr (.inl t)))) =
      u (.inr (E.symm (.inr (.inl t)))) :=
  w636580 _ _ _ _

omit [Fintype Φ] in
theorem w036041 (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (i : w383403 y ξ) :
    ∑ m, u m * aeval (v779970 e y ξ E) (pderiv m (w399135 e y ξ E ρ (.inr (.inr i)))) =
      u (.inr (E.symm (.inr (.inr i)))) - w578634 y (u ∘ v724479 e y ξ E) (ξ i) := by
  simp only [w399135, map_sub, mul_sub, Finset.sum_sub_distrib, w932281,
      w951037 e y ξ E hy]

def v205745 (ρ : ι → MvPolynomial ι ℤ) : (ι → ℚ) →ₗ[ℚ] (Fin s → ℚ) × (w932892 e → ℚ) where
  toFun v := (fun a => v (e a), fun l => w578634 y v (ρ l))
  map_add' v w := by
    ext <;> simp [w578634, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext <;> simp [w578634, Finset.mul_sum, mul_assoc]

theorem w169103 {ρ : ι → MvPolynomial ι ℤ} (hT : w991101 (Finset.univ.map e) ρ y) :
    Function.Injective (v205745 e y ρ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v w573381
  refine hT.2 v (fun l hl => ?_) fun i hi => ?_
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
    have := congrFun (congrArg Prod.fst w573381) a
    simpa [v205745] using this
  · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ => hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
    have := congrFun (congrArg Prod.snd w573381) ⟨i, hi'⟩
    simp only [v205745, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Pi.zero_apply] at this
    exact this

theorem w849313 {ρ : ι → MvPolynomial ι ℤ} (hT : w991101 (Finset.univ.map e) ρ y) :
    Function.Surjective (v205745 e y ρ) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (w169103 e y hT)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, v547014 e]

theorem w246917 {ρ : ι → MvPolynomial ι ℤ} (hT : w991101 (Finset.univ.map e) ρ y) :
    ∃ v : Fin s → ι → ℚ, (∀ a b, v a (e b) = if a = b then 1 else 0) ∧ ∀ a (l : w932892 e),
        w578634 y (v a) (ρ l) = 0 := by
  choose v w573381 using fun a : Fin s => w849313 e y hT
      ((fun b => if a = b then 1 else 0), 0)
  refine ⟨v, fun a b => ?_, fun a l => ?_⟩
  · have := congrFun (congrArg Prod.fst (w573381 a)) b
    simpa [v205745] using this
  · have := congrFun (congrArg Prod.snd (w573381 a)) l
    simp only [v205745, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    exact this

omit [Fintype ι] in
theorem w909421 {v : Fin s → ι → ℚ}
    (w573381 : ∀ a b, v a (e b) = if a = b then 1 else 0) :
    LinearIndependent ℚ v := by
  refine LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ e) ?_
  convert (Pi.basisFun ℚ (Fin s)).linearIndependent using 1
  funext a b
  rw [Function.comp_apply, LinearMap.funLeft_apply, Pi.basisFun_apply]
  simp only [w573381]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

omit [Fintype Φ] in
theorem w158279 (hy : ∀ a, y (e a) ≠ 0) (hT : w991101 (Finset.univ.map e) ρ y) :
    aeval (v779970 e y ξ E) (w820376.w057328.v882934
        fun k => w399135 e y ξ E ρ (E k)) ≠ 0 := by
  rw [w820376.w057328.v882934, AlgHom.map_det]
  intro hd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  set u : Fin s ⊕ Fin r → ℚ := Sum.elim 0 w
  have w908846 : ∀ q, ∑ m, u m * aeval (v779970 e y ξ E) (pderiv m (w399135 e y ξ E ρ q)) = 0 := by
    intro q
    have := congrFun hw (E.symm q)
    rw [Fintype.sum_sum_type]
    simpa [Matrix.mulVec, dotProduct, u, mul_comm] using this
  have w573381 : u ∘ v724479 e y ξ E = 0 := by
    refine hT.2 _ (fun l hl => ?_) fun i hi => ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
      simp [v761953, u]
    · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ =>
          hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
      have := w908846 (.inl ⟨i, hi'⟩)
      rw [w970019 e y ξ E ρ hy] at this
      exact this
  apply hw0
  funext k
  obtain ⟨q, rfl⟩ := E.symm.surjective k
  rcases q with l | t | i
  · have := congrFun w573381 l
    simpa [w616013, u] using this
  · have := w908846 (.inr (.inl t))
    rw [w266443] at this
    simpa [u] using this
  · have := w908846 (.inr (.inr i))
    rw [w036041 e y ξ E ρ hy, w573381] at this
    simpa [w578634, u] using this

def w688730 (v : Fin s → ι → ℚ) (a : Fin s) : v262029 e y ξ → ℚ
  | .inl l => v a l
  | .inr (.inl _) => 0
  | .inr (.inr i) => w578634 y (v a) (ξ i)

def v466447 (v : Fin s → ι → ℚ) : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ :=
  Matrix.of fun a => Sum.elim (fun b => if a = b then 1 else 0) fun k =>
      w688730 e y ξ v a (E k)

omit [Fintype Φ] in
theorem w289093 {v : Fin s → ι → ℚ} (w573381 : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (a : Fin s) :
    v466447 e y ξ E v a ∘ v724479 e y ξ E = v a := by
  funext l
  by_cases h : l ∈ Set.range e
  · obtain ⟨b, rfl⟩ := h
    simp [v466447, v761953, w573381]
  · have h' : v724479 e y ξ E l = .inr (E.symm (.inl ⟨l, h⟩)) := w616013 e y ξ E ⟨l, h⟩
    simp [v466447, h', w688730]

omit [Fintype Φ] in
theorem v340458 (hy : ∀ a, y (e a) ≠ 0) {v : Fin s → ι → ℚ}
    (w573381 : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (w447984 : ∀ a (l : w932892 e), w578634 y (v a) (ρ l) = 0) :
    w820376.w552837.v864413
        (fun k => w399135 e y ξ E ρ (E k)) (v779970 e y ξ E) (v466447 e y ξ E v) := by
  refine ⟨fun a b => by simp [v466447], fun a k => ?_⟩
  have key : ∀ q, ∑ m, v466447 e y ξ E v a m * aeval (v779970 e y ξ E)
      (pderiv m (w399135 e y ξ E ρ q)) = 0 := by
    rintro (l | t | i)
    · rw [w970019 e y ξ E ρ hy, w289093 e y ξ E w573381]
      exact w447984 a l
    · rw [w266443]
      simp [v466447, w688730]
    · rw [w036041 e y ξ E ρ hy, w289093 e y ξ E w573381]
      simp [v466447, w688730]
  simpa [mul_comm] using key (E k)

omit [Fintype ι] [Fintype Φ] in
theorem w390204 {N : ℕ} (hN : 2 ≤ N) (l : ι) : w759676.v721114 N 1 (subst e y ξ E l) := by
  obtain ⟨h1, h2⟩ := w729053 (v724479 e y ξ E l) (-shift y l)
  refine ⟨h1, h2.trans ?_⟩
  have := w456878 y l
  rw [Int.natAbs_neg, pow_one]
  omega

omit [Fintype ι] [Fintype Φ] in
theorem w119236 {N b c : ℕ} (hN : 2 ≤ N) (hρ : ∀ i, w759676.v721114 N b (ρ i))
    (hξ : ∀ i, v992012 c (ξ i))
    (q : v262029 e y ξ) : w759676.v721114 N (2 * (b + c) + 2) (w399135 e y ξ E ρ q) := by
  rcases q with l | t | i
  · have h := (w759676.w848758 ι N b 1 (ρ l) (ρ l) hN).2.2.2.2.2 _ (subst e y ξ E) (hρ l)
        (w390204 e y ξ E hN)
    exact (w759676.w848758 _ N _ (2 * (b + c) + 2) _ 0 hN).1 h (by omega)
  · simp only [w399135]
    obtain ⟨h1, h2⟩ := w729053 (Sum.inr (E.symm (.inr (.inl t))) : Fin s ⊕ Fin r) (-2)
    refine ⟨h1.trans (by omega), h2.trans ?_⟩
    calc 1 + (-2 : ℤ).natAbs ≤ 2 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
      _ ≤ N ^ (2 * (b + c) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hs := (w759676.w848758 ι N c 1 (ξ i) (ξ i) hN).2.2.2.2.2 _ (subst e y ξ E)
        (w071623 hN (hξ i))
      (w390204 e y ξ E hN)
    have hn := (w759676.w848758 _ N 0 (c + c * 1) (aeval (subst e y ξ E) (ξ i)) 0 hN).2.1 hs
    have hsum := (w759676.w848758 _ N 1 (c + c * 1) (X (.inr (E.symm (.inr (.inr i)))))
      (-aeval (subst e y ξ E) (ξ i)) hN).2.2.1 (w354196 hN _) hn
    simp only [w399135]
    rw [sub_eq_add_neg]
    exact (w759676.w848758 _ N _ (2 * (b + c) + 2) _ 0 hN).1 hsum (by omega)

omit [Fintype Φ] in
theorem w357429 (hy : ∀ a, y (e a) ≠ 0) (hT : w991101 (Finset.univ.map e) ρ y)
    (q : v262029 e y ξ) :
    aeval (v779970 e y ξ E) (w399135 e y ξ E ρ q) = 0 := by
  rcases q with l | t | i
  · simp only [w399135]
    rw [w918350 e y ξ E hy]
    refine hT.1 l fun hl => l.2 ?_
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hl
    exact ⟨a, ha⟩
  · norm_num [w399135, v779970, v080867]
  · simp only [w399135]
    rw [map_sub, w918350 e y ξ E hy]
    simp [v779970, v080867]

omit [Fintype ι] [Fintype Φ] in
theorem w971493 (hy : ∀ a, y (e a) ≠ 0) (k : Fin s ⊕ Fin r) : v779970 e y ξ E k ≠ 0 := by
  rcases k with a | k
  · exact hy a
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · simpa [v779970, v080867] using w848253 y l
    · norm_num [v779970, v080867]
    · simpa [v779970, v080867] using i.2

omit [Fintype ι] [Fintype Φ] in
theorem w387994 {c : ℕ} (hξ : ∀ i, v992012 c (ξ i)) (k : Fin s ⊕ Fin r) :
    ∃ P : MvPolynomial ι ℤ, v992012 (c + 2) P ∧ v779970 e y ξ E k = aeval y P := by
  rcases k with a | k
  · exact ⟨X (e a), (w759676.w848758 ι 2 1 (c + 2) (X (e a)) 0 le_rfl).1 (w354196 le_rfl _)
        (by omega),
      by simp [v779970]⟩
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · refine ⟨X (l : ι) + C (shift y l), ?_, ?_⟩
      swap
      · simp only [map_add, aeval_X, aeval_C]
        simp [v779970, v080867]
      obtain ⟨h1, h2⟩ := w729053 (l : ι) (shift y l)
      have := w456878 y l
      refine ⟨h1.trans (by omega), h2.trans ?_⟩
      calc 1 + (shift y l).natAbs ≤ 2 ^ 1 := by omega
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · refine ⟨C 2, ⟨by rw [totalDegree_C]; omega, ?_⟩, by simp [v779970, v080867]⟩
      show w526300 (C 2 : MvPolynomial ι ℤ) ≤ 2 ^ (c + 2)
      rw [C_apply, w289370]
      calc (2 : ℤ).natAbs = 2 ^ 1 := rfl
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · exact ⟨ξ i, (w759676.w848758 ι 2 c (c + 2) (ξ i) 0 le_rfl).1 (hξ i)
          (by omega), by simp [v779970, v080867]⟩

end System

end w403962.w179356.v298554.w638307

namespace w403962.w179356.v298554
open w439130 w439130.V w439130.V.w704960 w179356.v298554.w638307

theorem w444244 : w638307 := by
  intro N b c s ι Φ _ _ e ρ y ξ hN hρ hT hξ hy
  obtain ⟨v, w806057, w447984⟩ := w246917 e y hT
  let E := (Fintype.equivFin (v262029 e y ξ)).symm
  refine ⟨v, Fintype.card (v262029 e y ξ), fun k => w399135 e y ξ E ρ (E k), v779970 e y ξ E,
    v466447 e y ξ E v, fun i => .inr (E.symm (.inr (.inr i))), w909421 e w806057,
    Fintype.card_pos_iff.mpr ⟨.inr (.inl ())⟩, ?_,
    fun k => ⟨w119236 e y ξ E ρ hN hρ hξ (E k), w357429 e y ξ E ρ hy hT (E k)⟩,
    w158279 e y ξ E ρ hy hT, w971493 e y ξ E hy, v340458 e y ξ E ρ hy w806057 w447984,
    fun a => rfl, fun i => ⟨by simp [v779970, v080867], fun a => by simp [v466447, w688730]⟩,
    w387994 e y ξ E hξ⟩
  have h1 := v547014 e
  have h2 : Fintype.card (w383403 y ξ) ≤ Fintype.card Φ := Fintype.card_subtype_le _
  simp only [v262029, Fintype.card_sum, Fintype.card_unit]
  omega

end w403962.w179356.v298554

end
