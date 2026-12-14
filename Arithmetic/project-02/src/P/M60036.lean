import P.M15797

noncomputable section

open scoped LaurentSeries
open MvPolynomial

namespace w439130.w705092.w541206.v228379
open v476208

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem w978992 (C : w569116 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [w569116.map]
  congr 1

private def w730568 (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

private theorem w327174 (ρ : R →+* R') (y : R⸨X⸩) (n : ℤ) :
    (w730568 ρ y).coeff n = ρ (y.coeff n) :=
  HahnSeries.map_coeff y ρ n

private theorem w680598 (ρ : R →+* R') (a : R) (y : R⸨X⸩) :
    w730568 ρ (a • y) = ρ a • w730568 ρ y := by
  ext n
  simp [w327174, HahnSeries.coeff_smul]

private def w044518 (C : w569116 R g) (i j : ℕ) : R⸨X⸩ :=
  C.f i * C.f j - ∑ l ∈ Finset.range (i + j + 4 * g + 1), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l

private theorem w651892 (C : w569116 R g) (ρ : R →+* R') (i j : ℕ) :
    w044518 (C.map ρ) i j = w730568 ρ (w044518 C i j) := by
  have hf : ∀ l, (C.map ρ).f l = w730568 ρ (C.f l) := fun _ => rfl
  simp only [w044518, hf, ← map_mul, map_sub, map_sum, w680598, w327174]

private theorem w956248 {C : w569116 R g} (hC : C.v225906) (i : ℕ) {n : ℤ}
    (hn : n < -((i + 2 * g : ℕ) : ℤ)) : (C.f i).coeff n = 0 := by
  by_cases hi : i ∈ C.w658876
  · rw [hC.zero i hi]
    rfl
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
  have hm : m ∉ C.w658876 := fun h => by
    have := (hC.range m h).2
    push_cast at hn
    omega
  rw [hC.w730648 i hi m hm]
  split_ifs with h
  · push_cast at hn
    omega
  · rfl

private theorem w482174 {C : w569116 R g} (hC : C.v225906) (i j l : ℕ)
    (hl : i + j + 4 * g < l) : (C.f i * C.f j).coeff (-(l : ℤ)) = 0 := by
  have hi : (((-((i + 2 * g : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ (C.f i).orderTop :=
    HahnSeries.le_orderTop_iff_forall.2 fun n hn =>
      w956248 hC i (by exact_mod_cast hn)
  have hj : (((-((j + 2 * g : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ (C.f j).orderTop :=
    HahnSeries.le_orderTop_iff_forall.2 fun n hn =>
      w956248 hC j (by exact_mod_cast hn)
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  refine lt_of_lt_of_le ?_ (le_trans (add_le_add hi hj) HahnSeries.orderTop_add_le_mul)
  rw [← WithTop.coe_add, WithTop.coe_lt_coe]
  push_cast
  omega

private theorem w680849 {C : w569116 R g} (hC : C.v225906) {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) (K : ℕ)
    (hK : ∀ l, K ≤ l → l ∉ C.w658876 → y.coeff (-(l : ℤ)) = 0) :
    y = ∑ l ∈ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  have w220495 : ∀ l : ℕ, y.coeff (-(l : ℤ)) • C.f l = c l • C.f l := by
    intro l
    by_cases hl : l ∈ C.w658876
    · simp [hC.zero l hl]
    congr 1
    rw [← hc, Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · simp [hC.w730648 l hl l hl]
    · intro m _ hml
      by_cases hm : m ∈ C.w658876
      · simp [hC.zero m hm]
      · rw [hC.w730648 m hm l hl]
        simp [Ne.symm hml]
    · intro hl'
      simp [Finsupp.notMem_support_iff.1 hl']
  calc y = ∑ l ∈ c.support, y.coeff (-(l : ℤ)) • C.f l := by
        conv_lhs => rw [← hc]
        rw [Finsupp.sum]
        exact Finset.sum_congr rfl fun l _ => (w220495 l).symm
    _ = ∑ l ∈ c.support ∪ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
        refine Finset.sum_subset Finset.subset_union_left fun l _ hl => ?_
        rw [w220495, Finsupp.notMem_support_iff.1 hl, zero_smul]
    _ = ∑ l ∈ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
        refine (Finset.sum_subset Finset.subset_union_right fun l _ hl => ?_).symm
        by_cases hg : l ∈ C.w658876
        · rw [hC.zero l hg, smul_zero]
        · rw [hK l (by simpa using hl) hg, zero_smul]

private theorem w351966 {C : w569116 R g} (hC : C.v225906) (i j : ℕ) :
    w044518 C i j = 0 := by
  rw [w044518, sub_eq_zero]
  exact w680849 hC (hC.mul i j) _ fun l hl _ =>
    w482174 hC i j l (by omega)

private def v064536 (C : w569116 R g) {N : ℕ} (co : Fin N → ℕ × ℤ) (v : Fin N → R) : Set R :=
  {a | (∃ i j n, a = (w044518 C i j).coeff n) ∨
    (∃ j i, j ∉ C.w658876 ∧ i ∉ C.w658876 ∧ a = (C.f j).coeff (-(i : ℤ)) - if i = j then 1 else 0) ∨
    ∃ k, a = C.v812463 co k - v k}

private theorem w357144 (C : w569116 R g) {N : ℕ} (co : Fin N → ℕ × ℤ)
    (v : Fin N → R) (σ : R →+* R') :
    (∀ a ∈ v064536 C co v, σ a = 0) ↔ (∀ i j, w044518 (C.map σ) i j = 0) ∧
      (∀ j ∉ C.w658876, ∀ i ∉ C.w658876, ((C.map σ).f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) ∧
      ∀ k, (C.map σ).v812463 co k = σ (v k) := by
  have hf : ∀ j n, ((C.map σ).f j).coeff n = σ ((C.f j).coeff n) := fun j n => HahnSeries.map_coeff (C.f j) σ n
  have w734129 : ∀ k, (C.map σ).v812463 co k = σ (C.v812463 co k) := fun k => HahnSeries.map_coeff _ σ _
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun j hj i hi => ?_, fun k => ?_⟩
    · ext n
      rw [w651892, w327174, h _ (Or.inl ⟨i, j, n, rfl⟩), HahnSeries.coeff_zero]
    · have := h _ (Or.inr (Or.inl ⟨j, i, hj, hi, rfl⟩))
      rw [map_sub, sub_eq_zero] at this
      rw [hf, this]
      split_ifs <;> simp
    · have := h _ (Or.inr (Or.inr ⟨k, rfl⟩))
      rw [map_sub, sub_eq_zero] at this
      rw [w734129, this]
  · rintro ⟨h₁, h₂, h₃⟩ a (⟨i, j, n, rfl⟩ | ⟨j, i, hj, hi, rfl⟩ | ⟨k, rfl⟩)
    · rw [← w327174, ← w651892, h₁, HahnSeries.coeff_zero]
    · rw [map_sub, ← hf, h₂ j hj i hi]
      split_ifs <;> simp
    · rw [map_sub, ← w734129, h₃, sub_self]

private theorem w613309 (σ : R →+* R') (ν : RingSeminorm R') (ν' : RingSeminorm R)
    (hν : ∀ a, ν' a = ν (σ a)) {s : ℕ} {y : R⸨X⸩} (h : w488775 ν' s y) : w488775 ν s (w730568 σ y) :=
  ⟨fun n hn => by rw [w327174, h.1 n hn, map_zero],
    fun w => by rw [w327174, ← hν]; exact h.2 w⟩

private def v576004 (σ : R →+* R') (ν : RingSeminorm R') : RingSeminorm R where
  toFun a := ν (σ a)
  map_zero' := by simp
  add_le' a b := by simp only [map_add]; exact map_add_le_add ν _ _
  neg' a := by simp only [map_neg]; exact map_neg_eq_map ν _
  mul_le' a b := by simp only [map_mul]; exact map_mul_le_mul ν _ _

theorem w451113 : w907446 := by
  intro _ w664007 g N S co hg hS w734129
  classical
  let J : Ideal (MvPolynomial (Option (Fin N)) ℤ) :=
    Ideal.span {(small g : MvPolynomial (Option (Fin N)) ℤ) * X none - 1}
  let R₁ := MvPolynomial (Option (Fin N)) ℤ ⧸ J
  let t₁ : R₁ := Ideal.Quotient.mk J (X none)
  have ht₁ : (small g : R₁) * t₁ = 1 := by
    rw [← sub_eq_zero, ← map_natCast (Ideal.Quotient.mk J), ← map_mul, ← map_one (Ideal.Quotient.mk J),
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let v : Fin N → R₁ := fun k => Ideal.Quotient.mk J (X (some k))
  let x : ℕ × ℤ → R₁ := fun p => if h : ∃ k, co k = p then v h.choose else 0
  obtain ⟨C₁, w473837, w428092, w700477⟩ := w664007 R₁ g S t₁ x hg hS ht₁
  let I : Ideal R₁ := Ideal.span (v064536 C₁ co v)
  let π : R₁ →+* R₁ ⧸ I := Ideal.Quotient.mk I
  obtain ⟨hπ₁, hπ₂, w837021⟩ := (w357144 C₁ co v π).1 fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ha)
  refine ⟨R₁ ⧸ I, inferInstance, π t₁, C₁.map π, ?_, ?_, w473837, ?_, ?_, ?_⟩
  · rw [← map_natCast π, ← map_mul, ht₁, map_one]
  · have w125541 := (w428092 (R₁ ⧸ I) π).1
    refine ⟨w473837 ▸ hS.1, w473837 ▸ hS.2, w125541.base.1, w125541.base.2.1, hπ₂, fun i j => ?_⟩
    have h0 := hπ₁ i j
    rw [w044518, sub_eq_zero] at h0
    rw [h0]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hcomp : (aeval (fun o : Option (Fin N) => o.elim (π t₁) ((C₁.map π).v812463 co))).toRingHom =
        π.comp (Ideal.Quotient.mk J) := by
      refine MvPolynomial.ringHom_ext (fun r => by simp) fun o => ?_
      cases o with
      | none => simp [t₁, π]
      | some k => simpa using w837021 k
    intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, congrArg (· P) hcomp⟩
  · intro L _ D w740289 w675665 w547519 w105040
    let ρ₀ : MvPolynomial (Option (Fin N)) ℤ →+* L :=
      eval₂Hom (Int.castRingHom L) fun o => o.elim (small g : L)⁻¹ (D.v812463 co)
    have w513829 : ∀ a ∈ J, ρ₀ a = 0 := by
      intro a ha
      refine (Ideal.span_le (I := RingHom.ker ρ₀)).2 ?_ ha
      rintro _ rfl
      simp [ρ₀, mul_inv_cancel₀ w740289]
    let ρ₁ : R₁ →+* L := Ideal.Quotient.lift J ρ₀ w513829
    have hC : C₁.map ρ₁ = D := by
      refine (w428092 L ρ₁).2 D inferInstance w675665 w547519 w105040 fun p hp => ?_
      have h : ∃ k, co k = p := by
        rw [← Set.mem_range, w734129]
        exact hp
      have hxp : x p = v h.choose := dite_eq_left_of_eq_true (eq_true h)
      rw [hxp, Ideal.Quotient.lift_mk, eval₂Hom_X']
      show D.c p.1 p.2 = D.c (co h.choose).1 (co h.choose).2
      rw [h.choose_spec]
    have hI : ∀ a ∈ I, ρ₁ a = 0 := by
      intro a ha
      refine (Ideal.span_le (I := RingHom.ker ρ₁)).2 ?_ ha
      intro b hb
      refine (w357144 C₁ co v ρ₁).2 ⟨fun i j => ?_, fun j hj i hi => ?_, fun k => ?_⟩ b hb
      · rw [hC]
        exact w351966 w675665 i j
      · rw [hC]
        exact w675665.w730648 j (by rw [← hC]; exact hj) i (by rw [← hC]; exact hi)
      · rw [hC, Ideal.Quotient.lift_mk, eval₂Hom_X']
        rfl
    refine ⟨Ideal.Quotient.lift I ρ₁ hI, ?_⟩
    rw [w978992, Ideal.Quotient.lift_comp_mk, hC]
  · intro R' _ ρ ν w563615 w068953 w732638 j
    have hx : ∀ p, v576004 (ρ.comp π) ν (x p) ≤ 2 := by
      intro p
      by_cases h : ∃ k, co k = p
      · have hk := w837021 h.choose
        have hxp : x p = v h.choose := dite_eq_left_of_eq_true (eq_true h)
        show ν (ρ (π (x p))) ≤ 2
        rw [hxp]
        rw [← hk]
        exact w732638 h.choose
      · have hxp : x p = 0 := dite_eq_right_of_eq_false (eq_false h)
        show ν (ρ (π (x p))) ≤ 2
        rw [hxp, map_zero, map_zero, map_zero]
        norm_num
    have := w700477 (v576004 (ρ.comp π) ν) (by show ν (ρ (π 1)) ≤ 1; rw [map_one, map_one]; exact w563615) w068953 hx j
    rw [w978992]
    exact w613309 (ρ.comp π) ν _ (fun _ => rfl) this

end w439130.w705092.w541206.v228379
