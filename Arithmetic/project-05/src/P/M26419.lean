module
public import P.M11831
public import P.M50436

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w190676
open MvPolynomial w439130.V.w618655

variable {E ι : Type} [Field E] {r : ℕ}

abbrev v115311 (r : ℕ) (ι : Type) : Type := (ℕ × (Fin r →₀ ℕ)) ⊕ (Fin r × ι)

def w550701 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) : v115311 r ι → E :=
  Sum.elim (fun a => (P.coeff a.1).coeff a.2) fun a => ℓ a.1 a.2

def w809924 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) :
    MvPolynomial (ι ⊕ v115311 r ι) ℤ →+* MvPolynomial ι E :=
  (map (aeval (w550701 ℓ P)).toRingHom).comp (sumAlgEquiv ℤ ι (v115311 r ι)).toRingEquiv.toRingHom

theorem w294957 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (i : ι) :
    w809924 ℓ P (X (.inl i)) = X i := by
  simp [w809924, sumAlgEquiv_X_inl]

theorem w886778 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (a : v115311 r ι) :
    w809924 ℓ P (X (.inr a)) = C (w550701 ℓ P a) := by
  simp [w809924, sumAlgEquiv_X_inr]

variable [Fintype ι]

def w688034 (j : Fin r) : MvPolynomial (ι ⊕ v115311 r ι) ℤ :=
  ∑ i, X (.inr (.inr (j, i))) * X (.inl i)

def w383390 (t : ι → ℕ) : MvPolynomial (ι ⊕ v115311 r ι) ℤ :=
  ∑ i, (t i : MvPolynomial (ι ⊕ v115311 r ι) ℤ) * X (.inl i)

def w762893 (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial (ι ⊕ v115311 r ι) ℤ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
    X (.inr (.inl (k, α))) * (∏ j ∈ α.support, w688034 j ^ α j) * w383390 t ^ k

theorem w015824 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    v748800 ℓ P t = ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
      C ((P.coeff k).coeff α) * (∏ j ∈ α.support, v489398 ℓ j ^ α j) * w444146 t ^ k := by
  rw [v748800, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq, Finset.sum_mul, algebraMap_eq]

theorem w004352 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    w809924 ℓ P (w762893 P t) = v748800 ℓ P t := by
  have hf : ∀ j, w809924 ℓ P (w688034 j) = v489398 ℓ j := fun j => by
    simp [w688034, v489398, w294957, w886778, w550701]
  have hg : w809924 ℓ P (w383390 t) = w444146 t := by
    simp [w383390, w444146, w294957]
  rw [w015824]
  simp only [w762893, map_sum, map_mul, map_prod, map_pow, w886778, hf, hg]
  rfl

theorem w286351 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (β : ι →₀ ℕ) :
    (v748800 ℓ P t).coeff β =
      aeval (w550701 ℓ P) ((sumAlgEquiv ℤ ι (v115311 r ι) (w762893 P t)).coeff β) := by
  rw [← w004352]
  exact coeff_map _ _ _

private theorem w309523 {q : MvPolynomial (Fin r) E} {α : Fin r →₀ ℕ} (hα : α ∈ q.support)
    (j : Fin r) : α j ≤ q.totalDegree := by
  refine le_trans ?_ (le_totalDegree hα)
  by_cases h : j ∈ α.support
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.mem_support_iff, not_not] at h
    rw [h]
    exact Nat.zero_le _

private theorem w797177 {q : MvPolynomial (Fin r) E} {m : ℕ} (hq : q.totalDegree ≤ m) :
    q.support.card ≤ (m + 1) ^ r := by
  have h := Finset.card_le_card_of_injOn (s := q.support) (t := (Finset.univ : Finset (Fin r → Fin (m + 1))))
    (fun α j => (⟨α j % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1))) (fun _ _ => Finset.mem_univ _) ?_
  · simpa using h
  intro α hα α' hα' he
  ext j
  have h1 := (w309523 (Finset.mem_coe.1 hα) j).trans hq
  have h2 := (w309523 (Finset.mem_coe.1 hα') j).trans hq
  have := congrArg Fin.val (congrFun he j)
  dsimp only at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem w433696 {m : ℕ} (hι : Fintype.card ι ≤ m) (j : Fin r) :
    v992012 (m + 2) (w688034 (ι := ι) j) := by
  unfold w688034
  refine w461152.w586498 ?_ (w082989.w418337 Finset.univ _ fun i _ =>
    w082989.w248387 (w461152.w721313 _) (w461152.w721313 _))
  rw [Finset.card_univ]
  omega

theorem w004873 {m : ℕ} (hι : Fintype.card ι ≤ m) {t : ι → ℕ} (ht : ∀ i, t i ≤ m) :
    v992012 (2 * m + 1) (w383390 (r := r) t) := by
  unfold w383390
  refine w461152.w586498 ?_ (w082989.w418337 Finset.univ _ fun i _ =>
    w082989.w248387 (g := m) ?_ (w461152.w721313 _))
  · rw [Finset.card_univ]
    omega
  · have h := w461152.w191211 (σ := ι ⊕ v115311 r ι) (g := m) (t i : ℤ)
      (by rw [Int.natAbs_natCast]; exact (ht i).trans (Nat.lt_two_pow_self).le)
    rwa [map_natCast] at h

private theorem v022012 (m : ℕ) :
    1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m + (m + 1) ≤ (m + 2) ^ (m + 4) := by
  have h1 : (m + 1) ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
  obtain ⟨a, ha⟩ : ∃ a, (m + 2) ^ m = a + 1 := ⟨(m + 2) ^ m - 1, by have := Nat.one_le_pow m (m + 2) (by omega); omega⟩
  have hX : 1 ≤ (m + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h4 : a ≤ a * (m + 2) ^ 4 := Nat.le_mul_of_pos_right a hX
  have h5 : 1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ≤ (m + 2) ^ 4 := by
    nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  rw [pow_add, ha]
  rw [ha] at h1
  nlinarith

theorem w591614 {m : ℕ} {P : Polynomial (MvPolynomial (Fin r) E)} {t : ι → ℕ} (hr : r ≤ m)
    (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (w513159 : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) :
    v992012 ((m + 2) ^ (m + 4)) (w762893 P t) := by
  refine w461152.w586498 (v022012 m) ?_
  unfold w762893
  have w220495 : ∀ k ∈ Finset.range (P.natDegree + 1), ∀ α ∈ (P.coeff k).support,
      v992012 (1 + m * (m * (m + 2)) + m * (2 * m + 1))
        (X (.inr (.inl (k, α))) * (∏ j ∈ α.support, w688034 (ι := ι) j ^ α j) * w383390 t ^ k) := by
    intro k hk α hα
    have hk' : k ≤ m := by
      have := Finset.mem_range.1 hk
      omega
    have w728137 : v992012 (m * (m * (m + 2))) (∏ j ∈ α.support, w688034 (ι := ι) j ^ α j) := by
      refine w461152.w586498 ?_ (w461152.w524220 α.support _ fun j _ =>
        w461152.w586498 (Nat.mul_le_mul_right _ ((w309523 hα j).trans (hPc k)))
          (w082989.w266155 (w433696 hι j) (α j)))
      refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans ?_)
      simpa using hr
    have w494155 : v992012 (m * (2 * m + 1)) (w383390 (r := r) t ^ k) :=
      w461152.w586498 (Nat.mul_le_mul_right _ hk') (w082989.w266155 (w004873 hι ht) k)
    exact w082989.w248387 (w082989.w248387 (w461152.w721313 _) w728137) w494155
  have hinner : ∀ k ∈ Finset.range (P.natDegree + 1),
      v992012 (1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m) (∑ α ∈ (P.coeff k).support,
        X (.inr (.inl (k, α))) * (∏ j ∈ α.support, w688034 (ι := ι) j ^ α j) * w383390 t ^ k) :=
    fun k hk => w461152.w586498
      (Nat.add_le_add_left ((w797177 (hPc k)).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hr)) _)
      (w082989.w418337 _ _ (w220495 k hk))
  refine w461152.w586498 ?_ (w082989.w418337 _ _ hinner)
  rw [Finset.card_range]
  omega

theorem w485024 {m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (w513159 : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) : (v748800 ℓ P t).totalDegree ≤ 2 * m := by
  have w365541 : ∀ j, (v489398 ℓ j).totalDegree ≤ 1 := fun j => totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have w494155 : (w444146 (E := E) t).totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [← map_natCast (C (σ := ι)), totalDegree_C, totalDegree_X])
  rw [w015824]
  refine totalDegree_finsetSum_le fun k hk => totalDegree_finsetSum_le fun α hα => ?_
  have hk' : k ≤ m := by
    have := Finset.mem_range.1 hk
    omega
  have h1 : (C ((P.coeff k).coeff α) * ∏ j ∈ α.support, v489398 ℓ j ^ α j).totalDegree ≤ m := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (α j) (w365541 j))).trans ?_)
    exact (le_totalDegree hα).trans (hPc k)
  have h2 : (w444146 t ^ k).totalDegree ≤ m :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k w494155).trans (by omega))
  exact (totalDegree_mul _ _).trans (by omega)

private theorem w968506 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, w461152.w586498 h hb, hH⟩

theorem w406970 {G : ℕ → ℕ} (hG : v074912.v801307 G) (B : w198150) {E ι : Type} [Field E]
    [Algebra E B.K] [Fintype ι] {r m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (hr : r ≤ m) (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (w513159 : P.natDegree ≤ m)
    (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) (hℓ : ∀ k i, w854558 m B.y (algebraMap E B.K (ℓ k i)))
    (hPs : ∀ k α, w854558 m B.y (algebraMap E B.K ((P.coeff k).coeff α))) :
    (v748800 ℓ P t).totalDegree ≤ 2 * m ∧
      ∀ β, w854558 (G ((m + 2) ^ (m + 4))) B.y (algebraMap E B.K ((v748800 ℓ P t).coeff β)) := by
  refine ⟨w485024 ℓ P t w513159 hPc, fun β => ?_⟩
  have w575453 : m ≤ (m + 2) ^ (m + 4) := le_trans (by omega) (v022012 m)
  have hw : ∀ v, w854558 ((m + 2) ^ (m + 4)) B.y (algebraMap E B.K (w550701 ℓ P v)) := by
    rintro (⟨k, α⟩ | ⟨j, i⟩)
    · exact w968506 w575453 (hPs k α)
    · exact w968506 w575453 (hℓ j i)
  refine (hG B _ (v115311 r ι)).1 _ _ hw ⟨(sumAlgEquiv ℤ ι (v115311 r ι) (w762893 P t)).coeff β, 1,
    w461152.w887712 (w591614 hr hι ht w513159 hPc) β, ?_, by simp, ?_⟩
  · simpa using w461152.w191211 (σ := v115311 r ι) (g := (m + 2) ^ (m + 4)) 1 (by simp [Nat.one_le_two_pow])
  · rw [map_one, one_mul, w286351, ← aeval_algebraMap_apply]
    rfl

end w190676
end w387988.w430892
