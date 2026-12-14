module
public import P.M51105
public import P.M42019

@[expose] public section

noncomputable section
namespace w439130.w364882
namespace w112699

open w439130.V.w618655 w439130.w077964
open scoped Nat

section Weighted
variable {σ k : Type*} [Field k]

def w238596 (w : ℕ) : Polynomial (MvPolynomial σ k) →+* MvPolynomial (Option σ) k :=
  Polynomial.eval₂RingHom (MvPolynomial.rename some).toRingHom (MvPolynomial.X none ^ w)

theorem w303374 (w : ℕ) (P : Polynomial (MvPolynomial σ k)) :
    w238596 w P = ∑ i ∈ P.support,
        MvPolynomial.rename some (P.coeff i) * MvPolynomial.X none ^ (w * i) := by
  simp [w238596, Polynomial.eval₂_eq_sum, Polynomial.sum_def, pow_mul]

theorem w141648 {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ) (m : σ →₀
    ℕ) :
    (w238596 w P).coeff (m.mapDomain some + Finsupp.single none (w * j)) = (P.coeff j).coeff m :=
        by
  classical
  have hnone : ∀ u : σ →₀ ℕ, u.mapDomain some none = 0 := fun u =>
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  rw [w303374, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial', mul_one]
  rw [Finset.sum_eq_single j]
  · simp only [le_add_self, ↓reduceIte]
    rw [add_tsub_cancel_right,
      MvPolynomial.coeff_rename_mapDomain _ (Option.some_injective _)]
  · intro i _ hij
    split_ifs with hle
    · apply MvPolynomial.coeff_rename_eq_zero
      intro u hu
      have h1 := congrArg (fun d : Option σ →₀ ℕ => d none) hu
      have h2 := hle none
      simp [hnone] at h1 h2
      exact absurd (Nat.eq_of_mul_eq_mul_left hw (by omega)) hij
    · rfl
  · intro hj
    rw [Polynomial.notMem_support_iff.1 hj]
    simp

theorem w418431 {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ)
    (hj : P.coeff j ≠ 0) : (P.coeff j).totalDegree + w * j ≤ (w238596 w P).totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (P.coeff j).support
    (MvPolynomial.support_nonempty.2 hj) (fun s => s.sum fun _ e => e)
  have hmem : m.mapDomain some + Finsupp.single none (w * j) ∈ (w238596 w P).support := by
    rw [MvPolynomial.mem_support_iff, w141648 hw]
    exact MvPolynomial.mem_support_iff.1 hm
  have := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at this
  rw [MvPolynomial.totalDegree, hmax]
  exact this

theorem w479974 {w : ℕ} (hw : 0 < w) {P : Polynomial (MvPolynomial σ k)} {j : ℕ} (hj :
    P.coeff j = 1) :
    w238596 w P ≠ 0 := by
  intro h
  have := w141648 hw P j 0
  rw [h, hj] at this
  simp at this

theorem w801795 {w c : ℕ} (P : Polynomial (MvPolynomial σ k))
    (h : ∀ i ≤ P.natDegree,
        (P.coeff i).totalDegree + w * i ≤ c) : (w238596 w P).totalDegree ≤ c := by
  rw [w303374]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add
      (MvPolynomial.totalDegree_rename_le _ _)
    ?_).trans (h i (Polynomial.le_natDegree_of_mem_supp i hi)))
  rw [MvPolynomial.totalDegree_X_pow]

theorem w145695 {w : ℕ} (hw : 0 < w) {A B P : Polynomial (MvPolynomial σ k)} (hA :
    A.Monic)
    (hB : B.Monic) (hAB : A * B = P)
    (hP : ∀ i ≤ P.natDegree, (P.coeff i).totalDegree + w * i ≤ w * P.natDegree) (j : ℕ) :
    (A.coeff j).totalDegree ≤ w * A.natDegree := by
  have w671926 := w479974 (w := w) hw hA.coeff_natDegree
  have hB0 := w479974 (w := w) hw hB.coeff_natDegree
  have w138681 := w418431 hw A _ (by rw [hA.coeff_natDegree]; exact one_ne_zero)
  have w222776 := w418431 hw B _ (by rw [hB.coeff_natDegree]; exact one_ne_zero)
  rw [hA.coeff_natDegree, MvPolynomial.totalDegree_one] at w138681
  rw [hB.coeff_natDegree, MvPolynomial.totalDegree_one] at w222776
  have w577635 := w801795 (w := w) P hP
  rw [← hAB, map_mul, MvPolynomial.totalDegree_mul_of_isDomain w671926 hB0, hA.natDegree_mul hB] at w577635
  have w020695 : (w238596 w A).totalDegree ≤ w * A.natDegree := by nlinarith
  by_cases hj : A.coeff j = 0
  · rw [hj, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · exact le_trans (Nat.le_add_right _ _) ((w418431 hw A j hj).trans w020695)

end Weighted

section w272108
variable {R : Type*} [CommRing R] [IsDomain R]

theorem w662458 {P : Polynomial R} (hP : P.Monic) (h : ¬Irreducible P) :
    ∃ A B : Polynomial R, A.Monic ∧ B.Monic ∧ A * B = P ∧
      ((0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) := by
  rw [hP.irreducible_iff_natDegree] at h
  push Not at h
  by_cases h1 : P = 1
  · exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, by rw [h1, mul_one], Or.inr (by simp)⟩
  · obtain ⟨A, B, hA, hB, hAB, w671926, hB0⟩ := h h1
    exact ⟨A, B, hA, hB, hAB, Or.inl ⟨Nat.pos_of_ne_zero w671926, Nat.pos_of_ne_zero hB0⟩⟩

theorem w199918 {P A B : Polynomial R} (hA : A.Monic) (hB : B.Monic) (hAB : A *
    B = P)
    (h : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) : ¬Irreducible P := by
  have hP : P.Monic := hAB ▸ hA.mul hB
  rw [hP.irreducible_iff_natDegree]
  rintro ⟨h1, h2⟩
  rcases h with ⟨ha, hb⟩ | h
  · rcases h2 A B hA hB hAB with h | h <;> omega
  · exact h1 (Polynomial.eq_one_of_monic_natDegree_zero hP (by rw [← hAB, hA.natDegree_mul hB, h]))

end w272108

section w597018
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {D : ℕ}

def mono (e : σ → Fin (D + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => (e s : ℕ)

omit [DecidableEq σ] in
theorem w619260 : Function.Injective (mono : (σ → Fin (D + 1)) → σ →₀ ℕ) := fun e e' h =>
  funext fun s => Fin.ext (by simpa [mono] using congrArg (fun d : σ →₀ ℕ => d s) h)

theorem w528006 {T : Type*} [CommRing T] (P : MvPolynomial σ T) (hP : P.totalDegree ≤ D) :
    ∑ e : σ → Fin (D + 1), MvPolynomial.monomial (mono e) (P.coeff (mono e)) = P := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : ∀ s, m s ≤ D
  · have w049095 : mono (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1))) = m := by
      ext s; simp [mono]
    rw [Finset.sum_eq_single (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1)))]
    · rw [w049095]; simp
    · intro e _ he
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (w619260 (h.trans w049095.symm)) he
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hm
    obtain ⟨s, hs⟩ := hm
    have h0 : P.coeff m = 0 := by
      by_contra h
      have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)
      have h2 : m s ≤ m.sum fun _ e => e := by
        by_cases w387345 : s ∈ m.support
        · exact Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) w387345
        · rw [Finsupp.notMem_support_iff.1 w387345]; exact Nat.zero_le _
      omega
    rw [h0]
    exact Finset.sum_eq_zero fun e _ => by split_ifs with h <;> simp [h, h0]

def w630204 {T : Type*} [CommRing T] (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → T) :
    Polynomial (MvPolynomial σ T) :=
  Polynomial.X ^ d + ∑ j : Fin d,
    Polynomial.C (∑ e : σ → Fin (D + 1),
        MvPolynomial.monomial (mono e) (c j e)) * Polynomial.X ^ (j : ℕ)

theorem w080009 {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (d : ℕ)
    (c : Fin d → (σ → Fin (D + 1)) → T) :
    (w630204 d c).map (MvPolynomial.map f) = w630204 d fun j e => f (c j e) := by
  simp [w630204, Polynomial.map_sum, MvPolynomial.map_monomial]

theorem w589900 {T : Type*} [CommRing T] [Nontrivial T] (d : ℕ) (c : Fin d → (σ → Fin (D +
    1)) → T) :
    (w630204 d c).Monic ∧ (w630204 d c).natDegree = d := by
  have hlt := Polynomial.degree_sum_fin_lt fun j : Fin d => ∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (c j e)
  refine ⟨Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [w630204, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

theorem w984354 {T : Type*} [CommRing T] {A : Polynomial (MvPolynomial σ T)} (hA : A.Monic)
    (hD : ∀ j, (A.coeff j).totalDegree ≤ D) :
    A = w630204 (D := D) A.natDegree fun j e => (A.coeff j).coeff (mono e) := by
  conv_lhs => rw [hA.as_sum]
  rw [w630204, Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (∑ e : σ → Fin (D + 1),
    MvPolynomial.monomial (mono e) ((A.coeff j).coeff (mono e))) * Polynomial.X ^ j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w528006 _ (hD j)]

end w597018

abbrev spec (σ : Type*) {k : Type*} [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+*
    MvPolynomial σ k :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C ω) (MvPolynomial.X : σ →
      MvPolynomial σ k)).toRingHom

section System
variable (σ : Type) [Fintype σ] [DecidableEq σ] (D a b : ℕ)

abbrev w791034 : Type := Option ((Fin a × (σ → Fin (D + 1))) ⊕ (Fin b × (σ → Fin (D + 1))))

def w260966 : Polynomial (MvPolynomial σ (MvPolynomial (w791034 σ D a b) ℤ)) :=
  w630204 a fun j e => MvPolynomial.X (some (Sum.inl (j, e)))

def w876571 : Polynomial (MvPolynomial σ (MvPolynomial (w791034 σ D a b) ℤ)) :=
  w630204 b fun j e => MvPolynomial.X (some (Sum.inr (j, e)))

variable {σ D a b}

abbrev w787743 : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ (MvPolynomial (w791034 σ D a b) ℤ) :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C (MvPolynomial.X none))
      MvPolynomial.X).toRingHom

def w316019 (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Polynomial (MvPolynomial σ (MvPolynomial
    (w791034 σ D a b) ℤ)) :=
  W.map w787743 - w260966 σ D a b * w876571 σ D a b

def w474416 (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Finset (Σ _ : ℕ, σ →₀ ℕ) :=
  let Δ := w316019 (D := D) (a := a) (b := b) W
  Δ.support.sigma fun i => (Δ.coeff i).support

def eqns (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    Option (w474416 (D := D) (a := a) (b := b) W) → MvPolynomial (w791034 σ D a b) ℤ
  | none => Polynomial.aeval (MvPolynomial.X none) Φ
  | some x => ((w316019 W).coeff x.1.1).coeff x.1.2

theorem w914028 {L : Type*} [CommRing L] (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial
    (Option σ) ℤ))
    (y : w791034 σ D a b → L) :
    (∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0) ↔ Polynomial.aeval (y none) Φ = 0 ∧
      W.map (spec σ (y none)) = w630204 a (fun j e => y (some (Sum.inl (j, e)))) *
        w630204 b (fun j e => y (some (Sum.inr (j, e)))) := by
  classical
  set P := w630204 (D := D) a (fun j e => y (some (Sum.inl (j, e)))) *
    w630204 (D := D) b (fun j e => y (some (Sum.inr (j, e))))
  have w428092 : (w316019 (D := D) (a := a) (b := b) W).map (MvPolynomial.map (MvPolynomial.aeval
      y).toRingHom) =
      W.map (spec σ (y none)) - P := by
    have e : (MvPolynomial.map (MvPolynomial.aeval y).toRingHom).comp w787743 = spec σ (y none) :=
      MvPolynomial.ringHom_ext (fun r => by simp) (fun o => by cases o <;> simp)
    rw [w316019, Polynomial.map_sub, Polynomial.map_mul, w260966, w876571, w080009, w080009,
      Polynomial.map_map, e]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, P]
  have w639332 : ∀ i m,
      MvPolynomial.aeval y (((w316019 (D := D) (a := a) (b := b) W).coeff i).coeff m) =
      ((W.map (spec σ (y none)) - P).coeff i).coeff m := by
    intro i m
    rw [← w428092, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rfl
  have hΦ : MvPolynomial.aeval y (eqns (D := D) (a := a) (b := b) Φ W none) = Polynomial.aeval (y
      none) Φ := by
    change MvPolynomial.aeval y (Polynomial.aeval (MvPolynomial.X none) Φ) = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  constructor
  · intro h
    refine ⟨hΦ ▸ h none, ?_⟩
    rw [← sub_eq_zero]
    ext i m
    suffices MvPolynomial.aeval y (((w316019 (D := D) (a := a) (b := b) W).coeff i).coeff m) = 0 by
      rw [w639332] at this; simpa using this
    by_cases hx : (⟨i, m⟩ : Σ _ : ℕ, σ →₀ ℕ) ∈ w474416 (D := D) (a := a) (b := b) W
    · exact h (some ⟨_, hx⟩)
    · have h0 : ((w316019 (D := D) (a := a) (b := b) W).coeff i).coeff m = 0 := by
        by_contra w713276
        apply hx
        rw [w474416, Finset.mem_sigma]
        exact ⟨Polynomial.mem_support_iff.2 fun h => w713276 (by rw [h]; simp),
            MvPolynomial.mem_support_iff.2 w713276⟩
      rw [h0, map_zero]
  · rintro ⟨h1, h2⟩ (_ | ⟨⟨i, m⟩, _⟩)
    · rw [hΦ, h1]
    · change MvPolynomial.aeval y (((w316019 W).coeff i).coeff m) = 0
      rw [w639332, h2, sub_self]
      simp

end System

section w991617
variable {σ : Type} {U : Type*}

theorem w358240 (u : U) (P : MvPolynomial (Option σ) ℤ) :
    w061632 (w061632 Int.natAbs) (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      ∑ d ∈ P.support, (P.coeff d).natAbs := by
  have h1 := w235027.v481252 (σ := U)
  refine (h1.v481252 (σ := σ)).w380315 _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (w329629 h1.zero _).trans (w119306 rfl (by simp) u)
    | some s => exact w119306 h1.zero h1.one_le s
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact (w329629 h1.zero _).trans (w329629 rfl c)

theorem w323818 (u : U) (P : MvPolynomial (Option σ) ℤ) :
    w214487 MvPolynomial.totalDegree (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      P.totalDegree := by
  have d1 := w695807 (R := ℤ) (σ := U)
  refine (d1.v481252 (σ := σ)).w380315 _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (w668857 d1.zero _).trans ((MvPolynomial.totalDegree_X u).le)
    | some s => exact (w071742 d1.zero d1.one s).trans (Nat.zero_le _)
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact Nat.le_zero.1 ((w668857 d1.zero _).trans (MvPolynomial.totalDegree_C c).le)

theorem w230373 {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    w596923 g W) :
    w535604 (w061632 (w061632 Int.natAbs)) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤
      (W.natDegree + 1) * 2 ^ g := by
  have h2 := (w235027.v481252 (σ := U)).v481252 (σ := σ)
  rw [w833621 h2.zero ((Polynomial.support_map_subset _ _).trans
    Polynomial.supp_subset_range_natDegree_succ)]
  calc _ ≤ ∑ i ∈ Finset.range (W.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => by
        rw [Polynomial.coeff_map]; exact (w358240 u _).trans (hW.2 i).2
    _ = (W.natDegree + 1) * 2 ^ g := by simp

theorem w160185 {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    w596923 g W) :
    w755363 (w214487 MvPolynomial.totalDegree) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤ g := by
  have d2 := (w695807 (R := ℤ) (σ := U)).v481252 (σ := σ)
  refine (w999161 d2.zero).2 fun i => ?_
  rw [Polynomial.coeff_map]
  exact (w323818 u _).trans (hW.2 i).1

variable [Fintype σ] [DecidableEq σ] {D : ℕ}

theorem w889696 (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    w535604 (w061632 (w061632 Int.natAbs)) (w630204 (D := D) d fun j e => (MvPolynomial.X (c j e) :
        MvPolynomial U ℤ)) ≤
      1 + d * (D + 1) ^ Fintype.card σ := by
  have h1 := w235027.v481252 (σ := U)
  have h2 := h1.v481252 (σ := σ)
  have h3 := h2.v185148
  have w982313 : ∀ n, w535604 (w061632 (w061632 Int.natAbs))
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 1 := fun n =>
    (h3.v049081 _ n).trans (pow_le_one₀ (Nat.zero_le _) (w069913 h2.zero h2.one_le))
  have w639332 : ∀ j, w061632 (w061632 Int.natAbs) (∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ (D + 1) ^
          Fintype.card σ := by
    intro j
    refine (h2.v812981 _ _).trans ?_
    calc _ ≤ ∑ _e : σ → Fin (D + 1), 1 := Finset.sum_le_sum fun e _ =>
          (w419386 h1.zero _ _).trans (w119306 rfl (by simp) _)
      _ = (D + 1) ^ Fintype.card σ := by simp
  rw [w630204]
  refine (h3.add_le _ _).trans (Nat.add_le_add (w982313 d) ((h3.v812981 _ _).trans ?_))
  calc _ ≤ ∑ _j : Fin d, (D + 1) ^ Fintype.card σ := Finset.sum_le_sum fun j _ =>
        (h3.mul_le _ _).trans ((Nat.mul_le_mul ((w434136 h2.zero _).trans (w639332 j)) (w982313
            _)).trans
          (by rw [mul_one]))
    _ = d * (D + 1) ^ Fintype.card σ := by simp

theorem w030807 (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    w755363 (w214487 MvPolynomial.totalDegree)
      (w630204 (D := D) d fun j e => (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ 1 := by
  have d1 := w695807 (R := ℤ) (σ := U)
  have d2 := d1.v481252 (σ := σ)
  have d3 := d2.v185148
  have w982313 : ∀ n, w755363 (w214487 MvPolynomial.totalDegree)
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 0 := fun n =>
    (d3.v049081 _ n).trans (by rw [Nat.le_zero.1 (w346395 d2.zero d2.one), mul_zero])
  rw [w630204]
  refine (d3.add_le _ _).trans (max_le ((w982313 d).trans (Nat.zero_le _)) (d3.v812981 _ _ fun j _ =>
      ?_))
  refine (d3.mul_le _ _).trans ?_
  rw [Nat.le_zero.1 (w982313 _), Nat.add_zero]
  exact (w387676 d2.zero _).trans (d2.v812981 _ _ fun e _ =>
    (w306191 d1.zero _ _).trans (MvPolynomial.totalDegree_X _).le)

end w991617

section w030062
variable {σ : Type} [Fintype σ] [DecidableEq σ] {D a b : ℕ}

theorem w551880 {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : w596923 g W) :
    w535604 (w061632 (w061632 Int.natAbs)) (w316019 (D := D) (a := a) (b := b) W) ≤ (W.natDegree +
        1) * 2 ^ g +
      (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h3 := ((w235027.v481252 (σ := w791034 σ D a b)).v481252 (σ := σ)).v185148
  rw [w316019]
  exact (h3.v796781 _ _).trans (Nat.add_le_add (w230373 _ W hW)
    ((h3.mul_le _ _).trans (Nat.mul_le_mul (w889696 _ _) (w889696 _ _))))

theorem w015437 {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : w596923 g W) :
    w755363 (w214487 MvPolynomial.totalDegree) (w316019 (D := D) (a := a) (b := b) W) ≤ g + 2 := by
  have d3 := ((w695807 (R := ℤ) (σ := w791034 σ D a b)).v481252 (σ := σ)).v185148
  rw [w316019]
  refine (d3.v796781 _ _).trans (max_le ((w160185 _ W hW).trans (Nat.le_add_right _ _)) ?_)
  exact (d3.mul_le _ _).trans ((Nat.add_le_add (w030807 _ _) (w030807 _ _)).trans (by
      omega))

theorem w005985 (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    (w474416 (D := D) (a := a) (b := b) W).card ≤
      w535604 (w061632 (w061632 Int.natAbs)) (w316019 (D := D) (a := a) (b := b) W) := by
  have hpos : ∀ x : MvPolynomial (w791034 σ D a b) ℤ,
      x ≠ 0 → 1 ≤ w061632 Int.natAbs x := fun x hx =>
    (Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hx)).trans_le
      (w812617 (fun c hc => Int.natAbs_pos.2 hc) x)
  rw [w474416, Finset.card_sigma, w535604]
  exact Finset.sum_le_sum fun i _ => w812617 hpos _

theorem w358081 {g : ℕ} (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    w596923 g W)
    (w469143 : Φ.natDegree ≤ g) (w140745 : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) (x) :
    (eqns (D := D) (a := a) (b := b) Φ W x).totalDegree ≤ g + 2 ∧
      w061632 Int.natAbs (eqns (D := D) (a := a) (b := b) Φ W x) ≤ (g + 1) * 2 ^ g +
        (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h1 := w235027.v481252 (σ := w791034 σ D a b)
  have d1 := w695807 (R := ℤ) (σ := w791034 σ D a b)
  have e : ∀ c : ℤ,
      algebraMap ℤ (MvPolynomial (w791034 σ D a b) ℤ) c = MvPolynomial.C c := fun c => by
    rw [eq_intCast]; simp
  have hc : ∀ c : ℤ,
      w061632 Int.natAbs (algebraMap ℤ (MvPolynomial (w791034 σ D a b) ℤ) c) ≤ c.natAbs := fun c =>
      by
    rw [e]; exact w329629 rfl c
  rcases x with _ | ⟨⟨i, m⟩, _⟩
  · refine ⟨(d1.w351069 _ (MvPolynomial.totalDegree_X _).le (fun c => by
      rw [eq_intCast, show ((c : MvPolynomial (w791034 σ D a b) ℤ)) = MvPolynomial.C c by simp,
        MvPolynomial.totalDegree_C]) Φ).trans (by omega), ?_⟩
    refine (h1.w351069 _ (w119306 rfl (by simp) _) hc Φ).trans (le_trans ?_
        (Nat.le_add_right _ _))
    calc _ ≤ ∑ _i ∈ Finset.range (Φ.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => w140745 i
      _ = (Φ.natDegree + 1) * 2 ^ g := by simp
      _ ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  · have d2 := d1.v481252 (σ := σ)
    have hn := hW.1
    refine ⟨le_trans ((w118106 d1.zero).1 ((w999161 d2.zero).1 (w015437 W hW) i)
        m) le_rfl, ?_⟩
    refine (w637267 h1.zero _ m).trans ((w493739 h1.v481252.zero _ i).trans ((w551880 W
        hW).trans ?_))
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end w030062

end w112699
end w439130.w364882
