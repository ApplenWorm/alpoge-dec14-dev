import P.M31453

noncomputable section
namespace w439130.v240138.w961285
open w563048.V Module
open scoped Classical

theorem w235068 {k A I : Type} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A] [Fintype I]
    (δ : A →ₗ[k] (I → k)) (hδ : Function.Surjective δ) {n : ℕ} (r : Fin n → A) (hr : LinearIndependent k r)
    (h0 : ∀ i, δ (r i) = 0) (hn : finrank k A ≤ n + Fintype.card I) {y : A} (hy : δ y = 0) :
    y ∈ Submodule.span k (Set.range r) := by
  have le : Submodule.span k (Set.range r) ≤ LinearMap.ker δ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h0 i
  have e1 := LinearMap.finrank_range_add_finrank_ker δ
  rw [LinearMap.range_eq_top.2 hδ, finrank_top, finrank_fintype_fun_eq_card] at e1
  have e2 := finrank_span_eq_card hr
  rw [Fintype.card_fin] at e2
  rw [Submodule.eq_of_le_of_finrank_le le (by omega)]
  exact hy

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [w523590 k F] in
theorem v463046 {D : w385141 k F} {P : v921748 k F} {t y : F} (ht : t ≠ 0) (hD : D P = -P.v121985 t) (hy : y ∈ w169090 D) :
    P.1 (y / t) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 ht), P.w719894 ht, ← hD]
  exact hy P

omit [IsAlgClosed k] [w523590 k F] in
theorem w863345 {P : v921748 k F} {t y : F} {n : ℤ} (ht : t ≠ 0) (hD : n < -P.v121985 t) (hy : P.1 y ≤ WithZero.exp n) :
    P.1 (y / t) < 1 := by
  rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 ht), P.w719894 ht]
  exact hy.trans_lt (WithZero.exp_lt_exp.2 hD)

def v080867 (D : w385141 k F) (P : v921748 k F) (t : F) (ht : t ≠ 0) (hD : D P = -P.v121985 t) : w169090 D →ₗ[k] k where
  toFun y := P.ev (y / t)
  map_add' y z := by
    rw [Submodule.coe_add, add_div, P.w265443 (v463046 ht hD y.2) (v463046 ht hD z.2)]
  map_smul' a y := by
    rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc, P.w254328 (w425345 P a) (v463046 ht hD y.2),
      P.w362701 (a := a) (by simp)]
    rfl

omit [IsAlgClosed k] [w523590 k F] in
theorem w515049 (A : Finset (v921748 k F)) (P : v921748 k F) : (∑ R ∈ A, v749107 R) P = if P ∈ A then 1 else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [IsAlgClosed k] [w523590 k F] in
theorem w537150 (A : Finset (v921748 k F)) : (∑ R ∈ A, v749107 R).degree = A.card := by
  simp [map_sum]

theorem w620169 [CharZero k] (w513829 : w090445) (D : w385141 k F) (A : Finset (v921748 k F)) (t : v921748 k F → F)
    (ht : ∀ P, t P ≠ 0) (hD : ∀ P, D P = -P.v121985 (t P)) (hd : 2 * (w236986 k F : ℤ) - 1 + A.card ≤ D.degree)
    (w : v921748 k F → k) : ∃ y ∈ w169090 D, ∀ P ∈ A, P.ev (y / t P) = w P := by
  obtain ⟨y, hy, h⟩ := (w513829 k F).2 D (D - ∑ R ∈ A, v749107 R) (fun P => by
      rw [Finsupp.sub_apply, w515049]; split_ifs <;> omega) (by rw [map_sub, w537150]; omega)
    (fun P => algebraMap k F (w P) * t P) (fun P => by
      rw [map_mul, P.w719894 (ht P), ← hD]
      exact mul_le_of_le_one_left' (w425345 P _))
  refine ⟨y, hy, fun P hP => P.w362701 ?_⟩
  have := w863345 (P := P) (ht P) (n := (D - ∑ R ∈ A, v749107 R) P) (by
    rw [Finsupp.sub_apply, w515049, ite_eq_left hP, hD]; omega) (h P)
  rw [Valuation.map_sub_swap]
  simpa [sub_div, ht P] using this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem v248639 (V : v005280 L W) : Function.Injective fun P => (⟨V, P⟩ : v782116 L W) := fun _ _ e =>
  eq_of_heq (Sigma.mk.inj e).2

def v288850 (N : Finset (v782116 L W)) (V : v005280 L W) : Finset (v921748 (IsLocalRing.ResidueField W) V.v760515) :=
  N.preimage (fun P => ⟨V, P⟩) (v248639 V).injOn

theorem w324934 {N : Finset (v782116 L W)} {V : v005280 L W} {P} : P ∈ v288850 N V ↔ ⟨V, P⟩ ∈ N := Finset.mem_preimage

theorem w597778 {f : L} {m : ℕ} {Q : Fin m → v921748 K L} (ν : w984841 W f Q) (V : v005280 L W) :
    ((v288850 ν.N V).card : ℤ) ≤ ν.v259673 V :=
  Int.ofNat_le.2 (Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : v782116 L W))
    (fun P hP => by simpa using w324934.1 hP) (v248639 V).injOn)

theorem w503447 (V : v005280 L W) {n : ℕ} (e : Fin n → L) (he : ∀ i, e i ∈ V.V) (a : Fin n → W) :
    (∑ i, (a i : K) • e i) ∈ V.V ∧
      V.v040221 (∑ i, (a i : K) • e i) = ∑ i, IsLocalRing.residue W (a i) • V.v040221 (e i) := by
  have e1 : (∑ i, (a i : K) • e i) = ((∑ i, V.v926054 (a i) * ⟨e i, he i⟩ : V.V) : L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [e1, V.w932263, map_sum]
  refine ⟨Subtype.property _, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [map_mul, V.w201312 (he i), Algebra.smul_def]
  rfl

end w439130.v240138.w961285
