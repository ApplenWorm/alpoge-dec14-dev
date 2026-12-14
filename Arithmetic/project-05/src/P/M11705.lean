module
public import P.M79652
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870.w066109
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

private theorem w775949 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : v992012 e H)
    (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
  classical
  by_cases hs : s ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hs).trans hH.2
  · rw [MvPolynomial.mem_support_iff, not_not] at hs
    simp [hs]

private theorem w569485 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : v992012 e H)
    (s : σ →₀ ℕ) : H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have h : ((H.coeff s).natAbs : ℤ) ≤ 2 ^ e := by exact_mod_cast w775949 hH s
  rw [Int.natCast_natAbs] at h
  exact abs_le.mp h

private theorem w988879 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : v992012 e H)
    {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i ≤ e :=
  (MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)

private theorem w603358 (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | v992012 e H}.Finite := by
  classical
  have hT : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (hT.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    exact w569485 hH _
  · intro H hH H' w837062 w331155
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have key : ∀ i, s i < e + 1 := fun i =>
        Nat.lt_succ_of_le (hs.elim (fun h => w988879 hH h i) fun h => w988879 w837062 h i)
      have h := congrFun w331155 fun i => ⟨s i, key i⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

private theorem w331018 {k : Type} [Field k] {V : w667230 k} {F : Type} [Field F] [Algebra k F]
    (P : V.v294081 F) {σ : Type} (τ : σ → V.K) (hτ : ∀ j, w078076 P.pt (τ j)) (H : MvPolynomial σ ℤ) :
    w078076 P.pt (MvPolynomial.aeval τ H) ∧
      P.v080867 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.v080867 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ w956822 _ _, ?_⟩
    rw [h, P.v728586]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.w127389 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(w461946 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.w289981 hp.1 (hτ j), hp.2]
    exact ⟨(w461946 P.pt).mul_mem hp.1 (hτ j), rfl⟩

private def w452810 {X : Type} [TopologicalSpace X] (U : Opens X) : Closeds X :=
  ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩

private theorem w236246 {X : Type} [TopologicalSpace X] {U : Opens X} {x : X} (hx : x ∈ U) :
    w452810 U ≠ ⊤ := by
  intro h
  have : x ∈ (w452810 U : Set X) := by rw [h, Closeds.coe_top]; trivial
  exact this hx

theorem w361804 (hU : w064737) {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ}
    (𝒜 : V.v420879 q s) (h𝒜 : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (E : Finset ℕ) (Φ : Finset V.K) (hΦ : 0 ∉ Φ) {ι : Type}
    [Finite ι] (D : ι → V.v211053) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∉ Z →
        (∀ i, P.pt ∈ (𝒜.U i).1) ∧ (∀ f ∈ Φ, w784698 P.pt f) ∧ (∀ a, P.pt ∉ (D a).v843634) ∧
          ∀ e ∈ E, ¬ w536890 e (P.v080867 ∘ 𝒜.τ) := by
  obtain ⟨w459090, hsupp, hunion⟩ := hU k V
  set S : Set (MvPolynomial (Fin V.dim) ℤ) := {H | H ≠ 0 ∧ ∃ e ∈ E, v992012 e H}
  have w704948 : S.Finite := by
    refine (Set.Finite.biUnion E.finite_toSet fun e _ => w603358 (Fin V.dim) e).subset ?_
    rintro H ⟨-, e, he, hH⟩
    exact Set.mem_biUnion he hH
  have w713276 : ∀ H ∈ S, MvPolynomial.aeval 𝒜.τ H ≠ 0 := by
    rintro H ⟨hH, -⟩ h
    have h' : MvPolynomial.aeval 𝒜.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, h]
    have h0 := (algebraicIndependent_iff.1 𝒜.independent) _ h'
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm))
  set Ψ : Set V.K := (Φ : Set V.K) ∪ (fun H => MvPolynomial.aeval 𝒜.τ H) '' S
  have w261364 : Ψ.Finite := Φ.finite_toSet.union (w704948.image _)
  have w358223 : (0 : V.K) ∉ Ψ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hΦ h
    · exact w713276 H hH h
  obtain ⟨Z₀, w901225, w218318⟩ := w459090 Ψ w261364 w358223
  choose w381933 w796781 w134670 using fun a => hsupp (D a)
  let w278423 : Unit ⊕ Fin (q + 1) ⊕ ι → Closeds V.X
    | .inl _ => Z₀
    | .inr (.inl i) => w452810 (𝒜.U i).1
    | .inr (.inr a) => w381933 a
  have w264725 : ∀ j, w278423 j ≠ ⊤ := by
    rintro (_ | i | a)
    · exact w901225
    · obtain ⟨x, hx⟩ := h𝒜 i
      exact w236246 hx
    · exact w796781 a
  obtain ⟨Z, w512847, w776354⟩ := hunion _ w278423 w264725
  refine ⟨Z, w512847, fun F _ _ _ P hP => ?_⟩
  have hoff : ∀ j, P.pt ∉ (w278423 j : Set V.X) := fun j h => hP (w776354 j h)
  have hU' : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact hoff (.inr (.inl i)) h
  have w266654 : ∀ f ∈ Ψ, w784698 P.pt f := w218318 P.pt (hoff (.inl ()))
  refine ⟨hU', fun f hf => w266654 f (Or.inl hf), fun a h => hoff (.inr (.inr a)) (w134670 a h), ?_⟩
  rintro e he ⟨H, w152520, w954584, w579418⟩
  have hτ : ∀ l, w078076 P.pt (𝒜.τ l) := fun l =>
    ((𝒜.w817967 0) _).2 (Algebra.subset_adjoin (R := k) (Set.mem_range_self (𝒜.base l))) P.pt (hU' 0)
  have w107972 := (w331018 P 𝒜.τ hτ H).2
  have hunit := w266654 _ (Or.inr ⟨H, ⟨w152520, e, he, w954584⟩, rfl⟩)
  exact (P.w603097.2 hunit) (w107972.trans w579418)

end w439130.v875870.w066109
