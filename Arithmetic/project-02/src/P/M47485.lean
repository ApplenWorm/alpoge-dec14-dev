module
public import P.M48503
public import P.M60378
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w192698
open MvPolynomial w439130.V.w618655

variable (S : w192698)

private theorem w287829 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E Ω]
    (D : Derivation ℚ Ω Ω) : ∃ D' : Derivation S.E Ω Ω, ∀ x, D' x = D x := by
  have hE : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine ⟨{ toFun := D
            map_add' := D.map_add
            map_smul' := fun c x => ?_
            map_one_eq_zero' := D.map_one_eq_zero
            leibniz' := D.leibniz }, fun _ => rfl⟩
  have hc : D (algebraMap S.E Ω c) = 0 :=
    w671996.w787316 D (hE.isAlgebraic c).algebraMap
  rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero,
    smul_eq_mul]

private theorem w440895 {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    (D : Derivation F Ω Ω) : ∃ D' : Derivation ℚ Ω Ω, ∀ x, D' x = D x :=
  ⟨{ toFun := D
     map_add' := D.map_add
     map_smul' := fun c x => map_rat_smul D c x
     map_one_eq_zero' := D.map_one_eq_zero
     leibniz' := D.leibniz }, fun _ => rfl⟩

theorem w778601.w752993 {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.w778601 g θ P o ξ C) :
    ∃ t : Fin Γ.p → Fin Γ.a → C, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.w911943 D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)) := by
  classical
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t with hy
  have hbasis : IsTranscendenceBasis ℚ y := Γ.basis
  obtain ⟨e, he⟩ := w671996.w996701 (E := ℚ) (C := Ω) (K := Ω) hbasis
  have w354342 : ∀ (D : Derivation ℚ Ω Ω) x, D x = ∑ k, D (y k) * e k x := by
    intro D x
    have h0 : (D - ∑ k, D (y k) • e k) x = 0 := by
      refine w671996.w715105 _ ?_ (hbasis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j, rfl⟩
      simp [he, -Fintype.sum_sum_type]
    simpa [sub_eq_zero, -Fintype.sum_sum_type] using h0
  have hcomm : ∀ k l x, e k (e l x) = e l (e k x) := by
    intro k l x
    rw [← sub_eq_zero, ← Derivation.commutator_apply, w354342]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Derivation.commutator_apply, he, he]
    split_ifs <;> simp
  choose w038366 heE using fun k => w287829 S (e k)
  have w863052 : ∀ (D : Derivation S.E Ω Ω) b, S.w911943 D P b = S.ω.v080867 b o ξ (D.restrictScalars S.k) :=
    fun D b => S.G.w326862 S.homogeneous b (D.restrictScalars S.k) Γ.w994966 Γ.w821796
  have w922644 : ∀ (D : Derivation S.E Ω Ω) b, S.w911943 D P b = ∑ l, aeval ξ (S.ω.c b o l) * D (ξ l) :=
    fun D b => w863052 D b
  have w745081 : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.w911943 D P b =
      ∑ k, D (y k) * ∑ b, Γ.lam i b • S.w911943 (w038366 k) P b := by
    intro D i
    obtain ⟨D₀, w341762⟩ := w440895 D
    have w258240 : ∀ l, D (ξ l) = ∑ k, D (y k) * w038366 k (ξ l) := fun l => by
      rw [← w341762, w354342]
      simp only [w341762, heE]
    simp only [w922644, Algebra.smul_def, w258240, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  set τ : Fin Γ.p → Fin Γ.a → Ω := fun i j => ∑ b, Γ.lam i b • S.w911943 (w038366 (Sum.inl j)) P b with hτ
  have w197974 : ∀ (s : Γ.T) j, w038366 (Sum.inr s) (algebraMap C Ω (Γ.u j)) = 0 := by
    intro s j
    rw [heE]
    simpa [hy] using he (Sum.inr s) (Sum.inl j)
  have w579418 : ∀ s i, ∑ b, Γ.lam i b • S.w911943 (w038366 (Sum.inr s)) P b = 0 :=
    fun s => (Γ.kernel _).1 (w197974 s)
  have w365541 : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.w911943 D P b = ∑ j, τ i j * D (algebraMap C Ω (Γ.u j)) := by
    intro D i
    rw [w745081, Fintype.sum_sum_type]
    simp only [w579418, mul_zero, Finset.sum_const_zero, add_zero, hy, Sum.elim_inl]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hclosed : ∀ s i j, e (Sum.inr s) (τ i j) = 0 := by
    intro s i j
    have hc : ∀ b, w038366 (Sum.inr s) (S.w911943 (w038366 (Sum.inl j)) P b) =
        w038366 (Sum.inl j) (S.w911943 (w038366 (Sum.inr s)) P b) := by
      intro b
      have h : w038366 (Sum.inr s) (S.ω.v080867 b o ξ (w038366 (Sum.inl j))) -
          w038366 (Sum.inl j) (S.ω.v080867 b o ξ (w038366 (Sum.inr s))) =
          S.ω.v080867 b o ξ (fun x => w038366 (Sum.inr s) (w038366 (Sum.inl j) x) - w038366 (Sum.inl j) (w038366 (Sum.inr s) x)) :=
        S.closed Ω o ξ Γ.w821796 b ((w038366 (Sum.inr s)).restrictScalars S.k) ((w038366 (Sum.inl j)).restrictScalars S.k)
      rw [w863052, w863052, ← sub_eq_zero]
      refine h.trans (Finset.sum_eq_zero fun l _ => ?_)
      simp only [heE, hcomm, sub_self, mul_zero]
    rw [← heE, hτ, map_sum]
    calc ∑ b, w038366 (Sum.inr s) (Γ.lam i b • S.w911943 (w038366 (Sum.inl j)) P b)
        = ∑ b, w038366 (Sum.inl j) (Γ.lam i b • S.w911943 (w038366 (Sum.inr s)) P b) :=
          Finset.sum_congr rfl fun b _ => by rw [Derivation.map_smul, Derivation.map_smul, hc]
      _ = w038366 (Sum.inl j) (∑ b, Γ.lam i b • S.w911943 (w038366 (Sum.inr s)) P b) := (map_sum _ _ _).symm
      _ = 0 := by rw [w579418, map_zero]
  have halg : ∀ i j, IsAlgebraic (gen fun j => algebraMap C Ω (Γ.u j)) (τ i j) := by
    intro i j
    have : CharZero (gen fun j => algebraMap C Ω (Γ.u j)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (gen fun j => algebraMap C Ω (Γ.u j))).injective
    refine w671996.w832477 (fun D => ?_)
    obtain ⟨D₀, w341762⟩ := w440895 D
    have hU : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := fun j => by
      rw [w341762]
      exact D.map_algebraMap ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
    rw [← w341762, w354342, Fintype.sum_sum_type]
    simp [hy, hU, hclosed]
  choose t ht using fun i j => RingHom.mem_range.1 ((Γ.closure (τ i j)).2 (halg i j))
  refine ⟨t, fun D i => ?_⟩
  rw [w365541]
  simp only [ht]

end w387988.w430892.w192698
