module
public import P.M94473
public import P.M19427

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open NumberField Height Module MvPolynomial w351061 w439130.V w439130.V.w618655

private theorem w482804 {K : Type} [Field K] [CharZero K] {p m d : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K)
    (b b' : Basis (Fin d) K (Derivation ℚ K K)) (J : Fin d → Fin p) :
    (Matrix.of fun i t => ∑ l, V (J i) l * b' t (z l)).det =
      (Matrix.of fun i t => ∑ l, V (J i) l * b t (z l)).det * (b.toMatrix b').det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i t
  have h : ∀ x, b' t x = ∑ u, b.toMatrix b' u t * b u x := by
    intro x
    conv_lhs => rw [← b.sum_toMatrix_smul_self b' t]
    rw [w630122.w910200]
    simp [smul_eq_mul]
  simp only [Matrix.of_apply, Matrix.mul_apply, h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => by ring

private theorem w406216 {K M : Type} [Field K] [AddCommGroup M] [Module K M] {d : ℕ}
    (b b' : Basis (Fin d) K M) : (b.toMatrix b').det ≠ 0 := by
  have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem w246855 (S : w192698) (g : ℕ) (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ)
    (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.w402805 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.v080867 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (w860526 : ∀ D, w243684 w D → D = 0)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (w713276 : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => v220501 θ lam y t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => v220501 θ lam y t))
      (v220501 θ lam y i)) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (j₀ : Fin N) :
    ∃ J : Fin (d + 1) → Fin d → Fin p, v015178 S θ lam y hθ n o j₀ w107538 (J 0) ≠ 0 ∧
      AlgebraicIndependent ℚ fun s : Fin d =>
        v015178 S θ lam y hθ n o j₀ w107538 (J s.succ) / v015178 S θ lam y hθ n o j₀ w107538 (J 0) := by
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let V : Fin p → Fin (S.r + 1) → gen (v220501 θ lam y) := coeff S θ lam y hθ n o j₀
  let z : Fin (S.r + 1) → gen (v220501 θ lam y) := v779970 S θ lam y j₀
  have w143865 : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have w293587 : ∀ D : Derivation S.E C C, w D = fun i => ∑ l, (V i l : C) * D (z l : C) := by
    intro D
    funext i
    have h := (hy j₀).2.2.2 D i
    rw [nsmul_eq_mul] at h
    have h2 : w D i = (n j₀ : C)⁻¹ * ∑ b, lam (i, b) • S.ω.v080867 b (o j₀) (fun l => y (j₀, l)) D := by
      rw [h, inv_mul_cancel_left₀ w143865]
    rw [h2]
    simp only [w473788.v080867, Algebra.smul_def, Finset.mul_sum, V, z, coeff, w330104, v779970, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have w005232 : ∀ (D D' : Derivation S.E C C) i, D (w D' i) - D' (w D i) = w ⁅D, D'⁆ i := by
    intro D D' i
    have w573381 : ∀ X : Derivation S.E C C,
        (n j₀ : C) * w X i = ∑ b, lam (i, b) • S.ω.v080867 b (o j₀) (fun l => y (j₀, l)) X := fun X => by
      rw [← nsmul_eq_mul]; exact ((hy j₀).2.2.2 X i).symm
    have hc : ∀ b, D (S.ω.v080867 b (o j₀) (fun l => y (j₀, l)) D') - D' (S.ω.v080867 b (o j₀) (fun l => y (j₀, l)) D) =
        S.ω.v080867 b (o j₀) (fun l => y (j₀, l)) (⁅D, D'⁆ : Derivation S.E C C) := by
      intro b
      have w990265 : (⇑(⁅D.restrictScalars S.k, D'.restrictScalars S.k⁆ : Derivation S.k C C) : C → C) = ⇑(⁅D, D'⁆ : Derivation S.E C C) :=
        funext fun a => by simp [Derivation.commutator_apply]
      have h := S.closed C (o j₀) (fun l => y (j₀, l)) (hy j₀).2.2.1 b (D.restrictScalars S.k)
        (D'.restrictScalars S.k)
      rw [w990265] at h
      exact h
    have hmul : ∀ (X : Derivation S.E C C) (c : C), X ((n j₀ : C) * c) = (n j₀ : C) * X c := fun X c => by
      simp [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul]
    refine mul_left_cancel₀ w143865 ?_
    rw [mul_sub, ← hmul, ← hmul, w573381, w573381, w573381, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.map_smul, Derivation.map_smul, ← smul_sub, hc]
  have w055818 : ∀ D, w D = 0 → w243684 w D := fun D hD u => ⟨⁅D, u⁆, funext fun i => by
    have h := w005232 D u i
    rw [hD] at h
    simpa using h⟩
  have hinj : ∀ D : Derivation S.E C C, (fun i => ∑ l, (V i l : C) * D (z l : C)) = 0 → D = 0 :=
    fun D h => w860526 D (w055818 D (by rw [w293587]; exact h))
  have w798282 : ∀ D, w243684 (fun (D : Derivation S.E C C) i => ∑ l, (V i l : C) * D (z l : C)) D → D = 0 :=
    fun D h => w860526 D (by rw [funext w293587]; exact h)
  have w362698 : ∃ D : Derivation S.E C C, D ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := w713276
    let x : gen (v220501 θ lam y) := ⟨v220501 θ lam y t₀, IntermediateField.subset_adjoin _ _ ⟨t₀, rfl⟩⟩
    have w592256 : Transcendental ℚ (v220501 θ lam y t₀) := hind.transcendental ⟨t₀, ht₀⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y)), δ x ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : IsAlgebraic (⊥ : IntermediateField ℚ (gen (v220501 θ lam y))) x :=
        w607049.w505944 ⊥ fun D _ => h D
      haveI : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ (gen (v220501 θ lam y))) :=
        Algebra.IsAlgebraic.of_finite ℚ _
      exact w592256 ((h1.restrictScalars ℚ).algHom (gen (v220501 θ lam y)).val)
    obtain ⟨Δ, hΔ⟩ := w630122.v883496 (gen (v220501 θ lam y)) hE δ
    refine ⟨Δ, fun h0 => hδ (Subtype.ext ?_)⟩
    have h := hΔ x
    rw [h0] at h
    simpa using h.symm
  have hfg : ∃ (m : ℕ) (ξ : Fin m → gen (v220501 θ lam y)), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, w121875 (v220501 θ lam y)⟩
  obtain ⟨w776291, w055451, w672238⟩ :=
    w630122.w452274 (gen (v220501 θ lam y)) hfg hE V z w362698 hinj w798282
  have hK : (⊤ : IntermediateField ℚ (gen (v220501 θ lam y))).FG :=
    ⟨Finset.univ.image (v812463 (v220501 θ lam y)), by simpa using w121875 (v220501 θ lam y)⟩
  obtain ⟨d', w380100, J, -, w632629, w435797⟩ := w630122.w807512 hK V z w776291 w055451 w672238
  have hd : d' = d := by
    have h1 := Module.finrank_eq_card_basis w107538
    have h2 := Module.finrank_eq_card_basis w380100
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hd
  have hP := w406216 w107538 w380100
  have hm : ∀ s, (Matrix.of fun i t => ∑ l, V (J s i) l * w380100 t (z l)).det =
      v015178 S θ lam y hθ n o j₀ w107538 (J s) * (w107538.toMatrix w380100).det :=
    fun s => w482804 V z w107538 w380100 (J s)
  refine ⟨J, fun h => w632629 (by rw [hm, h, zero_mul]), ?_⟩
  have w990265 : (fun s : Fin _ => v015178 S θ lam y hθ n o j₀ w107538 (J s.succ) / v015178 S θ lam y hθ n o j₀ w107538 (J 0)) =
      fun s => (Matrix.of fun i t => ∑ l, V (J s.succ i) l * w380100 t (z l)).det /
        (Matrix.of fun i t => ∑ l, V (J 0 i) l * w380100 t (z l)).det := by
    funext s
    rw [hm, hm, mul_div_mul_right _ _ hP]
  rw [w990265]
  exact w435797

end w387988.w430892.w870462
