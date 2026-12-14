module
public import P.M85583

@[expose] public section

noncomputable section
namespace w387988.w430892.w047818
open MvPolynomial

private theorem w664212 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : v178736 ρ) {ω : w473788 ρ} (G : ω.w606158)
    (w217862 : ω.v862333) {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
    [IsScalarTower k E K] {p : ℕ} (lam : Fin p → Fin ω.g → E) {w737203 : Fin (r + 1)} {x : Fin (r + 1) → K}
    {w696705 : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.w402805 w696705 η)
    (w282593 : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.v080867 a w696705 η D =
        ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → K) (Q : G.v294081 K), 0 < n ∧ ω.w402805 o' y ∧ Q.v753664 y ∧
      (∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.v080867 a o' y D = n • ∑ a, lam i a • ω.v080867 a w737203 x D) ∧
      ∀ D : Derivation E K K, (∀ i, ∑ a, lam i a • ω.v080867 a w737203 x D = 0) → ∀ l, D (y l) = 0 := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let L := AlgebraicClosure K
  let K₁ := IntermediateField.adjoin K (Set.range η)
  haveI : FiniteDimensional K K₁ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  haveI : IsScalarTower k K₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let η₁ : Fin (r + 1) → K₁ := fun l => ⟨η l, IntermediateField.subset_adjoin K _ ⟨l, rfl⟩⟩
  have hη₁ : ω.w402805 w696705 η₁ := by
    refine ⟨hη.1, Subtype.ext (by rw [IntermediateField.coe_one]; exact hη.2.1), fun i => ?_⟩
    have e := w458448.w075495 (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
    exact (map_eq_zero_iff (algebraMap K₁ L) (algebraMap K₁ L).injective).1 (e.symm.trans (hη.2.2 i))
  obtain ⟨P₁, hP₁⟩ := w473788.v294081.w345183 (ω := ω) hρ hη₁.2.2
    ⟨w696705, hη₁.1, by rw [hη₁.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := w178686.w806299 hρ G (C := K) (P₁ : G.v294081 K₁)
  obtain ⟨o', w437723, w275887, w611094⟩ := w473788.v294081.w940428 hρ (Q : ω.v294081 K)
  haveI : Nonempty (K₁ →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  have hτ : ∀ σ : K₁ →ₐ[K] L, ∃ τ : L ≃ₐ[E] L, (∀ z : K, τ (algebraMap K L z) = algebraMap K L z) ∧
      ∀ l, σ (η₁ l) = τ (η l) := by
    intro σ
    let τ : L ≃ₐ[K] L := AlgEquiv.ofBijective (σ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
    refine ⟨τ.restrictScalars E, fun z => τ.commutes z, fun l => ?_⟩
    have := σ.liftNormal_commutes L (η₁ l)
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this.symm
  choose τ w855932 w753043 using hτ
  have hconj := fun σ D => w458448.w803754 ω lam w282593 (τ σ) (w855932 σ) D
  have w411594 : ∀ σ : K₁ →ₐ[K] L, (G.map hρ (σ.restrictScalars k) P₁).v753664 fun l => τ σ (η l) := fun σ => by
    have h := G.w508735 hρ (σ.restrictScalars k) hP₁
    have e : (fun l => (σ.restrictScalars k) (η₁ l)) = fun l => τ σ (η l) := funext fun l => w753043 σ l
    rwa [e] at h
  have w003287 : ∀ σ : K₁ →ₐ[K] L, ω.w402805 w696705 fun l => τ σ (η l) := fun σ =>
    w178686.w864281 (((τ σ : L ≃ₐ[E] L) : L →ₐ[E] L).restrictScalars k) hη
  have w365541 : ∀ (w764856 : Derivation E L L) a, ω.v080867 a o' (fun l => algebraMap K L (w437723 l)) w764856 =
      ∑ σ : K₁ →ₐ[K] L, ω.v080867 a w696705 (fun l => τ σ (η l)) w764856 := by
    intro w764856 a
    have h1 := G.w326862 hρ a (w764856.restrictScalars k) (G.w508735 hρ (IsScalarTower.toAlgHom k K L) w611094)
      (w178686.w864281 _ w275887)
    rw [hQ, map_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
    exact G.w326862 hρ a (w764856.restrictScalars k) (w411594 σ) (w003287 σ)
  have hsum : ∀ (w764856 : Derivation E L L) i, ∑ a, lam i a • ω.v080867 a o' (fun l => algebraMap K L (w437723 l)) w764856 =
      Fintype.card (K₁ →ₐ[K] L) • ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) w764856 := by
    intro w764856 i
    calc _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.v080867 a w696705 (fun l => τ σ (η l)) w764856 := by
          simp only [w365541, Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) w764856 :=
          Finset.sum_congr rfl fun σ _ => (hconj σ w764856).1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', w437723, Q, Fintype.card_pos, w275887, w611094, fun D i => ?_, fun D hD l => ?_⟩
  · obtain ⟨w764856, hDL⟩ := w671996.w924966 (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    rw [w458448.w085128 ω lam o' w437723 D w764856 hDL i, hsum w764856 i, map_nsmul,
      w458448.w085128 ω lam w737203 x D w764856 hDL i]
  · obtain ⟨w764856, hDL⟩ := w671996.w924966 (E := E) (C := K) (K := L) D
    have hvx : ∀ i, ∑ a, lam i a • ω.v080867 a w737203 (fun l => algebraMap K L (x l)) w764856 = 0 := fun i => by
      rw [← w458448.w085128 ω lam w737203 x D w764856 hDL i, hD i, map_zero]
    have w107972 : ∀ a, ω.v080867 a o' w437723 D = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← w178686.w118507 ω a o' w437723 D w764856 hDL, w365541 w764856 a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ w764856).2 hvx l, mul_zero]
    exact w217862 K o' w437723 w275887 (D.restrictScalars k) w107972 l

variable (S : w192698)

private theorem w389123 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (D : Derivation S.E L L) {P : S.G.v294081 L} {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (h : P.v753664 x)
    (ho : S.ω.w402805 o x) (a : Fin S.ω.g) : S.w911943 D P a = S.ω.v080867 a o x D :=
  S.G.w326862 S.homogeneous a _ h ho

variable {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem w686094 (SL : v811615) (Y : S.G.v294081 K) (hY : S.v129616 Y) (w294601 : S.w788159 Y Y) (Z : S.G.v294081 K₀)
    (w512847 : S.v129616 Z) :
    ∃ (n : ℕ) (Ψ : S.G.v294081 K₀), n ≠ 0 ∧ S.w788159 Y (Ψ - n • Z) ∧
      ∃ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → K₀), Ψ.v753664 y ∧ y b = 1 ∧
        ∀ D : Derivation S.E K₀ K₀, w255565 S Y D Z → ∀ l, D (y l) = 0 := by
  classical
  obtain ⟨m, p, e, lam, -, w477261, w441061⟩ := S.w308571 Y
  have w717940 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := w441061 S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have w144612 : ∀ v : Fin S.ω.g → S.E, (∃ D, S.w911943 D Y = fun a => algebraMap S.E K (v a)) →
      ∀ i, ∑ a, lam i a * v a = 0 := fun v w573381 => (w717940 v).2 ((w477261 v).1 w573381)
  obtain ⟨w453553, β, hβ, w332219⟩ := w473788.v294081.w940428 S.homogeneous (Y : S.ω.v294081 K)
  obtain ⟨o, ξ, hξ, w654995, hadj⟩ := w512847
  obtain ⟨q, hq, w721173⟩ := SL S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.E K K₀ m p e lam
    (fun t ht => (w717940 t).1 ht) w453553 β hβ
    (fun D i => by
      have h := w294601 (lam i) (fun v w573381 => w144612 v w573381 i) D
      simpa only [w389123 S D w332219 hβ] using h)
    (fun j => by
      obtain ⟨D, hD⟩ := (w477261 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
      exact ⟨D, fun a => (w389123 S D w332219 hβ a).symm.trans (congrFun hD a)⟩)
    o ξ hξ hadj
  have w000881 : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval (fun l => algebraMap K₀ (AlgebraicClosure K₀) (ξ l)) q' =
        algebraMap K₀ (AlgebraicClosure K₀) (aeval ξ q') := fun q' =>
    w458448.w075495 (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) ξ q'
  obtain ⟨w696705, η, hη, -, w282593⟩ := w721173 (AlgebraicClosure K₀) (fun l => algebraMap K₀ _ (ξ l))
    (fun q' h => by rw [w000881, h, map_zero]) (by rw [w000881]; exact (map_ne_zero _).2 hq)
  obtain ⟨n, o', y, Q, hn, hy, w611094, hsum, w225853⟩ := w664212 S.homogeneous S.G S.spanning lam hη w282593
  refine ⟨n, Q, hn.ne', fun w952561 w078144 D => ?_, o', y, w611094, hy.2.1, fun D hD l => w225853 D (fun i => ?_) l⟩
  · have hw : ∀ a, S.w911943 D (Q - n • Z) a = S.ω.v080867 a o' y D - n • S.ω.v080867 a o ξ D := fun a => by
      show S.G.v489398 S.homogeneous a _ (Q - n • Z) = _
      rw [map_sub, map_nsmul]
      exact congrArg₂ (· - ·) (w389123 S D w611094 hy a) (congrArg _ (w389123 S D w654995 hξ a))
    have w438505 : ∀ i, ∑ a, lam i a • S.w911943 D (Q - n • Z) a = 0 := fun i => by
      rw [Finset.sum_congr rfl fun a _ => by rw [hw a, smul_sub, smul_comm (lam i a) n], Finset.sum_sub_distrib,
        ← Finset.smul_sum, hsum D i, sub_self]
    have w901049 := (w441061 K₀ _).1 w438505
    generalize S.w911943 D (Q - n • Z) = w₀ at w901049 ⊢
    induction w901049 using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      have h := w078144 (e j) ((w477261 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
    | zero => simp
    | add w w' _ _ h h' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, h, h', add_zero]
    | smul c w _ h => simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, h, smul_zero]
  · have h := hD (lam i) (fun v w573381 => w144612 v w573381 i)
    simpa only [w389123 S D w654995 hξ] using h

end w387988.w430892.w047818
