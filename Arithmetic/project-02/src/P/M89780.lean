module
public import P.M45519
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734
open MvPolynomial w439130.V.w618655

theorem w396997 {E Ω ι : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field Ω] [Algebra E Ω]
    (W : ι → Ω) (w698149 : ι → E) (hspec : w309589 E W w698149) {M : ℕ}
    (hrel : ∀ h : MvPolynomial ι ℤ, v992012 M h → aeval w698149 h = 0 → aeval W h = 0) (j : ι)
    (hj : w536890 M fun _ : Unit => w698149 j) : W j = algebraMap E Ω (w698149 j) := by
  obtain ⟨H, w152520, w954584, w387121⟩ := hj
  have h1 : aeval W (rename (fun _ : Unit => j) H) = 0 :=
    hrel _ (w954584.rename _) (by rw [aeval_rename]; exact w387121)
  rw [aeval_rename] at h1
  have hint : IsIntegral E (W j) := by
    refine IsAlgebraic.isIntegral (not_not.1 fun w592256 => w152520 ?_)
    have hind : AlgebraicIndependent E fun _ : Unit => W j := algebraicIndependent_unique_type_iff.2 w592256
    have h2 : aeval (fun _ : Unit => W j) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h1
    have h3 := algebraicIndependent_iff.1 hind _ h2
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h3, map_zero])
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E _
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint))
  have h2 := hspec (X j - C c) (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
  rw [← hc, h2]
  rfl

theorem w904455 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (w607049.w809924 θ q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) y) q := by
  rw [w607049.w809924]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem w137312 (S : w192698) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.w402805 o ξ) (h : w309589 S.E ξ w) : S.ω.w402805 o w := by
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have := h (X o - 1) (by rw [map_sub, aeval_X, map_one, ho.2.1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
  · have e : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (x : Fin (S.r + 1) → L),
        aeval x (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i)) = aeval x (S.ρ i) := fun x =>
      aeval_map_algebraMap _ _ _
    have := h _ (by rw [e, ho.2.2 i])
    rwa [e] at this

theorem w000423 (S : w192698) (σ : S.E ≃ₐ[S.k] S.E) (j : ℕ) : S.v089970 σ ^ j = S.v089970 (σ ^ j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, S.v834731]
  | succ j ih => rw [pow_succ, ih, pow_succ, S.w963817]

theorem w640684 (S : w192698) (σ : S.E ≃ₐ[S.k] S.E) {x : S.G.v294081 S.E} {w : Fin (S.r + 1) → S.E} (h : x.v753664 w) :
    (S.v089970 σ x).v753664 fun l => σ (w l) :=
  S.G.w508735 S.homogeneous (σ : S.E →ₐ[S.k] S.E) h

theorem w864281 (S : w192698) (σ : S.E ≃ₐ[S.k] S.E) {o : Fin (S.r + 1)} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.w402805 o w) : S.ω.w402805 o fun l => σ (w l) := by
  refine ⟨ho.1, show σ (w o) = 1 by rw [ho.2.1, map_one], fun i => ?_⟩
  rw [← AlgHom.coe_ofClass σ, ← MvPolynomial.comp_aeval_apply]
  exact (congrArg σ (ho.2.2 i)).trans (map_zero σ)

theorem w256137 (S : w192698) {g : ℕ} {θ : S.k} (hS : S.w534570 g θ) {Ω₁ ι : Type} [Field Ω₁]
    [Algebra S.k Ω₁] (W : ι → Ω₁) (w698149 : ι → S.E) {M : ℕ} (w998494 : 2 + g ≤ M)
    (hrel : ∀ h : MvPolynomial ι ℤ, v992012 M h → aeval w698149 h = 0 → aeval W h = 0) (w055364 : ι)
    (w277923 : W w055364 = algebraMap S.k Ω₁ θ) (w769296 : w698149 w055364 = algebraMap S.k S.E θ) (w238639 : Fin (S.r + 1) → ι)
    {o : Fin (S.r + 1)} (ho : S.ω.w402805 o fun l => w698149 (w238639 l)) : S.ω.w402805 o fun l => W (w238639 l) := by
  obtain ⟨_, ⟨-, -, -, -, -, -, w691115, -⟩, -⟩ := hS
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have h1 : w698149 (w238639 o) = 1 := ho.2.1
    have h := hrel (X (w238639 o) - 1) (((w721313 _).v121055 (w002415 _)).mono (by omega))
      (by rw [map_sub, aeval_X, map_one, h1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  · obtain ⟨q, hq, w221290⟩ := w691115 i
    let f : Option (Fin (S.r + 1)) → ι := fun o' => o'.elim w055364 w238639
    have e : ∀ {L : Type} [Field L] [Algebra S.k L] (v : ι → L), v w055364 = algebraMap S.k L θ →
        aeval v (rename f q) = aeval (fun l => v (w238639 l)) (S.ρ i) := by
      intro L _ _ v w573381
      rw [aeval_rename, ← w221290, w904455]
      refine congrArg (fun y => aeval y q) (funext fun o' => ?_)
      cases o' <;> simp [f, w573381]
    have h := hrel (rename f q) ((hq.rename f).mono (by omega)) (by rw [e w698149 w769296, ho.2.2 i])
    rwa [e W w277923] at h

end w387988.w430892.w642734
