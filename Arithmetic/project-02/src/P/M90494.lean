import P.M09808

noncomputable section

namespace w439130.w902588.Pair

namespace w217681

variable {k F : Type} [Field k] [Field F] [Algebra k F]

@[nolint unusedArguments]
def w879767 (k F : Type) [Field k] [Field F] [Algebra k F] (_σ : k ≃+* k) : Type := F

instance w716349 (σ : k ≃+* k) : Field (w879767 k F σ) := inferInstanceAs (Field F)

instance w995750 (σ : k ≃+* k) : Algebra k (w879767 k F σ) :=
  @RingHom.toAlgebra k (w879767 k F σ) _ _ ((algebraMap k F).comp σ.symm.toRingHom)

def w757751 (σ : k ≃+* k) : F ≃+* w879767 k F σ := RingEquiv.refl F

def w399700 (σ : k ≃+* k) : w205338 k F (w879767 k F σ) where
  σ := w757751 σ
  τ := σ
  comm c := by
    show algebraMap k F c = algebraMap k F (σ.symm (σ c))
    rw [RingEquiv.symm_apply_apply]

def w330797 (σ : k ≃+* k) : w205338 k (w879767 k F σ) F where
  σ := (w757751 σ).symm
  τ := σ.symm
  comm _ := rfl

def w536057 (σ : k ≃+* k) (D : Derivation k F F) :
    Derivation k (w879767 k F σ) (w879767 k F σ) where
  toFun f := w757751 σ (D ((w757751 σ).symm f))
  map_add' a b := D.map_add a b
  map_smul' c f := by
    show w757751 σ (D (algebraMap k F (σ.symm c) * (w757751 σ).symm f)) =
      w757751 σ (algebraMap k F (σ.symm c) * D ((w757751 σ).symm f))
    rw [D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' a b := D.leibniz a b

def w139455 (σ : k ≃+* k) (X : Frame k F) : Frame k (w879767 k F σ) where
  x := w757751 σ X.x
  D := w536057 σ X.D
  hD := X.hD

variable {F' : Type} [Field F'] [Algebra k F']

theorem w113062 (hT : w387124) [w030724 k F] (φ : w205338 k F F') (P : w877358 k F)
    (n : ℤ) (f : F) : (P.v412612 φ).v494659 n (φ.σ f) ↔ P.v494659 n f := by
  unfold w877358.v494659
  rw [(hT k F F' φ P f).1, map_eq_zero_iff φ.σ φ.σ.injective]

theorem w993423 (L : w325526) [w030724 k F] [w030724 k F'] (φ : w205338 k F F')
    (X : Frame k F) (X' : Frame k F') (hD : ∀ f, φ.σ (X.D f) = X'.D (φ.σ f)) (P : w877358 k F) :
    X'.K (P.v412612 φ) = X.K P := by
  obtain ⟨z, hz⟩ := L.w477299 k F P
  have hz' : (P.v412612 φ).v121985 (φ.σ z) = 1 := by rw [(L.w716734 k F F' φ P z).1, hz]
  rw [L.w381394 k F' X' _ _ hz', L.w381394 k F X P z hz, ← hD, (L.w716734 k F F' φ P _).1]

theorem w333688 (L : w325526) [w030724 k F] [w030724 k F'] (φ : w205338 k F F')
    (ψ : w205338 k F' F) (hψφ : ∀ f, ψ.σ (φ.σ f) = f) (X : Frame k F) (X' : Frame k F')
    (hD : ∀ f, ψ.σ (X'.D f) = X.D (ψ.σ f)) (n : ℤ) (q : F) (hq : q ∈ X.R n 0) :
    φ.σ q ∈ X'.R n 0 := by
  unfold Frame.R at hq ⊢
  rw [L.w335429] at hq ⊢
  intro P'
  have h := hq (P'.v412612 ψ)
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at h ⊢
  rw [w993423 L ψ X' X hD P', ← hψφ q] at h
  exact (w113062 L.w716734 ψ P' _ _).1 h

end w217681

open w217681 in
theorem w763291 : w187602 := by
  intro L k F _ _ _ _ X σ
  have hG := L.w415979 k F (w879767 k F σ) (w399700 σ)
  have := hG.1
  refine ⟨w879767 k F σ, inferInstance, inferInstance, hG.1, w139455 σ X, w757751 σ,
    (w399700 σ).comm, hG.2, fun n q => ⟨w333688 L (w399700 σ) (w330797 σ)
      (fun _ => rfl) X (w139455 σ X) (fun _ => rfl) n q, fun h => ?_⟩⟩
  exact w333688 L (w330797 σ) (w399700 σ) (fun _ => rfl) (w139455 σ X) X
    (fun _ => rfl) n _ h

end w439130.w902588.Pair
