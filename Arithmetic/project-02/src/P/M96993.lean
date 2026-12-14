import P.M09808
import P.M50120

namespace w439130.w902588.Pair.w679100

open IntermediateField w439130.w902588

def w801046 {A : Type} [CommRing A] (g : A ≃+* A) (d : Derivation ℤ A A) :
    Derivation ℤ A A where
  toFun x := g.symm (d (g x))
  map_add' x y := by simp
  map_smul' n x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz, smul_eq_mul]

theorem w429126 {A : Type} [CommRing A] (g : A ≃+* A) (d : Derivation ℤ A A) (x : A) :
    w801046 g d x = g.symm (d (g x)) := rfl

theorem w652443 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)
    (d : Derivation ℤ Ω Ω) (ht : d t ∈ L⟮t⟯) (hL : ∀ c : L, d (algebraMap L Ω c) ∈ L⟮t⟯) {y : Ω}
    (hy : y ∈ L⟮t⟯) :
    d y ∈ L⟮t⟯ := by
  refine IntermediateField.adjoin_induction L (p := fun y _ => d y ∈ L⟮t⟯) ?_ ?_ ?_ ?_ ?_ hy
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ht
  · exact hL
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x hx' hx
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  · intro x y hx' hy' hx hy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem w962947 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : v696127 L t)
    (hX : w028019) (d : Derivation ℤ Ω Ω) (hd : ∀ y ∈ L⟮t⟯, d y ∈ L⟮t⟯) (g : Ω ≃+* Ω)
    (hg : ∀ y ∈ L⟮t⟯, g y = y) (c : Ω) : d (g c) = g (d c) := by
  have : CharZero L := hB.char
  have := hB.alg
  let w726233 : Derivation ℤ L⟮t⟯ L⟮t⟯ :=
    { toFun := fun y => ⟨d y, hd y y.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun n x => by ext; simp
      map_one_eq_zero' := by ext; simp
      leibniz' := fun x y => by ext; simp [Derivation.leibniz] }
  obtain ⟨A, -, huniq⟩ := hX L⟮t⟯ Ω w726233
  have h1 : d = A := huniq d fun y => rfl
  have h2 : w801046 g d = A := huniq (w801046 g d) fun y => by
    change g.symm (d (g y)) = d y
    rw [hg y y.2, RingEquiv.symm_apply_eq, hg _ (hd y y.2)]
  have h3 := congrArg (fun D : Derivation ℤ Ω Ω => D c) (h2.trans h1.symm)
  simp only [w429126, RingEquiv.symm_apply_eq] at h3
  exact h3

section Frame

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

def w762390 (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) : Derivation Ω F F where
  toFun f := j (X.D (j.symm f))
  map_add' x y := by simp
  map_smul' c f := by
    have hc : j.symm (algebraMap Ω F c) = algebraMap Ω F (τ.symm c) := by
      rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hc, RingHom.id_apply]
    rw [← Algebra.smul_def, X.D.map_smul, Algebra.smul_def, map_mul, hj, RingEquiv.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz, smul_eq_mul]

theorem w538135 (hO : w259040) (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) (hx : j X.x = X.x) (f : F) :
    X.D (j f) = j (X.D f) := by
  have hx' : j.symm X.x = X.x := by rw [RingEquiv.symm_apply_eq, hx]
  have h := hO Ω F X.D (w762390 X j τ hj) X.x X.hD
  have h1 : w762390 X j τ hj X.x = 1 := by
    change j (X.D (j.symm X.x)) = 1
    rw [hx', X.hD, map_one]
  rw [h1, one_smul] at h
  have h2 := congrArg (fun D : Derivation Ω F F => D (j f)) h
  rw [← h2]
  change j (X.D (j.symm (j f))) = j (X.D f)
  rw [RingEquiv.symm_apply_apply]

theorem w396102 (hw : w325526) (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) (hx : j X.x = X.x) (n : ℤ) {q : F}
    (hq : q ∈ X.R n 0) : j q ∈ X.R n 0 := by
  have hj' : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (τ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
  let φ : w205338 Ω F F := ⟨j, τ, hj⟩
  let ψ : w205338 Ω F F := ⟨j.symm, τ.symm, hj'⟩
  unfold Frame.R at hq ⊢
  rw [hw.w335429] at hq ⊢
  intro P'
  set P := P'.v412612 ψ
  have hP : P.v412612 φ = P' := by
    apply w877358.w906786
    ext a
    simp [P, φ, ψ, w877358.v412612, ValuationSubring.mem_comap]
  have w472461 : ∀ f, P'.v121985 (j f) = P.v121985 f := fun f => by
    rw [← hP]
    exact (hw.w716734 Ω F F φ P f).1
  have hz : P'.v121985 (j P.v901826) = 1 := by rw [w472461, P.w768506 hw.w477299]
  have hK : X.K P' = X.K P := by
    rw [hw.w381394 Ω F X P' _ hz, hw.w381394 Ω F X P _ (P.w768506 hw.w477299),
      w538135 hw.w302471 X j τ hj hx, w472461]
  have h := hq P
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul] at h ⊢
  rw [hK]
  rcases h with h | h
  · left
    rw [h, map_zero]
  · right
    rwa [w472461]

end Frame

end w439130.w902588.Pair.w679100
