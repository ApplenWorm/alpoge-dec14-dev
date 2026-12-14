import P.M15683
import P.M32220

noncomputable section

namespace w439130.w902588.v819083.w579306

open w439130.w902588

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

theorem w727103 (hO : w259040) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (f : F) :
    X.D (j f) = j (X.D f) := by
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
  let D' : Derivation Ω F F :=
    { toFun := fun f => j (X.D (j.symm f))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        change j (X.D (j.symm (c • a))) = c • j (X.D (j.symm a))
        rw [Algebra.smul_def, map_mul, hs, ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def,
          map_mul, hj, RingEquiv.apply_symm_apply, ← Algebra.smul_def]
      map_one_eq_zero' := by
        change j (X.D (j.symm 1)) = 0
        rw [map_one, X.D.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change j (X.D (j.symm (a * b))) = a • j (X.D (j.symm b)) + b • j (X.D (j.symm a))
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, RingEquiv.apply_symm_apply] }
  have w228860 : D' X.x = 1 := by
    change j (X.D (j.symm X.x)) = 1
    rw [j.symm_apply_eq.2 hx.symm, X.hD, map_one]
  have h := congrArg (fun E : Derivation Ω F F => E (j f)) (hO Ω F X.D D' X.x X.hD)
  simp only [w228860, one_smul] at h
  change j (X.D (j.symm (j f))) = X.D (j f) at h
  rw [RingEquiv.symm_apply_apply] at h
  exact h.symm

theorem w993423 (cl : w325526) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (P : w877358 Ω F) :
    X.K (P.v412612 ⟨j, σ, hj⟩) = X.K P := by
  have hp := P.w768506 cl.w477299
  have hz : (P.v412612 ⟨j, σ, hj⟩).v121985 (j P.v901826) = 1 :=
    ((cl.w716734 Ω F F ⟨j, σ, hj⟩ P P.v901826).1).trans hp
  rw [(X.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 _ hz).2,
    (X.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 P hp).2,
    w727103 cl.w302471 X j σ hj hx, (cl.w716734 Ω F F ⟨j, σ, hj⟩ P _).1]

theorem w350131 [Algebra ℂ Ω] (cl : w325526) (X : Frame Ω F) (hx : X.x ∈ w960936 Ω F) :
    v240138 (w169090 Ω X.K) := by
  intro j σ hj q hq
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, AlgEquiv.apply_symm_apply]
  have hxs : j.symm X.x = X.x := j.symm_apply_eq.2 (hx j σ hj).symm
  rw [cl.w335429] at hq ⊢
  intro Q
  let φ : w205338 Ω F F := ⟨j.symm, σ.symm.toRingEquiv, hs⟩
  have hK := w993423 cl X j.symm σ.symm.toRingEquiv hs hxs Q
  have w472461 := (cl.w716734 Ω F F φ Q (j q)).1
  change (Q.v412612 φ).v121985 (j.symm (j q)) = Q.v121985 (j q) at w472461
  rw [RingEquiv.symm_apply_apply] at w472461
  rcases hq (Q.v412612 φ) with h | h
  · left
    rw [h, map_zero]
  · right
    change -(X.K (Q.v412612 φ)) ≤ (Q.v412612 φ).v121985 q at h
    rw [hK, w472461] at h
    exact h

end w439130.w902588.v819083.w579306
