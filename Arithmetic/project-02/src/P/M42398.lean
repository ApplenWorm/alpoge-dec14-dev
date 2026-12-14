import P.M40050
import P.M54676

noncomputable section

namespace w439130.w902588.v581810

open scoped Classical

namespace w878411

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def conj (j : F ≃+* F) (a : Derivation ℤ F F) : Derivation ℤ F F :=
  Derivation.mk'
    { toFun := fun f => j (a (j.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by simp only [map_zsmul, RingHom.id_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

theorem v722547 (j : F ≃+* F) (a : Derivation ℤ F F) (f : F) : conj j a f = j (a (j.symm f)) := rfl

def w171896 (j : w205338 k F F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk'
    { toFun := fun f => j.σ (D (j.σ.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by
        have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
        simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, j.comm, RingEquiv.apply_symm_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

variable [w030724 k F]

theorem w113062 (hT : w387124) (j : w205338 k F F) (P : w877358 k F) (n : ℤ) (f : F) :
    (P.v412612 j).v494659 n (j.σ f) ↔ P.v494659 n f := by
  unfold w877358.v494659
  rw [(hT k F F j P f).1, map_eq_zero_iff _ j.σ.injective]

theorem w018591 (hT : w387124) (j : w205338 k F F) (P : w877358 k F) (z f : F) (m : ℕ) :
    (P.v412612 j).v706487 (j.σ z) (j.σ f) m = j.σ (P.v706487 z f m) := by
  induction m with
  | zero => simp only [w877358.v706487, map_mul, map_zpow₀, (hT k F F j P f).1]
  | succ m ih =>
    simp only [w877358.v706487, ih, map_div₀, map_sub, j.comm, (hT k F F j P _).2]

theorem w788598 (hT : w387124) (j : w205338 k F F) (P : w877358 k F) (z f : F) (i : ℤ) :
    (P.v412612 j).v010477 (j.σ z) i (j.σ f) = j.τ (P.v010477 z i f) := by
  unfold w877358.v010477
  rw [(hT k F F j P f).1]
  split_ifs
  · simp
  · rw [w018591 hT, (hT k F F j P _).2]

end w878411

open w878411

theorem w062197 : w350594 := by
  intro hC _ hL hS k F _ _ _ _ X j d d' a w223204 ha
  have hT := hC.w716734
  have w647901 := hC.w477299
  obtain ⟨⟨D, N, hP⟩, w472461⟩ := hL k F X d a ha
  set a' := conj j.σ a with w178485
  have ha' : w076961 d' a' := fun c => by
    have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
    rw [w178485, v722547, hs, ha, j.comm, ← w223204, RingEquiv.apply_symm_apply]
  have w319989 : X.D (j.σ X.x) ≠ 0 ∧ ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := by
    have h1 : w171896 j X.D (j.σ X.x) = 1 := by
      simp [w171896, X.hD]
    have h2 := hC.w302471 k F (w171896 j X.D) X.D (j.σ X.x) h1
    have h3 : ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := fun w => by
      conv_lhs => rw [h2]
      simp [w171896]
    refine ⟨fun h0 => ?_, h3⟩
    have := congrArg (fun D : Derivation k F F => D X.x) h2
    simp [h0, X.hD] at this
  obtain ⟨hD0, w188873⟩ := w319989
  set D' := D.image (w877358.v412612 j) with w310851
  set z' : w877358 k F → F := fun P' => j.σ (P'.v412612 j.symm).v901826 with w619208
  have hinj : Set.InjOn (w877358.v412612 j) (D : Set (w877358 k F)) :=
    fun P _ Q _ h => (w877358.w455234 j).1 h
  have hP' : w071360 a' D' z' N := by
    refine ⟨fun P' w797023 => ?_, fun P' w797023 => ?_⟩
    · obtain ⟨P, w883164, rfl⟩ := Finset.mem_image.mp w797023
      simp only [w619208, w877358.w510869, w178485, v722547, RingEquiv.symm_apply_apply]
      refine ⟨?_, (w113062 hT j P _ _).2 (hP.1 P w883164).2⟩
      rw [(hT k F F j P _).1]
      exact (hP.1 P w883164).1
    · set P₀ := P'.v412612 j.symm with hP₀
      have w798972 : P₀ ∉ D := fun h => w797023 (Finset.mem_image.mpr ⟨P₀, h, w877358.w430563 j P'⟩)
      have hw : P₀.v121985 (j.σ.symm P'.v901826) = 1 := by
        rw [hP₀]
        exact (hT k F F j.symm P' P'.v901826).1.trans (P'.w768506 w647901)
      have hw0 : P₀.v494659 0 (j.σ.symm P'.v901826) := Or.inr (by rw [hw]; norm_num)
      have hA := ((w472461 P₀ P₀.v901826 (P₀.w768506 w647901)).2.1 (hP.2 P₀ w798972) _).1 hw0
      have h := (w113062 hT j P₀ 0 _).2 hA
      rw [hP₀, w877358.w430563] at h
      exact h
  refine ⟨a', ha', fun q hq hq' => ?_⟩
  rw [hS k F X d' a' D' z' N ha' hP' _ hq', hS k F X d a D (fun P => P.v901826) N ha hP q hq, map_sum,
    w310851, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [w619208, w877358.w510869, w178485, v722547, RingEquiv.symm_apply_apply]
  rw [w188873 P.v901826, ← w788598 hT j P]
  congr 1
  rw [map_mul, map_div₀, map_pow, mul_pow, mul_comm (X.D (j.σ X.x) ^ 2) (j.σ (X.D P.v901826) ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hD0)]

end w439130.w902588.v581810
