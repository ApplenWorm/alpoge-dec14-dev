import P.M87277
import P.M54676

noncomputable section

namespace w439130.w902588.Height

open Module v581810
open scoped NNReal Classical

namespace w618701

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

theorem w007175 (hI : w312677) (X : Frame Ω F) (x : w877358 Ω F) (n j : ℤ) {f : F}
    (hf : f ∈ X.R n (-Finsupp.single x j)) : x.v494659 (j - n * X.K x) f := by
  rw [Frame.R, hI Ω F] at hf
  have := hf x
  simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same] at this
  exact x.w826404 (by omega) this

theorem w071855 (hI : w312677) (hK : w186646) (X : Frame Ω F) (x : w877358 Ω F)
    (hz : x.v121985 x.v901826 = 1) (n j : ℤ) (f : F) :
    f ∈ X.R n (-Finsupp.single x (j + 1)) ↔
      f ∈ X.R n (-Finsupp.single x j) ∧ v325187 X n x.v901826 x j f = 0 := by
  obtain ⟨-, -, -, -, w112245, -, -, -, w986159, -⟩ := hK Ω F X x x.v901826 hz
  have hx : ∀ m : ℤ, f ∈ X.R n (-Finsupp.single x m) ↔
      x.v494659 (m - n * X.K x) f ∧ ∀ P, P ≠ x → P.v494659 (-(n * X.K P)) f := by
    intro m
    rw [Frame.R, hI Ω F]
    constructor
    · intro h
      refine ⟨?_, fun P hP => ?_⟩
      · have := h x
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same] at this
        exact x.w826404 (by omega) this
      · have := h P
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte] at this
        exact P.w826404 (by omega) this
    · rintro ⟨h1, h2⟩ P
      by_cases hP : P = x
      · subst hP
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same]
        exact P.w826404 (by omega) h1
      · simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte]
        exact P.w826404 (by omega) (h2 P hP)
  rw [hx, hx, w986159, w986159, w112245, w112245]
  unfold v325187
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun l hl => h1 l (by omega), h2⟩, h1 j (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun l hl => ?_, h2⟩
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
    · exact h1 l hl
    · exact h3

end w618701

theorem w029028 : w928705 := by
  intro hC hA hB hK hL L Ω F _ _ _ _ _ _ t ht hg C x h hh n hn j w713276
  obtain ⟨μ, hμ, hs, rfl⟩ := hh
  have hz : x.v121985 x.v901826 = 1 := x.w768506 hC.w477299
  have hM := hA.mean L Ω t ht
  have hD := hA.degree L Ω t ht F F F
  obtain ⟨w081924, w239453, -⟩ := hK Ω F C.X x x.v901826 hz
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => v325187 C.X n x.v901826 x j q
      map_add' := fun f g => by simp only [v325187, add_div]; exact w081924 _ _ _
      map_smul' := fun c f => by simp only [v325187, smul_div_assoc, RingHom.id_apply]; exact w239453 _ _ _ }
  set W := C.X.R n (-Finsupp.single x (j : ℤ)) with w591657
  have w547309 : W ≤ C.X.R n 0 := w916034 hC.w335429 (Finsupp.le_def.mpr fun P => by
    simp only [Finsupp.add_apply, Finsupp.neg_apply, add_zero,
      Finsupp.single_apply]
    split_ifs <;> omega)
  have w441061 : W ⊓ LinearMap.ker l = C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) := by
    ext f
    rw [w618701.w071855 hC.w335429 hK C.X x hz]
    rfl
  have w902375 : w092911 (C.ν n) W := hD.sub _ _ _ (hB L Ω F t ht hg C n hn).1 w547309
  have hex : ∃ v ∈ W, l v ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply w713276
    rw [← w441061]
    exact inf_eq_left.mpr fun v w573381 => hcon v w573381
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, h1⟩ := (hμ b).unit
    rw [hb] at h1
    simp at h1
  set m : ℤ := n + j with hm
  have hφ : ∀ b, μ b ^ m ≠ 0 := fun b => zpow_ne_zero _ (hμ0 b)
  have w585416 : v114827 fun b => w553964 (μ b ^ m) := by
    have := hM.map₂ (fun a _ => (m : ℝ) * a) _ _ (by simp) hs hs
    simpa [w129929] using this
  have key := ((hL L Ω t ht F (C.ν n) W l (fun b => μ b ^ m) w902375 hex hφ).2 w585416).1
    fun b v w573381 => (hμ b).upper n (by omega) j v (w547309 w573381) (w618701.w007175 hC.w335429 C.X x n j w573381)
  have w850081 : (v463997 fun b => w553964 (μ b ^ m)) = m * v463997 fun b => w553964 (μ b) := by
    rw [← hM.w327158.smul (m : ℝ) _ hs]
    congr 1
    funext b
    simp [w129929]
  rw [w441061, w850081] at key
  unfold v201174
  rw [hm] at key
  push_cast at key
  linarith

end w439130.w902588.Height
