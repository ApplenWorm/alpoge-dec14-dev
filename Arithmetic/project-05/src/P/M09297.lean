module
public import P.M44687

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open MvPolynomial IntermediateField Equiv

section Pivot
open scoped Matrix
variable {K : Type} [Field K] {s : ℕ}

def w188319 (r : Fin s → Fin s → K) (π : Perm (Fin s)) (k : ℕ) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun b => if b.val < k then r (π b) else Pi.single b 1

theorem w016693 {M : Matrix (Fin s) (Fin s) K} (σ : Perm (Fin s)) (h : M.det ≠ 0) :
    (M.submatrix σ id).det ≠ 0 := by
  rw [Matrix.det_permute]
  rcases Int.units_eq_one_or (Perm.sign σ) with hσ | hσ <;> simp [hσ, h]

theorem w057797 (r : Fin s → Fin s → K) (π : Perm (Fin s)) {k : ℕ} (hk : k < s)
    (h : ∀ k', k + 1 ≤ k' → (w188319 r π k').det ≠ 0) :
    ∃ π' : Perm (Fin s), ∀ k', k ≤ k' → (w188319 r π' k').det ≠ 0 := by
  classical
  obtain ⟨w219224, w058584⟩ : ∃ w219224 : Fin s, w219224.val = k := ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) K, M = w188319 r π (k + 1) := ⟨_, rfl⟩
  have w646646 : M.det ≠ 0 := hM ▸ h (k + 1) le_rfl
  obtain ⟨x, hx⟩ : ∃ x : Fin s → K, x = Pi.single w219224 1 := ⟨_, rfl⟩
  have hsum : ∑ b, (x ᵥ* M⁻¹) b • M b = x := by
    have h1 : (x ᵥ* M⁻¹) ᵥ* M = x := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 w646646), Matrix.vecMul_one]
    conv_rhs => rw [← h1]
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  obtain ⟨a, hak, hca⟩ : ∃ a : Fin s, a.val < k + 1 ∧ (x ᵥ* M⁻¹) a ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 := congrFun hsum w219224
    rw [Finset.sum_apply] at h1
    have h0 : ∑ b, ((x ᵥ* M⁻¹) b • M b) w219224 = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val < k + 1
      · simp [hno b hb]
      · have w051119 : w219224 ≠ b := by rintro rfl; omega
        have hMb : M b w219224 = 0 :=     by
          rw [hM, w188319, Matrix.of_apply, ite_eq_right hb, Pi.single_apply, ite_eq_right w051119]
        rw [Pi.smul_apply, hMb, smul_zero]
    rw [h0, hx, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  have w557112 : (M.updateRow a x).det = (x ᵥ* M⁻¹) a * M.det := by
    conv_lhs => rw [← hsum]
    rw [Matrix.det_updateRow_sum, smul_eq_mul]
  have hswap : ∀ k', k + 1 ≤ k' →
      w188319 r (π * swap a w219224) k' = (w188319 r π k').submatrix (swap a w219224) id := by
    intro k' hk'
    ext b j
    simp only [w188319, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id]
    by_cases hb : b.val < k'
    · have w718680 : (swap a w219224 b).val < k' := by
        rcases eq_or_ne b a with h1 | h1
        · rw [h1, swap_apply_left]; omega
        rcases eq_or_ne b w219224 with h2 | h2
        · rw [h2, swap_apply_right]; omega
        · rw [swap_apply_of_ne_of_ne h1 h2]; exact hb
      simp [hb, w718680]
    · have h1 : b ≠ a := by rintro rfl; omega
      have h2 : b ≠ w219224 := by rintro rfl; omega
      rw [swap_apply_of_ne_of_ne h1 h2]
  have hsub : w188319 r (π * swap a w219224) k = (M.updateRow a x).submatrix (swap a w219224) id := by
    ext b j
    simp only [w188319, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id, Matrix.updateRow_apply]
    rcases eq_or_ne b w219224 with rfl | w051119
    · simp [w058584, hx]
    rcases eq_or_ne b a with rfl | hba
    · have hbv : b.val < k := by
        have : b.val ≠ k := fun e => w051119 (Fin.ext (e.trans w058584.symm))
        omega
      simp [hbv, hM, w188319, Ne.symm w051119, w058584]
    · have hbv : b.val ≠ k := fun e => w051119 (Fin.ext (e.trans w058584.symm))
      rw [swap_apply_of_ne_of_ne hba w051119]
      simp only [hba, ite_false, hM, w188319, Matrix.of_apply]
      by_cases hb : b.val < k
      · simp [hb, show b.val < k + 1 by omega]
      · simp [hb, show ¬ b.val < k + 1 by omega]
  refine ⟨π * swap a w219224, fun k' hk' => ?_⟩
  rcases eq_or_lt_of_le hk' with rfl | hlt
  · rw [hsub]
    exact w016693 _ (by rw [w557112]; exact mul_ne_zero hca w646646)
  · rw [hswap k' hlt]
    exact w016693 _ (h k' hlt)

theorem w691712 (r : Fin s → Fin s → K) (hr : (Matrix.of r).det ≠ 0) :
    ∃ π : Perm (Fin s), ∀ k, (w188319 r π k).det ≠ 0 := by
  have key : ∀ m ≤ s, ∃ π : Perm (Fin s), ∀ k', s - m ≤ k' → (w188319 r π k').det ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, fun k' hk' => ?_⟩
      have hr' : w188319 r 1 k' = Matrix.of r := by
        ext b j
        have := b.isLt
        simp [w188319, show b.val < k' by omega]
      rw [hr']
      exact hr
    | succ m ih =>
      intro hm
      obtain ⟨π, hπ⟩ := ih (by omega)
      exact w057797 r π (k := s - (m + 1)) (by omega) fun k' hk' => hπ k' (by omega)
  obtain ⟨π, hπ⟩ := key s le_rfl
  exact ⟨π, fun k => hπ k (by omega)⟩

end Pivot

section Frames
variable {s : ℕ} {w421579 : Type}

def w689494 (k : ℕ) (β : Fin s → Option w421579) : Fin s → Option w421579 := fun i => if i.val < k then β i else none

def w190686 (β : Fin s → Option w421579) : ℕ :=
  (Finset.univ.filter fun i => (β i).isSome).sup fun i => i.val + 1

def w686232 (hs : 0 < s) (β : Fin s → Option w421579) : Fin s :=
  ⟨w190686 β - 1, by
    have : w190686 β ≤ s := Finset.sup_le fun i _ => i.isLt
    omega⟩

theorem w785674 {β : Fin s → Option w421579} {i : Fin s} (h : w190686 β ≤ i.val) : β i = none := by
  by_contra w713276
  have : i.val + 1 ≤ w190686 β :=
    Finset.le_sup (f := fun i : Fin s => i.val + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 w713276⟩)
  omega

theorem w021982 (hs : 0 < s) {β : Fin s → Option w421579} (h : ∃ i, β i ≠ none) :
    β (w686232 hs β) ≠ none := by
  obtain ⟨i, hi⟩ := h
  have w713276 : (Finset.univ.filter fun i => (β i).isSome).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hi⟩⟩
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup _ w713276 fun i : Fin s => i.val + 1
  have hlj : w686232 hs β = j := Fin.ext (by simp [w686232, w190686, hjs])
  rw [hlj]
  exact Option.isSome_iff_ne_none.1 (Finset.mem_filter.1 hj).2

theorem w493473 (hs : 0 < s) (β : Fin s → Option w421579) (k : ℕ) :
    w689494 k (Function.update β (w686232 hs β) none) = w689494 (min k (w686232 hs β).val) β := by
  funext i
  simp only [w689494]
  by_cases hi : i = w686232 hs β
  · subst hi
    simp
  rw [Function.update_of_ne hi]
  have w573381 : i.val ≠ (w686232 hs β).val := fun e => hi (Fin.ext e)
  have hp : (w686232 hs β).val = w190686 β - 1 := rfl
  by_cases hlt : i.val < (w686232 hs β).val
  · by_cases hk : i.val < k
    · simp [hk, show i.val < min k (w686232 hs β).val by omega]
    · simp [hk, show ¬ i.val < min k (w686232 hs β).val by omega]
  · have hnone : β i = none := w785674 (by omega)
    simp [hnone, show ¬ i.val < min k (w686232 hs β).val by omega]

theorem w506054 {k : ℕ} (hk : s ≤ k) (β : Fin s → Option w421579) : w689494 k β = β := by
  funext i
  simp [w689494, show i.val < k by have := i.isLt; omega]

variable {K : w246491 s}

theorem w416975 (v : w421579 → K) (β : Fin s → Option w421579) (p : Fin s) :
    w109198 v (Function.update β p none) = Function.update (w109198 v β) p (w577011 K p) := by
  funext i
  by_cases hi : i = p
  · subst hi
    simp [w109198]
  · simp [w109198, Function.update_of_ne hi]

theorem w807566 (𝒟 : w297992 K) (v : w421579 → K) : 𝒟.det (w109198 v fun _ => none) = 1 := by
  have h : (Matrix.of fun a i => 𝒟.D i (w109198 v (fun _ : Fin s => (none : Option w421579)) a)) = 1 := by
    ext a i
    simp [w109198, 𝒟.coord, Matrix.one_apply, eq_comm]
  unfold w297992.det
  rw [h, Matrix.det_one]

theorem w328346 {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) (i : Fin s) : w046834 X b (w577011 K i) := by
  have w978978 : ∀ r : ℝ, 1 ≤ r → (1 : ℝ) ≤ X * r := fun r hr => by
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hcoe : ((v671116 (MvPolynomial.X i) : w658516 s) : w384117 s) =
      algebraMap (w932981 s) (w384117 s) (algebraMap (w222586 s) (w932981 s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨v671116 (MvPolynomial.X i), 1, ?_, ?_, ?_, ?_, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · simp
  · intro χ r hr hχ
    calc ‖χ (v671116 (MvPolynomial.X i))‖ ≤ r := hχ i
      _ ≤ X * r := by
        have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
        nlinarith [mul_nonneg (sub_nonneg.2 hX2) (sub_nonneg.2 hr)]
      _ ≤ (X * r) ^ b := le_self_pow₀ (w978978 r hr) (by omega)
  · intro χ r hr _
    rw [map_one, norm_one]
    exact one_le_pow₀ (w978978 r hr)
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

end Frames

theorem w430330 (hC : v389074) {F : Type} [Field F] {s : ℕ} (D : Fin s → Derivation ℤ F F)
    (u : Fin s → F) (t : F) (p : Fin s) (P : MvPolynomial (Option (Fin s)) ℤ)
    (hP : aeval (fun o => o.elim t u) P = 0) :
    (Matrix.of fun a i => D i (Function.update u p t a)).det * aeval (fun o => o.elim t u) (pderiv none P) =
      -(aeval (fun o => o.elim t u) (pderiv (some p) P) * (Matrix.of fun a i => D i (u a)).det) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) F, M = Matrix.of fun a i => D i (u a) := ⟨_, rfl⟩
  have w908846 : aeval (fun o => o.elim t u) (pderiv none P) • (fun i => D i t) =
      ∑ a, (-aeval (fun o => o.elim t u) (pderiv (some a) P)) • M a := by
    funext i
    have h := hC F (Option (Fin s)) (D i) (fun o => o.elim t u) P
    rw [hP, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination -h
  have w500772 : (Matrix.of fun a i => D i (Function.update u p t a)) = M.updateRow p (fun i => D i t) := by
    ext a i
    by_cases ha : a = p
    · subst ha
      simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, ha, hM]
  have hsum := Matrix.det_updateRow_sum M p fun a => -aeval (fun o => o.elim t u) (pderiv (some a) P)
  rw [w500772, ← hM, mul_comm (Matrix.det _), ← Matrix.det_updateRow_smul, w908846, hsum, smul_eq_mul]
  ring

theorem w702974 (G : ℕ → ℕ) (hC : v389074) (hE : w742051 G) : w591980 G := by
  classical
  intro X b s w421579 _ _ Θ 𝒟 v hX hs w718680 hΘ w795580 w573381
  have hb1 : 1 ≤ b := by omega
  set S : Finset (Fin s → Option w421579) :=
    Finset.univ.filter fun β => ∀ k, 𝒟.det (w109198 v (w689494 k β)) ≠ 0 with hS
  have hmem : ∀ β, β ∈ S ↔ ∀ k, 𝒟.det (w109198 v (w689494 k β)) ≠ 0 := fun β => by simp [hS]
  have w910540 : (fun _ => none) ∈ S := (hmem _).2 fun k => by
    have h0 : w689494 k (fun _ : Fin s => (none : Option w421579)) = fun _ => none := by
      funext i
      simp [w689494]
    rw [h0, w807566]
    exact one_ne_zero
  have w992497 : ∀ β ∈ S, Function.update β (w686232 hs β) none ∈ S := fun β hβ => (hmem _).2 fun k => by
    rw [w493473]
    exact (hmem β).1 hβ _
  have w278744 : ∀ β ∈ S, 𝒟.det (w109198 v β) ≠ 0 := fun β hβ => by
    have h := (hmem β).1 hβ s
    rwa [w506054 le_rfl] at h
  let root : S := ⟨fun _ => none, w910540⟩
  let pos : S → Fin s := fun β => w686232 hs β.1
  let par : S → S := fun β => ⟨Function.update β.1 (w686232 hs β.1) none, w992497 β.1 β.2⟩
  have w762077 : ∀ (β : S) (o : Option (Fin s)), w046834 X b (o.elim (w577011 _ (pos β)) (w109198 v β.1)) := by
    intro β o
    rcases o with _ | i
    · exact w328346 hX hb1 _
    · show w046834 X b (w109198 v β.1 i)
      unfold w109198
      rcases β.1 i with _ | σ
      · exact w328346 hX hb1 _
      · exact w573381 σ
  have hrel : ∀ β : S, ∃ P : MvPolynomial (Option (Fin s)) ℤ, v721114 X (G b) P ∧ (β ≠ root →
      aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β.1)) P = 0 ∧
      aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β.1)) (pderiv none P) ≠ 0 ∧
      aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β.1)) (pderiv (some (pos β)) P) ≠ 0) := by
    intro β
    by_cases hβ : β = root
    · exact ⟨0, by simp [v721114, w526300], fun h => absurd hβ h⟩
    · have w974735 : 𝒟.det (Function.update (w109198 v β.1) (pos β) (w577011 _ (pos β))) ≠ 0 := by
        rw [← w416975]
        exact w278744 _ (par β).2
      obtain ⟨P, hPs, hP0, w773064, hPp⟩ := hE X b s Θ 𝒟 (fun o => o.elim (w577011 _ (pos β)) (w109198 v β.1))
        (pos β) hX w718680 hΘ w795580 (w762077 β) (w278744 _ β.2) w974735
      exact ⟨P, hPs, fun _ => ⟨hP0, w773064, hPp⟩⟩
  choose P hPs w614946 using hrel
  refine ⟨S, root, par, pos, P, rfl, fun β => ⟨w278744 _ β.2, hPs β⟩, fun β hβ => ?_, fun H hH => ?_⟩
  · obtain ⟨hP0, w773064, hPp⟩ := w614946 β hβ
    have w713276 : ∃ i, β.1 i ≠ none := by
      by_contra w264725
      push Not at w264725
      exact hβ (Subtype.ext (funext w264725))
    refine ⟨w021982 hs w713276, rfl, hP0, w773064, hPp, ?_⟩
    have h := w430330 hC 𝒟.D (w109198 v β.1) (w577011 _ (pos β)) (pos β) (P β) hP0
    rw [← w416975] at h
    exact h
  · obtain ⟨π, hπ⟩ := w691712 (fun a i => 𝒟.D i (v (H a))) hH
    refine ⟨π, (hmem _).2 fun k => ?_⟩
    have hm : (Matrix.of fun a i => 𝒟.D i (w109198 v (w689494 k fun a => some (H (π a))) a)) =
        w188319 (fun a i => 𝒟.D i (v (H a))) π k := by
      ext a i
      by_cases ha : a.val < k
      · simp [w188319, w689494, w109198, ha]
      · simp [w188319, w689494, w109198, ha, 𝒟.coord, Pi.single_apply]
    unfold w297992.det
    rw [hm]
    exact hπ k

theorem w951475 : w027675 := by
  rintro hC ⟨G₀, hG₀⟩
  exact ⟨G₀, fun G hG hle => w702974 G hC (hG₀ G hG hle)⟩

end w439130.w966260.w930355
