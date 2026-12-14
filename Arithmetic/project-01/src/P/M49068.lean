import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.w861917
open Matrix
open Fintype (card)

def w915899 (R : Type) [Ring R] : Prop := ∀ (δ : ℕ) (x y : R), 0 < δ → δ • x = δ • y → x = y

theorem w287424 : w915899 ℝ := fun δ x y hδ h => by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hδ.ne') h

theorem w518973 (w512847 : w023956) : w915899 w603599 := fun δ x y hδ h => by
  refine sub_eq_zero.mp (w512847.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [smul_sub, natCast_zsmul, natCast_zsmul, h, sub_self]

section alg
variable {κ ι : Type} {R : Type} [Ring R]

theorem w111286 (hR : w915899 R) {X Y : Matrix κ ι R} {δ : ℕ} (hδ : 0 < δ) (h : δ • X = δ • Y) : X = Y := by
  ext i j; exact hR δ _ _ hδ (by simpa using congrFun (congrFun h i) j)

theorem w847213 (δ : ℕ) (a : Matrix κ ι ℤ) : v930430 R (δ • a) = δ • v930430 R a := by ext; simp

theorem w856003 [DecidableEq ι] : v930430 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, one_apply]

theorem w460235 (a : Matrix κ ι ℤ) : v930430 R aᵀ = (v930430 R a)ᵀ := rfl

theorem v987561 [Fintype κ] [DecidableEq ι] {a : Matrix ι κ ℤ} {T : Matrix κ ι ℤ} {δ : ℕ} (h : a * T = δ • 1) :
    v930430 R a * v930430 R T = δ • 1 := by rw [← w099627, h, w847213, w856003]

variable [Fintype ι] [Fintype κ]

theorem w817084 (hR : w915899 R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (h2 : A * A' = δ • 1)
    (hc : A * J = J' * A) : A' * J' = J * A' := by
  refine w111286 hR hδ ?_
  calc δ • (A' * J') = A' * J' * (A * A') := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
    _ = A' * (A * J) * A' := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = δ • (J * A') := by rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

theorem w053341 (hR : w915899 R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (hc : A * J = J' * A) (w513829 : J' * J' = -1) :
    J * J = -1 := by
  refine w111286 hR hδ ?_
  calc δ • (J * J) = A' * (A * J) * J := by
        rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = A' * (J' * J') * A := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, hc]; simp only [Matrix.mul_assoc]
    _ = δ • (-1) := by rw [w513829, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h1, smul_neg]

theorem v004018 {μ : Type} [Fintype μ] {A : Matrix κ ι R} {B : Matrix ι μ R} {J₁ : Matrix μ μ R}
    {J : Matrix ι ι R} {J' : Matrix κ κ R} (hB : B * J₁ = J * B) (hA : A * J = J' * A) :
    A * B * J₁ = J' * (A * B) := by
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

end alg

section int
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem w547501 {A B : Matrix ι ι ℤ} {δ : ℕ} (hδ : 0 < δ) (h : A * B = δ • 1) : B * A = δ • 1 := by
  have hd : A.det ≠ 0 := by
    intro h0
    have := congrArg det h
    rw [det_mul, h0, zero_mul, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (by exact_mod_cast hδ.ne') this.symm
  have e1 : A.det • (B * A) = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
    calc A.det • (B * A) = (A.adjugate * A) * (B * A) := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = A.adjugate * (A * B) * A := by simp only [Matrix.mul_assoc]
      _ = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
          rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, adjugate_mul, smul_comm]
  ext i j
  exact mul_left_cancel₀ hd (by simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun e1 i) j)

theorem w198046 (hc : card ι = card κ) {T : Matrix κ ι ℤ} {a : Matrix ι κ ℤ} {δ : ℕ} (hδ : 0 < δ)
    (h : a * T = δ • 1) : T * a = δ • 1 := by
  let e := Fintype.equivOfCardEq hc
  have h1 : a.submatrix id e * T.submatrix e id = δ • 1 := by
    rw [submatrix_mul_equiv, h, submatrix_id_id]
  have h2 := w547501 hδ h1
  rw [← submatrix_mul T a e id e Function.bijective_id] at h2
  ext i j
  have := congrFun (congrFun h2 (e.symm i)) (e.symm j)
  simpa [one_apply] using this

end int

section blocks
variable {ι κ : Type}

theorem w891377 {R : Type} [Ring R] (A : Matrix ι ι ℤ) (D : Matrix κ κ ℤ) :
    v930430 R (fromBlocks A 0 0 D) = fromBlocks (v930430 R A) 0 0 (v930430 R D) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

theorem w241095 [Fintype ι] [Fintype κ] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hD.1) fun x hx => ?_
  have key : star x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x) = star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simp [dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec]
  rw [key]
  by_cases ha : x ∘ Sum.inl = 0
  · have hb : x ∘ Sum.inr ≠ 0 := fun hb => hx (by
      funext i; rcases i with i | i
      exacts [congrFun ha i, congrFun hb i])
    rw [ha]; simpa using hD.dotProduct_mulVec_pos hb
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos ha) (hD.posSemidef.dotProduct_mulVec_nonneg _)

end blocks

section sys
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem w282617 {L : w911996 Γ ι} {L' : w911996 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ v930430 ℝ a * L.j = L'.j * v930430 ℝ a ∧ ∀ s ∈ Δ, v930430 w603599 a * L.ρ s = L'.ρ s * v930430 w603599 a :=
  Iff.rfl

theorem w409661 (L : w911996 Γ ι) (L' : w911996 Γ κ) : (L.v078602 L').j = fromBlocks L.j 0 0 L'.j := rfl
theorem w165983 (L : w911996 Γ ι) (L' : w911996 Γ κ) (s : Γ) : (L.v078602 L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl

theorem v609327 (w512847 : w023956) (L : w911996 Γ ι) (L' : w911996 Γ κ) (Δ : Subgroup Γ) : v795985 (Hom L L' Δ) := by
  unfold v795985
  intro m a hm ha
  rw [w282617] at ha ⊢
  simp only [w847213, Matrix.smul_mul, Matrix.mul_smul] at ha
  exact ⟨w111286 w287424 hm ha.1, fun s hs => w111286 (w518973 w512847) hm (ha.2 s hs)⟩

theorem w810041 (L : w911996 Γ ι) : w571054 L L := by
  unfold w571054 w310676
  exact ⟨rfl, 1, w282617.2 ⟨by rw [w856003, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [w856003, Matrix.one_mul, Matrix.mul_one]⟩, 1, one_pos, 1, by simp⟩

theorem w620802 (w512847 : w023956) {L : w911996 Γ ι} {L' : w911996 Γ κ} (h : w571054 L L') : w571054 L' L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  have hb := w198046 hc hδ ha
  rw [w282617] at hT
  unfold w571054 w310676
  exact ⟨hc.symm, a, w282617.2 ⟨w817084 w287424 hδ (v987561 ha) (v987561 hb) hT.1,
    fun s _ => w817084 (w518973 w512847) hδ (v987561 ha) (v987561 hb) (hT.2 s (Subgroup.mem_top s))⟩,
    δ, hδ, T, hb⟩

theorem w761933 {L₁ L : w911996 Γ ι} {L' : w911996 Γ κ} (h₁ : w571054 L₁ L) (h : w571054 L L') : w571054 L₁ L' := by
  obtain ⟨_, T₁, hT₁, δ₁, hδ₁, a₁, ha₁⟩ := h₁
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  rw [w282617] at hT₁ hT
  unfold w571054 w310676
  refine ⟨hc, T * T₁, w282617.2 ⟨?_, fun s hs => ?_⟩, δ * δ₁, Nat.mul_pos hδ hδ₁, a₁ * a, ?_⟩
  · rw [w099627]; exact v004018 hT₁.1 hT.1
  · rw [w099627]; exact v004018 (hT₁.2 s hs) (hT.2 s hs)
  · calc a₁ * a * (T * T₁) = a₁ * (a * T) * T₁ := by simp only [Matrix.mul_assoc]
      _ = (δ * δ₁) • 1 := by
        rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ha₁, mul_smul]

theorem w370861 {L : w911996 Γ ι} {L' : w911996 Γ κ} (h : w571054 L L') (χ : Γ → w603599) (hp : w704041 χ L') :
    w704041 χ L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨E', hj, ⟨w400209, w238992⟩, w303042⟩ := hp
  rw [w282617] at hT
  unfold w704041 v601406 v209832
  refine ⟨Tᵀ * E' * T, w053341 w287424 hδ (v987561 ha) hT.1 hj, ⟨?_, ?_⟩, fun s => ?_⟩
  · simp [transpose_mul, w400209, Matrix.mul_assoc]
  · have hj2 : L.jᵀ * (v930430 ℝ T)ᵀ = (v930430 ℝ T)ᵀ * L'.jᵀ := by
      rw [← transpose_mul, ← transpose_mul, hT.1]
    have e : L.jᵀ * v930430 ℝ (Tᵀ * E' * T) = (v930430 ℝ T)ᴴ * (L'.jᵀ * v930430 ℝ E') * v930430 ℝ T := by
      calc L.jᵀ * v930430 ℝ (Tᵀ * E' * T) = L.jᵀ * (v930430 ℝ T)ᵀ * v930430 ℝ E' * v930430 ℝ T := by
            rw [w099627, w099627, w460235]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hj2, conjTranspose_eq_transpose_of_trivial]; simp only [Matrix.mul_assoc]
    have inj : Function.Injective (v930430 ℝ T).mulVec := by
      intro v w hvw
      have := congrArg (v930430 ℝ a *ᵥ ·) hvw
      simp only [mulVec_mulVec, v987561 ha, smul_mulVec, one_mulVec] at this
      exact funext fun i => w287424 δ _ _ hδ (by simpa using congrFun this i)
    rw [e]; exact w238992.conjTranspose_mul_mul_same inj
  · have h1 := hT.2 s (Subgroup.mem_top s)
    have h2 : (L.ρ s)ᵀ * (v930430 w603599 T)ᵀ = (v930430 w603599 T)ᵀ * (L'.ρ s)ᵀ := by
      rw [← transpose_mul, ← transpose_mul, h1]
    calc (L.ρ s)ᵀ * v930430 w603599 (Tᵀ * E' * T) * L.ρ s
        = (L.ρ s)ᵀ * (v930430 w603599 T)ᵀ * v930430 w603599 E' * (v930430 w603599 T * L.ρ s) := by
          rw [w099627, w099627, w460235]; simp only [Matrix.mul_assoc]
      _ = (v930430 w603599 T)ᵀ * ((L'.ρ s)ᵀ * v930430 w603599 E' * L'.ρ s) * v930430 w603599 T := by
          rw [h2, h1]; simp only [Matrix.mul_assoc]
      _ = χ s • v930430 w603599 (Tᵀ * E' * T) := by
          rw [w303042 s, Matrix.mul_smul, Matrix.smul_mul, w099627, w099627, w460235]

theorem w381084 {L L₁ : w911996 Γ ι} {L' L₁' : w911996 Γ κ} (h : w571054 L₁ L) (h' : w571054 L₁' L') :
    w571054 (L₁.v078602 L₁') (L.v078602 L') := by
  obtain ⟨_, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨_, T', hT', δ', w472162, a', ha'⟩ := h'
  rw [w282617] at hT hT'
  unfold w571054 w310676
  refine ⟨rfl, fromBlocks T 0 0 T', w282617.2 ⟨?_, fun s hs => ?_⟩, δ * δ', Nat.mul_pos hδ w472162,
    fromBlocks (δ' • a) 0 0 (δ • a'), ?_⟩
  · rw [w891377, w409661, w409661, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.1, hT'.1]
  · rw [w891377, w165983, w165983, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.2 s hs, hT'.2 s hs]
  · have e1 : δ' • a * T = (δ * δ') • (1 : Matrix ι ι ℤ) := by
      rw [Matrix.smul_mul, ha, smul_smul, Nat.mul_comm]
    have e2 : δ • a' * T' = (δ * δ') • (1 : Matrix κ κ ℤ) := by rw [Matrix.smul_mul, ha', smul_smul]
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, e1, e2]
    rw [← fromBlocks_one, fromBlocks_smul]; simp only [smul_zero]

theorem w228307 {L : w911996 Γ ι} {L' : w911996 Γ κ} (χ : Γ → w603599) (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ)
    (h : v601406 χ L E) (h' : v601406 χ L' E') : v601406 χ (L.v078602 L') (fromBlocks E 0 0 E') := by
  obtain ⟨hj, ⟨w400209, w238992⟩, w303042⟩ := h
  obtain ⟨hj', ⟨w152260, w669096⟩, w799454⟩ := h'
  unfold v601406 v209832
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [w409661, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [hj, hj']
  · rw [fromBlocks_transpose, w400209, w152260, fromBlocks_neg]; simp
  · have e : (fromBlocks L.j 0 0 L'.j)ᵀ * (fromBlocks E 0 0 E').map (Int.cast : ℤ → ℝ) =
        fromBlocks (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) 0 0 (L'.jᵀ * E'.map (Int.cast : ℤ → ℝ)) := by
      rw [fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]; simp
    rw [w409661, e]; exact w241095 w238992 w669096
  · rw [w165983, w891377, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp [w303042 s, w799454 s]

end sys
end w872523.P.w861917

open w872523.P.w861917 in
theorem w872523.P.w647828 (w208075 : w872523.w023956) : w872523.w733392 := by
  unfold w872523.w733392 w872523.v033979
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨fun Δ => v609327 w208075 L L' Δ, w810041 L,
    fun h => ⟨w620802 w208075 h, fun L₁ h₁ => w761933 h₁ h, fun χ hp => w370861 h χ hp⟩,
    fun L₁ L₁' h₁ h₁' => w381084 h₁ h₁', fun χ E E' hE w745764 => w228307 χ E E' hE w745764⟩
