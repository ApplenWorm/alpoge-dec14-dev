module
public import P.M20477
public import P.M91956

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private lemma w395801 {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (γ : Matrix ι ι ℤ) : w823174 n γ ↔ γ.map (Int.cast : ℤ → ZMod n) = 1 := by
  constructor
  · intro h
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (h i j)
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    by_cases hij : i = j <;> simp [one_apply, hij]
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1
    have := congrFun (congrFun h i) j
    rw [Matrix.map_apply] at this
    rw [Matrix.sub_apply, Int.cast_sub, this]
    by_cases hij : i = j <;> simp [one_apply, hij]

private lemma w274446 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {γ δ : Matrix ι ι ℤ} (hγ : w823174 n γ) (hδ : w823174 n δ) :
    w823174 n (γ * δ) := by
  rw [w395801] at hγ hδ ⊢
  have := Matrix.map_mul (f := Int.castRingHom (ZMod n)) (L := γ) (M := δ)
  simp only [Int.coe_castRingHom] at this
  rw [this, hγ, hδ, Matrix.one_mul]

private lemma w448643 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hA : w823174 2 A) (hB : ∀ i j, (2 : ℤ) ∣ B i j) (hC : ∀ i j, (2 : ℤ) ∣ C i j)
    (hD : w823174 2 D) : w823174 2 (fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [one_apply] using hA i j
  · simpa [one_apply] using hB i j
  · simpa [one_apply] using hC i j
  · simpa [one_apply] using hD i j

private lemma w898573 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma w400285 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma w729956 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma w359380 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hu : IsUnit (w105714 γ₂ τ).det) :
    w105714 (γ₁ * γ₂) τ = w105714 γ₁ (w004090 γ₂ τ) * w105714 γ₂ τ := by
  have w428092 : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) =
      γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
    simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := w004090 γ₂ τ with hτ₂
  set Q₂ := w105714 γ₂ τ with hQ₂
  have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
    rw [hτ₂, w004090, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have w074844 : w105714 γ₁ τ₂ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
  have w916961 : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
  have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
      G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
  rw [w105714, w428092, w400285, w729956, w074844, h2, h1, w916961]
  noncomm_ring

private def w114773 (a : ZMod 4) : ℂ := if a = 1 then 1 else -1

private lemma w409356 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    w058463 γ = w114773 ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) := rfl

private lemma w864894 {a b : ZMod 4} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) :
    w114773 (a * b) = w114773 a * w114773 b := by
  have e : (3 : ZMod 4) * 3 = 1 := by decide
  have n : (3 : ZMod 4) ≠ 1 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [w114773, e, n]

private lemma w218427 {n : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : w823174 n γ) : w823174 n γ.toBlocks₂₂ := fun i j => by
  simpa [toBlocks₂₂, one_apply] using h (Sum.inr i) (Sum.inr j)

private lemma w004838 {n : ℕ} {D : Matrix (Fin g) (Fin g) ℤ}
    (h : w823174 n D) : ((D.det : ℤ) : ZMod n) = 1 := by
  rw [w395801] at h
  have := RingHom.map_det (Int.castRingHom (ZMod n)) D
  simp only [Int.coe_castRingHom, RingHom.mapMatrix_apply] at this
  rw [this, h, det_one]

private lemma w843932 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : w823174 2 γ) :
    ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 ∨ ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 3 := by
  have h2 := w004838 (w218427 h)
  have h2' : γ.toBlocks₂₂.det % 2 = 1 := by
    have := (ZMod.intCast_eq_intCast_iff' (γ.toBlocks₂₂.det) 1 2).1 (by simpa using h2)
    simpa using this
  have h4 : γ.toBlocks₂₂.det % 4 = 1 ∨ γ.toBlocks₂₂.det % 4 = 3 := by omega
  rw [← ZMod.intCast_mod (γ.toBlocks₂₂.det) 4]
  have w033666 : ((4 : ℕ) : ℤ) = 4 := rfl
  rcases h4 with h4 | h4 <;> rw [w033666, h4] <;> simp

private lemma w975421 {M N : Matrix (Fin g) (Fin g) ℤ} (hM : ∀ i j, (2 : ℤ) ∣ M i j)
    (hN : ∀ i j, (2 : ℤ) ∣ N i j) (i j : Fin g) : (4 : ℤ) ∣ (M * N) i j := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => by
    have := mul_dvd_mul (hM i k) (hN k j)
    norm_num at this
    exact this

private lemma w928354 {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : w823174 2 γ) (hδ : w823174 2 δ) :
    w058463 (γ * δ) = w058463 γ * w058463 δ := by
  have hC : ∀ i j, (2 : ℤ) ∣ γ.toBlocks₂₁ i j := fun i j => by
    simpa [toBlocks₂₁, one_apply] using hγ (Sum.inr i) (Sum.inl j)
  have hB : ∀ i j, (2 : ℤ) ∣ δ.toBlocks₁₂ i j := fun i j => by
    simpa [toBlocks₁₂, one_apply] using hδ (Sum.inl i) (Sum.inr j)
  have w579418 : (γ.toBlocks₂₁ * δ.toBlocks₁₂).map (Int.cast : ℤ → ZMod 4) = 0 := by
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast w975421 hC hB i j)
  have hmul : ∀ M N : Matrix (Fin g) (Fin g) ℤ,
      (M * N).map (Int.cast : ℤ → ZMod 4) =
        M.map (Int.cast : ℤ → ZMod 4) * N.map (Int.cast : ℤ → ZMod 4) := fun M N => by
    simpa using Matrix.map_mul (f := Int.castRingHom (ZMod 4)) (L := M) (M := N)
  have w557112 : ∀ M : Matrix (Fin g) (Fin g) ℤ,
      ((M.det : ℤ) : ZMod 4) = (M.map (Int.cast : ℤ → ZMod 4)).det := fun M => by
    simpa using RingHom.map_det (Int.castRingHom (ZMod 4)) M
  have key : (((γ * δ).toBlocks₂₂.det : ℤ) : ZMod 4) =
      ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) * ((δ.toBlocks₂₂.det : ℤ) : ZMod 4) := by
    rw [w557112, w557112, w557112, w898573, Matrix.map_add _ Int.cast_add, w579418, zero_add, hmul, det_mul]
  rw [w409356, w409356, w409356, key,
    w864894 (w843932 hγ) (w843932 hδ)]

private lemma w026275 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : w823174 4 γ) : w058463 γ = 1 := by
  rw [w409356, w004838 (w218427 h)]
  simp [w114773]

private lemma w527888 {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hnm : n ∣ m) (h : w823174 m γ) : w823174 n γ := fun i j =>
  dvd_trans (Int.natCast_dvd_natCast.2 hnm) (h i j)

private lemma w931560 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (h : w823174 2 U) : w823174 2 (U⁻¹)ᵀ := by
  rw [w395801] at h ⊢
  have hm := Matrix.map_mul (f := Int.castRingHom (ZMod 2)) (L := U) (M := U⁻¹)
  rw [mul_nonsing_inv _ hU] at hm
  have hm' : (U⁻¹).map (Int.cast : ℤ → ZMod 2) = 1 := by
    have h' : U.map (Int.castRingHom (ZMod 2)) = 1 := by simpa using h
    rw [h', Matrix.one_mul] at hm
    simpa using hm.symm
  rw [Matrix.transpose_map, hm', transpose_one]

private lemma w179101 {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : w387699 δ) : δ ∈ symplecticGroup (Fin g) ℤ ∧ w823174 2 δ := by
  have h1 : w823174 2 (1 : Matrix (Fin g) (Fin g) ℤ) := fun i j => by simp
  have h0 : ∀ i j, (2 : ℤ) ∣ (0 : Matrix (Fin g) (Fin g) ℤ) i j := fun i j => by simp
  have h2 : ∀ (B : Matrix (Fin g) (Fin g) ℤ) i j, (2 : ℤ) ∣ (2 • B) i j := fun B i j => by
    simp [Matrix.smul_apply]
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, hU, w315701, rfl⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp, by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp⟩,
      w448643 h1 (h2 B) h0 h1⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp, by simp⟩,
      w448643 h1 h0 (h2 B) h1⟩
  · have hinv : U * U⁻¹ = 1 := mul_nonsing_inv _ hU
    exact ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
      rw [← transpose_mul, mul_eq_one_comm.1 hinv]; simp⟩,
      w448643 w315701 h0 h0 (w931560 hU w315701)⟩

private lemma w376700 (hT : w349210)
    (hL : w088674) (hU : w625265)
    {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h : w387699 δ) :
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ ∧ ∃ s : ℂ, w201275 δ τ s ∧
      s ^ 2 = w058463 δ * (w105714 δ τ).det := by
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, w557112, w315701, rfl⟩
  · obtain ⟨τ, hτ, s, hs, w573381⟩ := hT g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [w573381, w409356, toBlocks_fromBlocks₂₂, det_one]
    simp [w114773]
  · obtain ⟨τ, hτ, s, hs, w573381⟩ := hL g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [w573381, w409356, toBlocks_fromBlocks₂₂, det_one]
    simp [w114773]
  · obtain ⟨τ, hτ, s, hs, w573381⟩ := hU g U w557112 w315701
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [w573381, w409356, toBlocks_fromBlocks₂₂, det_transpose]
    have hm : U.det * (U⁻¹).det = 1 := by rw [← det_mul, mul_nonsing_inv _ w557112, det_one]
    congr 1
    rcases Int.isUnit_iff.1 w557112 with h1 | h1
    · have : (U⁻¹).det = 1 := by rw [h1] at hm; omega
      rw [this, h1]
      simp [w114773]
    · have : (U⁻¹).det = -1 := by rw [h1] at hm; omega
      have n : (-1 : ZMod 4) ≠ 1 := by decide
      rw [this, h1]
      simp [w114773, n]

private lemma w869520 (g : ℕ) : w137641 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem w914305 : w880745 := by
  intro hC w833363 w319278 hT hL hU g
  have w211388 : ∀ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, w387699 δ →
      ∀ τ, w137641 τ → ∀ s, w201275 δ τ s →
        s ^ 2 = w058463 δ * (w105714 δ τ).det := by
    intro δ hδ τ hτ s hs
    obtain ⟨w217862, h2⟩ := w179101 hδ
    obtain ⟨c, hc⟩ := hC g δ w217862 h2
    obtain ⟨τ₀, w242663, s₀, hs₀, w573381⟩ := w376700 hT hL hU hδ
    have w090100 : (w105714 δ τ₀).det ≠ 0 :=
      (w998996 g δ w217862 τ₀ w242663).1.ne_zero
    have hc0 : c = w058463 δ := by
      have h := hc τ₀ w242663 s₀ hs₀
      rw [w573381] at h
      exact (mul_right_cancel₀ w090100 h).symm
    rw [hc τ hτ s hs, hc0]
  have key : ∀ δ ∈ Submonoid.closure {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ |
      w387699 δ}, δ ∈ symplecticGroup (Fin g) ℤ ∧ w823174 2 δ ∧
        ∀ τ, w137641 τ → ∀ s, w201275 δ τ s →
          s ^ 2 = w058463 δ * (w105714 δ τ).det := by
    intro δ hδ
    induction hδ using Submonoid.closure_induction_left with
    | one =>
      have h1 : w387699 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
        Or.inl ⟨0, Matrix.isSymm_zero, by simp [fromBlocks_one]⟩
      exact ⟨(w179101 h1).1, (w179101 h1).2, w211388 1 h1⟩
    | mul_left x hx y hy ih =>
      obtain ⟨w157530, hy2, w879846⟩ := ih
      obtain ⟨w467515, hx2⟩ := w179101 hx
      have hxy : x * y ∈ symplecticGroup (Fin g) ℤ := mul_mem w467515 w157530
      have hxy2 : w823174 2 (x * y) := w274446 hx2 hy2
      refine ⟨hxy, hxy2, fun τ hτ s hs => ?_⟩
      obtain ⟨w550944, w396329, -⟩ := w998996 g y w157530 τ hτ
      have w003997 : IsUnit (w105714 y τ).det := w550944
      have hyS : w137641 (w004090 y τ) := w396329
      obtain ⟨s₂, -, hs₂⟩ := w497556 w157530 hy2 hτ
      obtain ⟨s₁, -, hs₁⟩ := w497556 w467515 hx2 hyS
      have h12 := w833363 g x y w467515 w157530 τ hτ s₁ s₂ hs₁ hs₂
      obtain ⟨c, hc⟩ := hC g (x * y) hxy hxy2
      have hss : s ^ 2 = (s₁ * s₂) ^ 2 := by rw [hc τ hτ s hs, hc τ hτ _ h12]
      rw [hss, mul_pow, w211388 x hx _ hyS s₁ hs₁, w879846 τ hτ s₂ hs₂, w359380 x y τ w003997,
        det_mul, w928354 hx2 hy2]
      ring
  refine ⟨4, by norm_num, fun γ hγ h4 => ?_⟩
  have h2 : w823174 2 γ := w527888 (by norm_num) h4
  obtain ⟨-, -, hQ⟩ := key γ (w319278 g γ hγ h2)
  have hτ := w869520 g
  obtain ⟨s, -, hs⟩ := w497556 hγ h2 hτ
  refine ⟨_, hτ, s, hs, ?_⟩
  rw [hQ _ hτ s hs, w026275 h4, one_mul]

end w439130.w611278

