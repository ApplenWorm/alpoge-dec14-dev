import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section

namespace w810138.w231670

open Matrix Complex MvPolynomial

variable {g : ℕ}

private def w297442 (g M : ℕ) : ℕ := 8 * M ^ 2 * (Fintype.card (w529675 g M)).factorial

private theorem w173909 {M : ℕ} (hM : 0 < M) : 0 < w297442 g M := by
  unfold w297442; have := Nat.factorial_pos (Fintype.card (w529675 g M)); positivity

private theorem w306432 (g M : ℕ) : Even (w297442 g M) :=
  ⟨4 * M ^ 2 * (Fintype.card (w529675 g M)).factorial, by unfold w297442; ring⟩

private theorem w963817 (hL2 : v972529) (γ δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (γ * δ).1 τ = v089970 γ.1 (v089970 δ.1 τ) := by
  obtain ⟨hact, w217862, -, hQ⟩ := hL2 g
  have hmul : v886128 (γ * δ).1 = v886128 γ.1 * v886128 δ.1 := by
    ext i j; simp [v886128, Matrix.mul_apply]
  rw [hact, hact, hact, hmul, ((hQ _ (w217862 δ).1).2 τ hτ).2.2 _ (w217862 γ).1]

private theorem w893910 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 γ.1 τ ∈ w499241 g := by
  obtain ⟨hact, w217862, -, hQ⟩ := hL2 g
  rw [hact]; exact ((hQ _ (w217862 γ).1).2 τ hτ).1

private theorem w680580 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 (-γ.1) τ = v089970 γ.1 τ := by
  obtain ⟨hact, w217862, h1, hQ⟩ := hL2 g
  have hneg : v886128 (-γ.1) = -1 * v886128 γ.1 := by ext i j; simp [v886128]
  have hm1 : (-1 : v460876 g ℚ) ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.neg_mem (one_mem _)
  rw [hact, hact, hneg, ((hQ _ (w217862 γ).1).2 τ hτ).2.2 _ hm1, (h1 _).2]

private theorem v807688 (γ : v460876 g ℤ) (τ : w300491 g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

private theorem w889819 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}
    (hB : Base g M c 𝒯) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) (w713276 : w814753 M τ ≠ 0) {s : ℂ}
    (hs : w814753 M (v089970 γ.1 τ) = s • w814753 M τ) :
    s ^ (2 * w297442 g M) = (den γ.1 τ).det ^ w297442 g M := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  obtain ⟨t, ht, hπ⟩ := h τ hτ
  have hrel : ∀ i, s * w814753 M τ (π i) = t * ζ i * w814753 M τ i := fun i => by
    rw [← hπ i, hs, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, w814753 M τ i ≠ 0 := by
    by_contra! h0; exact w713276 (funext h0)
  have w453135 : ∀ m : ℕ, s ^ m * w814753 M τ ((π ^ m) i) =
      t ^ m * (∏ j ∈ Finset.range m, ζ ((π ^ j) i)) * w814753 M τ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' π, Equiv.Perm.mul_apply, Finset.prod_range_succ]
      linear_combination s ^ m * hrel ((π ^ m) i) + t * ζ ((π ^ m) i) * ih
  have hper : (π ^ (Fintype.card (w529675 g M)).factorial) i = i := by
    rw [← Fintype.card_perm, pow_card_eq_one, Equiv.Perm.one_apply]
  have w512847 : (∏ j ∈ Finset.range (Fintype.card (w529675 g M)).factorial, ζ ((π ^ j) i)) ^ (8 * M ^ 2) = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ => hζ _
  have hsn := w453135 (Fintype.card (w529675 g M)).factorial
  rw [hper] at hsn
  have hsn' := mul_right_cancel₀ hi hsn
  rw [show w297442 g M = 8 * M ^ 2 * (Fintype.card (w529675 g M)).factorial from rfl]
  generalize (Fintype.card (w529675 g M)).factorial = n at hsn' w512847 ⊢
  generalize (∏ j ∈ Finset.range n, ζ ((π ^ j) i)) = Z at hsn' w512847
  calc s ^ (2 * (8 * M ^ 2 * n)) = (s ^ n) ^ (16 * M ^ 2) := by ring
    _ = (t ^ (16 * M ^ 2)) ^ n * (Z ^ (8 * M ^ 2)) ^ 2 := by rw [hsn']; ring
    _ = _ := by rw [ht, w512847]; ring

private theorem w732297 (hL2 : v972529) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hB : Base g M c 𝒯)
    {Γ : Subgroup (w467740 g)} {k : ℕ} {f : w300491 g → ℂ} (hΓ : Over Γ M) (hf : w232148 Γ k f)
    {γ : w467740 g} (hγ : γ ∈ w006465 g M) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    f (v089970 γ.1 τ) = (den γ.1 τ).det ^ k * f τ ∨ f (v089970 γ.1 τ) = -((den γ.1 τ).det ^ k * f τ) := by
  have hM : ((M : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (Dvd.intro_left 2 rfl)
  rcases hB.w602365 γ hγ with h | h
  · exact .inl (hf.inv γ (hΓ γ fun i j => hM.trans (h i j)) τ hτ)
  · let γ' : w467740 g := ⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩
    have hγ' : γ' ∈ Γ := hΓ γ' fun i j => by
      have hij : (γ'.1 - 1) i j = -((γ.1 - -1) i j) := by simp [γ']; ring
      rw [hij, dvd_neg]; exact hM.trans (h i j)
    have hinv := hf.inv γ' hγ' τ hτ
    simp only [γ', w680580 hL2 γ hτ, v807688, det_neg, mul_pow, ← pow_mul] at hinv
    rcases neg_one_pow_eq_or ℂ (Fintype.card (Fin g) * k) with h1 | h1 <;> rw [h1] at hinv
    · exact .inl (by rw [hinv]; ring)
    · exact .inr (by rw [hinv]; ring)

private theorem w195972 {c : ℝ} (hc : 0 < c) {τ : w300491 g} (hτ : v354052 c τ) :
    (τ.map im - (c ^ 2) • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun m => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [Matrix.one_apply, hτ.1.1.apply i j, eq_comm]
  · have h4 := hτ.2.2.2.1 m
    have hle : c ^ 2 * (m ⬝ᵥ m) ≤ c * ∑ i, (τ i i).im * m i ^ 2 := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hτ.2.1 i)) (sq_nonneg (m i))) hc.le]
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
    linarith

private theorem w866552 (hL2 : v972529) (w115471 : w526792) (hA2 : v011509) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))}
    (hl : w816164 g M 𝒯) {Γ : Subgroup (w467740 g)} {k : ℕ} {f : w300491 g → ℂ} (hΓ : Over Γ M) (hf : w232148 Γ k f) :
    ∃ C : ℝ, ∀ τ ∈ w499241 g, ‖f τ‖ ≤ C * ‖w814753 M τ‖ ^ (2 * k) := by
  obtain ⟨-, -, hfin, -, -, -, hnorm, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, hc', hcc, -, w418967, -, hB⟩ := hl
  obtain ⟨_C, δ, hδ, w554030⟩ := hB.decay
  have hc : 0 < c := hc'.trans_le hcc
  have : Fintype (w467740 g ⧸ w006465 g M) := Fintype.ofFinite _
  choose C hC using fun q : w467740 g ⧸ w006465 g M => hf.bdd (q.out)⁻¹ (c ^ 2) (by positivity)
  refine ⟨(∑ q, |C q|) / δ ^ (2 * k), fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := w418967 τ hτ
  have hh : ((QuotientGroup.mk γ : w467740 g ⧸ w006465 g M).out)⁻¹ * γ ∈ w006465 g M :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hρ : v089970 γ.1 τ ∈ w499241 g := hγ.1
  have hX := w963817 hL2 ((QuotientGroup.mk γ : w467740 g ⧸ w006465 g M).out)⁻¹ γ hτ
  have h1 : ‖f (v089970 (((QuotientGroup.mk γ : w467740 g ⧸ w006465 g M).out)⁻¹ * γ).1 τ)‖ =
      ‖(den (((QuotientGroup.mk γ : w467740 g ⧸ w006465 g M).out)⁻¹ * γ).1 τ).det‖ ^ k * ‖f τ‖ := by
    rcases w732297 hL2 hB hΓ hf hh hτ with h | h <;> rw [h] <;> simp [norm_pow]
  have h2 := hC (QuotientGroup.mk γ) _ hρ (w195972 hc hγ)
  have h3 := hnorm (((QuotientGroup.mk γ : w467740 g ⧸ w006465 g M).out)⁻¹ * γ) τ hτ
  have h4 := hnorm ((QuotientGroup.mk γ : w467740 g ⧸ w006465 g M).out)⁻¹ _ hρ
  rw [hX] at h1 h3
  obtain ⟨i, hi⟩ := (w554030 _ ((w115471 g).2.1 c c' _ hc' hcc hγ)).1
  have h5 : δ ≤ ‖w814753 M (v089970 γ.1 τ)‖ := hi.trans (norm_le_pi_norm _ i)
  have hD : 0 < ‖(den (((QuotientGroup.mk γ : w467740 g ⧸ w006465 g M).out)⁻¹ * γ).1 τ).det‖ :=
    norm_pos_iff.2 ((((hL2 g).2.1 _).2 τ hτ).1)
  have w084730 : C (QuotientGroup.mk γ) ≤ ∑ q, |C q| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) (Finset.mem_univ _))
  generalize ‖(den (((QuotientGroup.mk γ : w467740 g ⧸ w006465 g M).out)⁻¹ * γ).1 τ).det‖ = D at h1 h3 hD
  have w076856 := norm_nonneg (den ((QuotientGroup.mk γ : w467740 g ⧸ w006465 g M).out)⁻¹.1 (v089970 γ.1 τ)).det
  generalize ‖(den ((QuotientGroup.mk γ : w467740 g ⧸ w006465 g M).out)⁻¹.1 (v089970 γ.1 τ)).det‖ = E at h2 h4 w076856
  have hE : E * δ ^ 2 ≤ D * ‖w814753 M τ‖ ^ 2 := by
    rw [← h3, h4]; gcongr
  have key : D ^ k * (‖f τ‖ * δ ^ (2 * k)) ≤ D ^ k * ((∑ q, |C q|) * ‖w814753 M τ‖ ^ (2 * k)) := by
    calc D ^ k * (‖f τ‖ * δ ^ (2 * k)) = ‖f (v089970 ((QuotientGroup.mk γ : w467740 g ⧸ w006465 g M).out)⁻¹.1
          (v089970 γ.1 τ))‖ * δ ^ (2 * k) := by rw [h1]; ring
      _ ≤ (∑ q, |C q|) * E ^ k * δ ^ (2 * k) := by
          gcongr; exact h2.trans (by gcongr)
      _ = (∑ q, |C q|) * (E * δ ^ 2) ^ k := by ring
      _ ≤ (∑ q, |C q|) * (D * ‖w814753 M τ‖ ^ 2) ^ k := by
          gcongr
      _ = D ^ k * ((∑ q, |C q|) * ‖w814753 M τ‖ ^ (2 * k)) := by ring
  have w415429 := le_of_mul_le_mul_left key (pow_pos hD k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ _)]
  exact w415429

private theorem w306032 (w340744 : w784697) (M : ℕ) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ τ ∈ w499241 g, (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖w814753 M τ‖ ≤ B := by
  choose C hC using fun i : w529675 g M => w340744 g (fun j => ((i j : ℕ) : ℚ) / M) c hc
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun τ hτ hpos =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_⟩
  exact (hC i τ hτ hpos).trans
    ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))

private theorem w079611 (hL2 : v972529) (w115471 : w526792) (hA2 : v011509) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))}
    (hl : w816164 g M 𝒯) {Γ : Subgroup (w467740 g)} {k : ℕ} {f : w300491 g → ℂ} (hΓ : Over Γ M) (hf : w232148 Γ k f) :
    w429824 M (2 * w297442 g M * k) fun τ => f τ ^ w297442 g M := by
  obtain ⟨C, hC⟩ := w866552 hL2 w115471 hA2 hl hΓ hf
  obtain ⟨-, -, -, w868546, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hf.holo.pow _, fun τ hτ τ' hτ' s hs => ?_, ⟨|C| ^ w297442 g M, fun τ hτ => ?_⟩⟩
  · have hs0 : s ≠ 0 := by
      rintro rfl; exact w868546 τ' hτ' (by rw [hs, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, hs0, hs⟩
    have w036682 := w889819 hB γ hτ (w868546 τ hτ) hs
    show f (v089970 γ.1 τ) ^ w297442 g M = s ^ (2 * w297442 g M * k) * f τ ^ w297442 g M
    rw [pow_mul s (2 * _) k, w036682]
    rcases w732297 hL2 hB hΓ hf hγ hτ with h | h <;> rw [h]
    · ring
    · rw [(w306432 g M).neg_pow]; ring
  · calc ‖f τ ^ w297442 g M‖ = ‖f τ‖ ^ w297442 g M := norm_pow _ _
      _ ≤ (|C| * ‖w814753 M τ‖ ^ (2 * k)) ^ w297442 g M :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC τ hτ).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _
      _ = |C| ^ w297442 g M * ‖w814753 M τ‖ ^ (2 * w297442 g M * k) := by ring

private theorem w329805 (hL2 : v972529) (hA2 : v011509) (w340744 : w784697) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))}
    (hl : w816164 g M 𝒯) (k : ℕ) (P : MvPolynomial (w529675 g M) ℂ) (hP : P.IsHomogeneous k) :
    w232148 (w006465 g M) (w297442 g M * k) fun τ => eval (w814753 M τ) P ^ (2 * w297442 g M) := by
  obtain ⟨hstab, -, -, w868546, -, -, hnorm, w365541⟩ := hA2 g M 𝒯 hl
  have hu := w365541 k P hP
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hu.w499379.pow _, fun γ hγ τ hτ => ?_, fun γ c hc => ?_⟩
  · obtain ⟨s, -, hs⟩ := (hstab γ).1 hγ τ hτ
    have w036682 := w889819 hB γ hτ (w868546 τ hτ) hs
    have hinv := hu.inv τ hτ (v089970 γ.1 τ) (w893910 hL2 γ hτ) s hs
    show eval (w814753 M (v089970 γ.1 τ)) P ^ (2 * w297442 g M) =
      (den γ.1 τ).det ^ (w297442 g M * k) * eval (w814753 M τ) P ^ (2 * w297442 g M)
    rw [hinv, mul_pow, ← pow_mul, mul_comm k, pow_mul, w036682]; ring
  · obtain ⟨C₀, hC₀⟩ := hu.bdd
    obtain ⟨B, hB0, w259668⟩ := w306032 w340744 M hc
    refine ⟨|C₀| ^ (2 * w297442 g M) * B ^ (2 * w297442 g M * k), fun τ hτ hpos => ?_⟩
    have hX := w893910 hL2 γ hτ
    calc ‖eval (w814753 M (v089970 γ.1 τ)) P ^ (2 * w297442 g M)‖
        = ‖eval (w814753 M (v089970 γ.1 τ)) P‖ ^ (2 * w297442 g M) := norm_pow _ _
      _ ≤ (|C₀| * ‖w814753 M (v089970 γ.1 τ)‖ ^ k) ^ (2 * w297442 g M) :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC₀ _ hX).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))) _
      _ = |C₀| ^ (2 * w297442 g M) * (‖w814753 M (v089970 γ.1 τ)‖ ^ 2) ^ (w297442 g M * k) := by ring
      _ = |C₀| ^ (2 * w297442 g M) * (‖(den γ.1 τ).det‖ * ‖w814753 M τ‖ ^ 2) ^ (w297442 g M * k) := by
          rw [hnorm γ τ hτ]
      _ ≤ |C₀| ^ (2 * w297442 g M) * (‖(den γ.1 τ).det‖ * B ^ 2) ^ (w297442 g M * k) := by
          gcongr; exact w259668 τ hτ hpos
      _ = |C₀| ^ (2 * w297442 g M) * B ^ (2 * w297442 g M * k) * ‖(den γ.1 τ).det‖ ^ (w297442 g M * k) := by
          ring

end w810138.w231670

open w810138.w231670 in
theorem w810138.w231670.w475386 : w810138.v972529 → w810138.w526792 → w810138.v011509 → w810138.w784697 → w810138.w468293 := by
  intro hL2 w115471 hA2 w340744 g M 𝒯 hl
  exact ⟨w297442 g M, w173909 hl.1, fun Γ k f hΓ hf => w079611 hL2 w115471 hA2 hl hΓ hf,
    fun k P hP => w329805 hL2 hA2 w340744 hl k P hP⟩
