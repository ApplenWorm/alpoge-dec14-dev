module

public import P.M15530

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace w606751.w153885

open Matrix

theorem v413367 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ w647341 : Matrix (Fin g) (Fin g) ℤ, IsUnit w647341.det ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → w654764 w647341 Y ≤ w654764 U Y := by
  obtain ⟨l, hl, w800715⟩ := w222929 hY
  set m0 := min l 1 with hm0
  have w371987 : 0 < m0 := lt_min hl one_pos
  have w212851 : m0 ≤ 1 := min_le_right _ _
  have w908272 : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ i, m0 ≤ congr U Y i i := by
    intro U hU i
    rw [v914555]
    have h1 := w012895 hU i
    have h2 := w800715 (v345744 U i)
    have h3 : m0 ≤ l := min_le_left _ _
    nlinarith
  set L := m0 ^ g with hL
  have w445726 : 0 < L := pow_pos w371987 g
  have key : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ j, congr U Y j j * L ≤ w654764 U Y := by
    intro U hU j
    rw [w654764, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply mul_le_mul_of_nonneg_left _ (v926202 hY hU j).le
    calc L = m0 ^ g := rfl
      _ ≤ m0 ^ (Finset.univ.erase j).card := by
        apply pow_le_pow_of_le_one w371987.le w212851
        calc (Finset.univ.erase j).card ≤ Finset.univ.card := Finset.card_erase_le
          _ = g := by simp
      _ = ∏ _i ∈ Finset.univ.erase j, m0 := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ Finset.univ.erase j, congr U Y i i :=
        Finset.prod_le_prod₀ (fun _ _ => w371987.le) (fun i _ => w908272 U hU i)
  set K : ℤ := ⌈w654764 1 Y / L / l⌉ with hK
  have bound : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → w654764 U Y ≤ w654764 1 Y →
      ∀ k j, U k j ∈ Set.Icc (-K) K := by
    intro U hU hP k j
    have h1 : congr U Y j j ≤ w654764 1 Y / L := by
      rw [le_div_iff₀ w445726]; exact (key U hU j).trans hP
    have h2 : v345744 U j ⬝ᵥ v345744 U j ≤ w654764 1 Y / L / l := by
      rw [le_div_iff₀ hl]
      have := w800715 (v345744 U j)
      rw [v914555] at h1
      linarith
    have h3 : |(U k j : ℝ)| ≤ (K : ℝ) := by
      have a := w267687 (U k j)
      have b := w883938 U j k
      have c := Int.le_ceil (w654764 1 Y / L / l)
      simp only [v345744] at b
      linarith
    have h4 : |U k j| ≤ K := by
      rw [← Int.cast_abs] at h3; exact_mod_cast h3
    exact abs_le.mp h4
  let S : Set (Matrix (Fin g) (Fin g) ℤ) := {U | IsUnit U.det ∧ w654764 U Y ≤ w654764 1 Y}
  have hfin : S.Finite := by
    have w046396 : (Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Set.Icc (-K) K).Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine w046396.subset ?_
    intro U hU
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro k j
    exact bound U hU.1 hU.2 k j
  have w828293 : (1 : Matrix (Fin g) (Fin g) ℤ) ∈ S := ⟨by simp, le_rfl⟩
  obtain ⟨w647341, w416294, w159613⟩ := Set.exists_min_image S (fun U => w654764 U Y) hfin ⟨1, w828293⟩
  refine ⟨w647341, w416294.1, fun U hU => ?_⟩
  by_cases h : w654764 U Y ≤ w654764 1 Y
  · exact w159613 U ⟨hU, h⟩
  · exact (w159613 1 w828293).trans (le_of_not_ge h)

theorem w707591 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (w159613 : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → w654764 U Y ≤ w654764 V Y)
    (i j : Fin g) (hij : i ≠ j) : 2 * |congr U Y i j| ≤ congr U Y i i := by
  have step : ∀ s : ℤ, s ^ 2 = 1 → 0 ≤ 2 * (s : ℝ) * congr U Y i j + congr U Y i i := by
    intro s hs
    have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
    set V := updateCol U j (fun k => U k j + s • U k i) with w885043
    have hV : IsUnit V.det := by
      rw [w885043, det_updateCol_add_smul_self U hij.symm s]; exact hU
    have w883680 : ∀ k, k ≠ j → v345744 V k = v345744 U k := by
      intro k hk; ext m; simp [w885043, v345744, updateCol_apply, hk]
    have w891174 : v345744 V j = v345744 U j + (s : ℝ) • v345744 U i := by
      ext m; simp [w885043, v345744, updateCol_apply]
    have hdiag : ∀ k, k ≠ j → congr V Y k k = congr U Y k k := by
      intro k hk; rw [v914555, v914555, w883680 k hk]
    have w610183 : congr V Y j j =
        congr U Y j j + 2 * (s : ℝ) * congr U Y i j + (s : ℝ) ^ 2 * congr U Y i i := by
      rw [v914555, v914555, v914555, v914555, w891174]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [w703975 hY.1 (v345744 U j) (v345744 U i)]
      ring
    have hP := w159613 V hV
    rw [w654764, w654764, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hP
    have w220781 : ∏ k ∈ Finset.univ.erase j, congr V Y k k = ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_congr rfl fun k hk => hdiag k (Finset.ne_of_mem_erase hk)
    rw [w220781] at hP
    have hpos : 0 < ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_pos fun k _ => v926202 hY hU k
    have h1 := le_of_mul_le_mul_right hP hpos
    rw [w610183, hs'] at h1
    linarith
  have a := step 1 (by norm_num)
  have b := step (-1) (by norm_num)
  push_cast at a b
  rcases abs_cases (congr U Y i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem w171348 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) (i j : Fin g) :
    congr (U.submatrix id σ) Y i j = congr U Y (σ i) (σ j) := by
  rw [v914555, v914555]
  rfl

theorem w657863 {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (σ : Equiv.Perm (Fin g)) : IsUnit (U.submatrix id σ).det := by
  rw [det_permute']
  exact (Units.isUnit _).map (Int.castRingHom ℤ) |>.mul hU

theorem w647509 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) : w654764 (U.submatrix id σ) Y = w654764 U Y := by
  simp only [w654764, w171348]
  exact Equiv.prod_comp σ (fun i => congr U Y i i)

end w606751.w153885
