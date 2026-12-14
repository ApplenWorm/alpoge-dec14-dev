module

public import P.M74183

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace w357961.w080701

variable {Γ Δ Θ : Type}

namespace w063112

theorem w387598 {Z : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603))
    (P : Γ → Prop) : v780494 (fun ω => P (Z ω)) = w932335.v780494 fun x : w934409 I => P (Z (v973109 I x)) :=
  w432888 fun _ _ hxy ↦ by simp only [h hxy]

theorem w507745 {Z : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603)) :
    H Z = w932335.H fun x : w934409 I => Z (v973109 I x) := by
  classical
  unfold H w932335.H
  rw [finsum_congr fun c ↦ congrArg Real.negMulLog (w387598 h (· = c))]
  exact finsum_eq_sum_of_support_subset _ fun _ hc ↦ by_contra fun _ ↦ hc (by simp_all [w932335.v780494])

theorem w291746 {Z : w131897 → Γ} {Z' : w131897 → Δ} {S : Set v642603} (h : DependsOn Z S)
    (h' : DependsOn Z' S) : DependsOn (v908891 Z Z') S :=
  fun _ _ hxy ↦ Prod.ext (h hxy) (h' hxy)

end w063112

open w063112

theorem w648867 {Z : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603)) :
    H Z = w536605 I (Setoid.ker Z) := by
  rw [w507745 h, w035656]
  exact w932335.w684151 fun _ _ ↦ Quotient.eq

theorem w763856 (Z : w131897 → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ ↦ Real.negMulLog_nonneg (w814336 _) (w019106 _)

theorem w369767.H [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨⟨I, hI⟩, hu⟩ := h
  rw [w507745 hI]
  exact w932335.w293663 fun a ↦ (w387598 hI (· = a)).symm.trans (hu a)

theorem w899499 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : w704569 Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [w507745 hI, w507745 fun x y hxy ↦ h' x y (hI hxy)]
  exact w932335.w415776 fun _ _ hxy ↦ h' _ _ hxy

private theorem w188533 {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : Loc Z) (hZ' : Loc Z') :
    ∃ K : Finset v642603, DependsOn Z (K : Set v642603) ∧ DependsOn Z' (K : Set v642603) :=
  let ⟨I, hI⟩ := w512847; let ⟨J, w513829⟩ := hZ'
  ⟨I ∪ J, hI.mono (by simp), w513829.mono (by simp)⟩

theorem w011795 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') :
    H (v908891 Z Z') ≤ H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := w188533 h h'
  rw [w507745 (w291746 hK hK'), w507745 hK, w507745 hK']
  exact w932335.w011795 _ _

theorem Indep.H {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') : H (v908891 Z Z') = H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := w188533 h.1 h.2.1
  have hP := w291746 hK hK'
  rw [w507745 hP, w507745 hK, w507745 hK']
  refine w932335.w716159 fun a b => ?_
  rw [← w387598 hK (· = a), ← w387598 hK' (· = b), ← h.2.2 a b]
  exact (w387598 hP fun p => p.1 = a ∧ p.2 = b).symm

theorem w956931 {Z Z' : w131897 → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) : H (v908891 Z Z') - H Z' ≤
      Real.binEntropy (v780494 fun ω => Z ω ≠ Z' ω) + (v780494 fun ω => Z ω ≠ Z' ω) * Real.log N := by
  classical
  obtain ⟨K, hK, hK'⟩ := w188533 h h'
  set s : Finset Γ := Finset.univ.image fun x => Z (v973109 K x)
  have hR : Set.range (fun x => Z (v973109 K x)) = Set.range Z :=
    (Set.range_subset_iff.2 fun x => Set.mem_range_self _).antisymm
      (Set.range_subset_iff.2 fun ω => ⟨w886509 K ω, w977548 hK ω⟩)
  have hcard : s.card ≤ N := by
    rwa [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, hR]
  have w463900 : Real.log s.card ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · simp [h, Real.log_natCast_nonneg]
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcard)
  have hF := w932335.w376791 (fun x => Z (v973109 K x)) (fun x => Z' (v973109 K x)) id s
    fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hP := w291746 hK hK'
  simp only [w932335.w589353, id] at hF
  rw [w507745 hP, w507745 hK', w387598 hP fun p => p.1 ≠ p.2]
  linarith [mul_le_mul_of_nonneg_left w463900
    (w932335.w814336 fun x => Z (v973109 K x) ≠ Z' (v973109 K x))]

theorem w304879 [Fintype Γ] {Z : w131897 → Γ} (h : Loc Z) (c₀ : Γ) :
    H Z ≤ Real.binEntropy (v780494 fun ω => Z ω ≠ c₀) +
      (v780494 fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨K, hK⟩ := h
  have hF := w932335.w176568 (fun x => Z (v973109 K x)) (fun _ => ()) fun _ => c₀
  have h0 := w932335.w340130 fun _ : w934409 K => ()
  simp [w932335.w589353] at hF h0
  rw [w507745 hK, w387598 hK fun c => c ≠ c₀]
  linarith [w932335.w415776 (Y := fun x => Z (v973109 K x)) (Z := fun x => (Z (v973109 K x), ()))
    fun _ _ => congrArg Prod.fst]

end w357961.w080701
