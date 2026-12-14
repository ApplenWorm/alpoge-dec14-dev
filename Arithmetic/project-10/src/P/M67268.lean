module

public import P.M74183

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961.w080701
variable {Γ Δ Θ : Type}

namespace w063112
theorem w387598 {Z : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603)) (P : Γ → Prop) :
    v780494 (fun ω => P (Z ω)) = w932335.v780494 fun x : w934409 I => P (Z (v973109 I x)) :=
  w432888 (w366782 h (w733382 Z P))

theorem w507745 {Z : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603)) :
    H Z = w932335.H fun x : w934409 I => Z (v973109 I x) := by
  classical
  rw [H, w932335.H, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun x : w934409 I => Z (v973109 I x))]
  · exact Finset.sum_congr (by congr) fun c _ => congrArg _ (w387598 h (· = c))
  · intro c hc
    by_contra hc'
    refine hc ((congrArg _ (w030168 fun ω e => hc' ?_)).trans Real.negMulLog_zero)
    exact Finset.mem_image.2 ⟨w886509 I ω, Finset.mem_univ _, (w977548 h ω).trans e⟩

theorem w291746 {Z : w131897 → Γ} {Z' : w131897 → Δ} {S : Set v642603} (h : DependsOn Z S) (h' : DependsOn Z' S) :
    DependsOn (v908891 Z Z') S := fun _ _ e => Prod.ext (h e) (h' e)
end w063112

theorem w648867 {Z : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603)) : H Z = w536605 I (Setoid.ker Z) := by
  rw [w063112.w507745 h, w035656]
  exact w932335.w684151 fun _ _ => Quotient.eq
theorem w763856 (Z : w131897 → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ => Real.negMulLog_nonneg (w063112.w814336 _) (w063112.w019106 _)
theorem w369767.H [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h.1
  rw [w063112.w507745 hI]
  exact w932335.w293663 fun c => (w063112.w387598 hI (· = c)).symm.trans (h.2 c)
theorem w899499 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : w704569 Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [w063112.w507745 hI, w063112.w507745 (w063112.w366782 hI h')]
  exact w932335.w415776 fun _ _ => h' _ _
theorem w011795 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') : H (v908891 Z Z') ≤ H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := w063112.w334028 h h'
  rw [w063112.w507745 hI, w063112.w507745 hI', w063112.w507745 (w063112.w291746 hI hI')]
  exact w932335.w011795 _ _
theorem Indep.H {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') : H (v908891 Z Z') = H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := w063112.w334028 h.1 h.2.1
  rw [w063112.w507745 hI, w063112.w507745 hI', w063112.w507745 (w063112.w291746 hI hI')]
  refine w932335.w716159 fun a b => ?_
  rw [← w063112.w387598 hI (· = a), ← w063112.w387598 hI' (· = b), ← h.2.2]
  exact (w063112.w387598 (w063112.w291746 hI hI') fun x => x.1 = a ∧ x.2 = b).symm
theorem w956931 {Z Z' : w131897 → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (v908891 Z Z') - H Z' ≤ Real.binEntropy (v780494 fun ω => Z ω ≠ Z' ω) + (v780494 fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := w063112.w334028 h h'
  have w176568 := w932335.w376791 (fun x : w063112.w934409 I => Z (v973109 I x)) (fun x => Z' (v973109 I x)) id h.v328050.toFinset
    fun x => by simp
  have log : Real.log h.v328050.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.v328050 ▸ hN))
  rw [w063112.w507745 hI', w063112.w507745 (w063112.w291746 hI hI'),
    w063112.w387598 (w063112.w291746 hI hI') fun x => x.1 ≠ x.2]
  exact w176568.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (w932335.w814336 _)))
theorem w304879 [Fintype Γ] {Z : w131897 → Γ} (h : Loc Z) (c₀ : Γ) : H Z ≤ Real.binEntropy (v780494 fun ω => Z ω ≠ c₀) +
    (v780494 fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  have w176568 := w932335.w176568 (fun x : w063112.w934409 I => Z (v973109 I x)) (fun _ => ()) fun _ => c₀
  have unit : w932335.H (fun _ : w063112.w934409 I => ()) ≤ 0 := by simpa using w932335.w340130 fun _ : w063112.w934409 I => ()
  have mono : w932335.H (fun x : w063112.w934409 I => Z (v973109 I x)) ≤ w932335.H fun x : w063112.w934409 I => (Z (v973109 I x), ()) :=
    w932335.w415776 fun _ _ => congrArg Prod.fst
  rw [w063112.w507745 hI, w063112.w387598 hI (· ≠ c₀)]
  rw [w932335.w589353] at w176568
  linarith

end w357961.w080701
