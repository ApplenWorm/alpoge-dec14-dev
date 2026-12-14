module
public import P.M60266
public import P.M08298
import P.M44968
import P.M10674
import P.M01722
import P.M17797

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697.w415244

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

private theorem w535111 {w : w883580.w178017} {ι : Type} (l : List ι) (u v : ι → w.A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w903466.w933315 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem w765001 {w : w883580.w178017} {ι : Type} (s : Finset ι) (u v : ι → w.A.M.F) :
    dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  exact w535111 _ _ _

private theorem w483759 {τ a b : ℝ} (hτ : 0 ≤ τ) (hab : a ≤ b) : w001460 τ a ≤ w001460 τ b := by
  unfold w001460
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hab hτ]

theorem w153229 {w : w883580.w178017} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : v617641)
    (T : Γ → Φ × Fin (m + 1) → ℤ) {S : ℝ} (hS : Real.log (Fintype.card Γ) ≤ S) :
    v477383.v974137 (v211162 (w := w) m v T) S (2 * m) 0 := by
  intro X X' hX hX' τ h0 h1 hτ
  show dist (w381257 (Finset.range m) fun i => w851296 w.A.tow058570 fun o => w694338 v i (T (X o)))
    (w381257 (Finset.range m) fun i => w851296 w.A.tow058570 fun o => w694338 v i (T (X' o))) ≤ 0 + 2 * m * w001460 τ S
  have hN : ∀ (i : ℕ) (Z : w131897 → Γ), (Set.range fun o => w694338 v i (T (Z o))).ncard ≤ Fintype.card Γ := by
    intro i Z
    have hsub : (Set.range fun o => w694338 v i (T (Z o))) ⊆ (fun g => w694338 v i (T g)) '' Set.univ := by
      rintro _ ⟨o, rfl⟩
      exact ⟨Z o, Set.mem_univ _, rfl⟩
    calc _ ≤ ((fun g => w694338 v i (T g)) '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set Γ).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card Γ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hb : ∀ i, dist (w851296 w.A.tow058570 fun o => w694338 v i (T (X o)))
      (w851296 w.A.tow058570 fun o => w694338 v i (T (X' o))) ≤ 2 * w001460 τ S := by
    intro i
    have hp : (v780494 fun o => w694338 v i (T (X o)) ≠ w694338 v i (T (X' o))) ≤ τ := by
      refine le_trans (v724198.w344807 fun o ho => ?_) hτ
      intro hc
      exact ho (by rw [hc])
    have b := w301022 w.A.tow058570 (Loc.comp hX.1 fun g => w694338 v i (T g))
      (Loc.comp hX'.1 fun g => w694338 v i (T g)) (hN i X) (hN i X') h0 h1 hp
    exact b.trans (mul_le_mul_of_nonneg_left (w483759 h0 hS) (by norm_num))
  refine (w765001 _ _ _).trans ?_
  calc ∑ i ∈ Finset.range m, dist (w851296 w.A.tow058570 fun o => w694338 v i (T (X o)))
        (w851296 w.A.tow058570 fun o => w694338 v i (T (X' o))) ≤ ∑ _i ∈ Finset.range m, 2 * w001460 τ S :=
        Finset.sum_le_sum fun i _ => hb i
    _ = 0 + 2 * m * w001460 τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end w920300.v193216.w058697.w415244
