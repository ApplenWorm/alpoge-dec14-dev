module

public import P.M93831
public import P.M85243
public import P.M59674
public import P.M57587
public import P.M08298
import P.M14974
import P.M42762
import P.M23301
import P.M70864
import P.M47067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w493791

open w883580 w357961 w357961.w080701 w903466 w920300

variable {w : w178017} {sc : w816080} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' w856897 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]

theorem w307334 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → w551197 w sc (q' α) (a α))
    (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
    (X' : ∀ k : σ × Fin N, w131897 → ZMod (q' k.1)) (hU : w369767 (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (ρ : ℝ≥0) {δ : ℝ} (w522544 : 0 ≤ δ)
    (hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (w606825 ch X₁ E X' k) ⊞₂ ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k))) ^ 2 ≤ δ) :
    dist (w.w300709 N J (w606825 ch X₁ E X') ⊞₂ ρ • w.w091211 ch X₁ E)
        ((w381257 Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.w091211 ch X₁ E) ^ 2 ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
  obtain ⟨w406998, w922893⟩ := w834876.mp hU
  have w534626 : ∀ k, w369767 (X₁ k) := fun k => (w352282.w477848 (w406998 k)).1
  have w244651 : ∀ k, w369767 (X' k) := fun k => (w352282.w477848 (w352282.w477848 (w406998 k)).2.1).2.1
  have w577635 : ∀ k, w369767 (v908891 (X₁ k) (E k)) := fun k =>
    v477383.w723595 v477383.w668252 _
      (v477383.w723595 (v477383.w546029 (Equiv.prodAssoc _ _ _).symm) _ (w406998 k))
  have w654338 : w369767 (fun ω k => (X₁ k ω, E k ω)) :=
    v477383.w723595 (w161426 fun _ => v477383.w668252) _
      (v477383.w723595 (w161426 fun _ => v477383.w546029 (Equiv.prodAssoc _ _ _).symm) _ hU)
  have w286941 : ∀ k, w369767 (w606825 ch X₁ E X' k) :=
    (w834876.mp (w403833 (ch := ch) X₁ E X' hU)).1
  have hA : ∀ k, v050344 (fun ω => (X₁ k ω, E k ω, X' k ω)) ((J k.1).Y (w606825 ch X₁ E X' k)) ∧
      ((J k.1).Y (w606825 ch X₁ E X' k)).v463997 = 0 := fun k =>
    ⟨v050344.mono ((J k.1).fix _ (w286941 k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [w606825, h.1, h.2.1, h.2.2],
      (J k.1).mean _ (w286941 k)⟩
  have hB : ∀ k, v050344 (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ∧
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)).v463997 = 0 := by
    intro k
    split_ifs with h
    · exact ⟨v050344.mono ((ζ' k.1 h).fix _ (w244651 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.2.2,
        (ζ' k.1 h).mean _ (w244651 k)⟩
    · exact ⟨v050344.mono ((J k.1).fix _ (w534626 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.1,
        (J k.1).mean _ (w534626 k)⟩
  have hC : ∀ k, v050344 (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if k.1 ∈ ch then ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) else (0 : w.A.M.F)) ∧
      (if k.1 ∈ ch then ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) else (0 : w.A.M.F)).v463997 = 0 := by
    intro k
    split_ifs with h
    · exact ⟨v050344.mono ((w889322.w780036 (w := w) ρ).fix _ (w577635 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          simp only [v908891, e.1, e.2.1],
        (w889322.w780036 (w := w) ρ).mean _ (w577635 k)⟩
    · exact ⟨v477383.w549490 _, v477383.w133885⟩
  have hAC : ∀ k, v050344 (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((J k.1).Y (w606825 ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((J k.1).Y (w606825 ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) else (0 : w.A.M.F))).v463997 = 0 :=
    fun k => ⟨w849039.w005887 (hA k).1 (hC k).1, by rw [w560912.w115079, (hA k).2, (hC k).2, add_zero]⟩
  have hBC : ∀ k, v050344 (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) else (0 : w.A.M.F))).v463997 = 0 :=
    fun k => ⟨w849039.w005887 (hB k).1 (hC k).1, by rw [w560912.w115079, (hB k).2, (hC k).2, add_zero]⟩
  have hcell := w240880 (w := w) (ch := ch) X₁ E w654338 ρ
  have w363308 : w.w300709 N J (w606825 ch X₁ E X') =
      w381257 Finset.univ fun k : σ × Fin N => (J k.1).Y (w606825 ch X₁ E X' k) := rfl
  have w365380 := (w154686 w922893 (fun k => ⟨(hA k).2, (hA k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  have w769371 := (w154686 w922893 (fun k => ⟨(hB k).2, (hB k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  rw [hcell, w363308, w365380, w769371, w780726 w.A w922893 _ _ hAC hBC]
  calc ∑ k : σ × Fin N, dist ((J k.1).Y (w606825 ch X₁ E X' k) ⊞₂
          (if k.1 ∈ ch then ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) else (0 : w.A.M.F)))
        ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
          (if k.1 ∈ ch then ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) else (0 : w.A.M.F))) ^ 2
        ≤ ∑ _k : σ × Fin N, δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k.1 ∈ ch
          · simp only [hk, ↓reduceIte, ↓reduceDIte]
            exact hδ k hk
          · have hr : w606825 ch X₁ E X' k = X₁ k := by
              funext ω
              simp only [w606825, hk, ↓reduceIte]
            simp only [hk, ↓reduceIte, ↓reduceDIte, hr, dist_self]
            norm_num
            exact w522544
      _ = ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]

end w920300.w493791
