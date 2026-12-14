module
public import P.M61046
public import P.M93690

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w359119
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857 w920300.w047857.w365845

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (0 + 1) → ℕ → ℝ≥0}

theorem w582252 {R : Type*} [CommRing R] (s : R) : w846005 0 s = 1 := by
  ext i l
  fin_cases i
  fin_cases l
  simp [w846005]

theorem w745448 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c) :
    ∃ η : w250134 p W.M, w752289 S ι hφ (X := X) (U := U) ξ c η := by
  have hL : w369767 (fun ω α => w223371 (p := p) (m := m) ι 0 α ω) := by
    have h := w536483 (p := p) (m := m) (ι := ι) (1 : w234091 p m) (0 + 1)
    simpa [w223371, w080701.v099498] using h
  have w352566 : ∀ (v : ZMod (p ^ (m + 1))) (z : Fin (0 + 1) → ZMod (p ^ (m + 1))), w786356 v z = z := by
    intro v z
    simp [w786356, w582252]
  have hst : ∀ n : ℕ, w883580.w849085 n (0 : ℕ → ℝ → ℝ≥0) := fun _ =>
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have w579418 : ∀ a : w228079 0, (∀ i, a i = 0) → ∀ v : ℤ,
      w085783 S (m + 1) a (fun ω α => w223371 ι 0 α ω) v = 0 := by
    intro a ha v
    have ha' : a = 0 := funext ha
    subst ha'
    simp only [w085783, w352566]
    have h := w883580.Cone.w273869 S (A := fun _ : Fin (0 + 1) => (0 : ℕ → ℝ → ℝ≥0))
      (fun _ => hst (m + 1)) (0 : ℝ≥0) hL
    simpa using h
  have hdn : (w225003 hφ (X := X) 0).w807418 = 0 :=
    (w136110 (r := 0) S ι hφ hU hUI ok hX).1.trans (w579418 _ (fun i => by
      fin_cases i; simp) 0)
  have w974735 : (w225003 hφ (X := X) 0).up = 0 := by
    have h := w366275 (r := 0) S ι hφ hU hUI ok hX
    rw [w579418 (w978905 0 (m + 1) (w868153 U)) (fun i => by simp [w978905]) 0,
      w579418 (v993865 0 (m + 1) (w868153 U)) (fun i => by simp [v993865]) 0, w903466.w360789] at h
    exact h
  refine ⟨w628217.w220534 _ (w229661 (U := U) (m := m) S ι c), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · show (w628217.w220534 _ _).v593690 ≠ ⊤
    rw [w628217.w060490]
    exact ENNReal.zero_ne_top
  · intro s _
    have h := w508392.w401044 (r := 0) S ι hU hUI hξ hc
    rw [w582252] at h
    rw [w628217.w714518, w582252]
    exact h
  · rw [w974735, w628217.w831344, hdn, w903466.w468558, neg_zero]
  · rw [hdn, w628217.w831344, w974735, w903466.w468558, neg_zero]
  · rw [w974735, hdn]
    simp [w628217.v201174, w628217.w060490]

end w920300.w047857.w359119
