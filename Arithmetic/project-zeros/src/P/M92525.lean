module

public import P.M51801
public import P.M80664
public import P.M28524
public import P.M42304
import P.M12329
import P.M93186
import P.M50574

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w365845
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w557952 : w369767 fun ω (α : Fin (r + 1)) => w223371 (p := p) (m := m) ι r α ω := by
  have h := w536483 (ι := ι) (1 : w234091 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (1 : w234091 p m) l) ω) =
      fun ω α => w223371 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [w223371]
    rw [w151609.w981806]
  rwa [e] at h

omit [NeZero p] in
theorem w224034 {P : OnePoint (w702044 p) → Prop}
    (h : ∀ s : (w702044 p)ˣ, (s : w702044 p) ≠ 1 → P ((s : w702044 p) : OnePoint (w702044 p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : w702044 p) : OnePoint (w702044 p)), ((1 : w702044 p) : OnePoint (w702044 p))} :
    Set (OnePoint (w702044 p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem w238327 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c)
    {η : w250134 p W.M} (hη : w752289 S ι hφ (X := X) (U := U) ξ c η) :
    (∀ y, w228431 (m + 1) y → w118923 p (w868153 U) (w908345 y U) →
      w183652 p (m + 1) (w908345 y U) (w908345 c U) ≤
        w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p)) (w085783 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) 0) η) ∧
    (w118923 p (w868153 U) (w908345 c U) →
      η.v892529 ((0 : w702044 p) : OnePoint (w702044 p)) = w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 (m := m) ι r α ω) 0) ∧
    w225675 η ^ 2 = w183652 p (m + 1) (w908345 c U) (w908345 c U) ∧
    (∀ s, v050344 (fun (ω : w131897) (α : Fin (r + 1)) => w223371 (p := p) (m := m) ι r α ω) (η.v892529 s)) ∧
    (∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η) ∧
    ∀ B : w036615, -w790473 p (m + 1) (w908345 c U) ≤ w530770 (w628217.w220534 _ (B.v480196 W)) η := by
  classical
  have w512847 : w369767 fun ω (α : Fin (r + 1)) => w223371 (p := p) (m := m) ι r α ω := w557952 ι
  haveI : Infinite (OnePoint (w702044 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hcon := w595896.w175322 S ι hφ hU hUI ok hξ hX hc hη
  have w254702 : w225675 η ^ 2 = w183652 p (m + 1) (w908345 c U) (w908345 c U) := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w702044 p))
    have h0 : t ≠ 0 := fun h => ht (by simp [h])
    have h1 : t ≠ 1 := fun h => ht (by simp [h])
    have hf := hη.fib (Units.mk0 t h0) h1
    simp only [Units.val_mk0] at hf
    rw [← w628217.w528274 η ((t : w702044 p) : OnePoint (w702044 p)), ← w206583, hf]
    exact w121437 S hU hUI ok hξ hc hc w512847 _
  have hT : w192414 (m + 1) (w908345 c U) := w925054.w786595 hc hU.measurableSet hUI
  refine ⟨hcon, fun hg => ?_, w254702, w595896.v062926 S ι hφ hU hUI ok hξ hX hc hη, fun u hu => ?_, fun B => ?_⟩
  · have h := hcon c hc hg
    have h2 := w628217.w863831 η ((0 : w702044 p) : OnePoint (w702044 p))
      (w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 (m := m) ι r α ω) 0)
    have w944431 : w225675 (w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 (m := m) ι r α ω) 0) ^ 2 =
        w183652 p (m + 1) (w908345 c U) (w908345 c U) := by
      rw [← w206583]
      exact w157749 S hT hT w512847 (some 0)
    have hf : w225675 (η.v892529 ((0 : w702044 p) : OnePoint (w702044 p))) ^ 2 = w183652 p (m + 1) (w908345 c U) (w908345 c U) := by
      rw [w628217.w528274]
      exact w254702
    apply w903466.w539883.w620398
    rw [hf, w944431, w044525]
    linarith
  · refine ge_of_tendsto (w628217.w784594 (w628217.w220534 _ u) η) (w224034 fun s hs => ?_)
    rw [w628217.w714518, hη.fib s hs, w044525]
    exact w810443 S hU hUI ok hξ hc w512847 _ hu
  · refine ge_of_tendsto (w628217.w784594 (w628217.w220534 _ (B.v480196 W)) η) (w224034 fun s hs => ?_)
    rw [w628217.w714518, hη.fib s hs, w044525]
    exact w657752 S hU hUI ok hξ hc w512847 _ B

end w920300.w047857.w365845
