module

public import P.M59365
public import P.M87152
public import P.M38123
import P.M67128
import P.M07097
import P.M88122
import P.M07387
import P.M65838
import P.M99878
import P.M59505
import P.M10674
import P.M28661
import P.M89781
import P.M31256
import P.M74183
import P.M81169
import P.M11882
import P.M65294
import P.M35644

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w224411

open w883580 w357961 w357961.w080701 w903466 w063112
open v477383

variable {w : w883580.w178017}

theorem w805149 {K : Type} [Field K] {M : w322504 K} {y : M.F} {ρ R : ℕ} (h : w904492.w327685 y ρ)
    (hρ : ρ ≤ R) : w904492.w327685 y R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hR : (ρ : ℝ) ≤ R := by exact_mod_cast hρ
  refine ⟨h1, ?_, ?_⟩
  · apply top_unique
    rw [← h2]
    exact y.anti (by linarith)
  · apply le_bot_iff.mp
    rw [← h3]
    exact y.anti (by linarith)

theorem w368599 {K : Type} [Field K] {M : w322504 K} {y : M.F} {R : ℕ} (h : w904492.w327685 y R) :
    w904492.w381057 R y = y := by
  unfold w904492.w381057
  rw [w075803.w352097.w630759 h]
  apply w560912.ext
  funext a
  rw [w560912.w722726]
  simp only [zero_add, sub_zero, div_one, one_mul]
  exact (h.1 a).symm

theorem w123469 {K : Type} [Field K] {M : w322504 K} {ι : Type} (u : ι → M.F) {R : ℕ}
    (hu : ∀ i, w904492.w327685 (u i) R) (l : List ι) :
    w904492.w327685 ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using w936444.w253190
  | cons a l ih =>
    have h := w585592 (hu a) ih
    have e : (a :: l).length * R = R + l.length * R := by
      rw [List.length_cons]
      ring
    rw [e]
    exact h

theorem w729761 {Γ : Type} {Z : w131897 → Γ} {y : w.A.M.F} (h : v050344 Z y) (t : ℝ≥0) (R : ℕ) :
    v050344 Z (w904492.w381057 R (t • y)) := by
  intro g hg
  have e : g • w904492.w381057 R (t • y) = w904492.w381057 R (g • (t • y)) := by
    rw [w058570.v050755, w058570.v050755]
    exact w194274.w445771 (w.A.act.hom g) (w.A.w610832 g Unit) R (t • y)
  rw [e, smul_comm g t y, h g hg]

theorem w045039 {ι Γ : Type} (Z : w131897 → Γ) (u : ι → w.A.M.F) (l : List ι) (h : ∀ i ∈ l, v050344 Z (u i)) :
    v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  intro g hg
  induction l with
  | nil => exact w834850 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [w497732, h a List.mem_cons_self g hg, ih fun i hi => h i (List.mem_cons_of_mem a hi)]

theorem w077432 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    (A : ∀ α, w131897 → Γ' α) (hA : w369767 fun ω α => A α ω) (p : σ → Prop) [DecidablePred p] [Fintype {β // p β}] (a : σ)
    (ha : ¬ p a) : w369767 (v908891 (A a) fun ω (β : {β // p β}) => A β ω) := by
  have hpi := (w834876 (E := A)).mp hA
  have h2 := w523873 hA (Equiv.piEquivPiSubtypeProd p Γ')
  have h3 : w369767 (v908891 (fun ω (β : {β // p β}) => A β ω) fun ω (β : {β // ¬ p β}) => A β ω) := h2
  obtain ⟨w721042, -, hI⟩ := w250976.mp h3
  have hI' : Indep (A a) fun ω (β : {β // p β}) => A β ω := by
    refine (hI.mono (w656511 _) ?_).symm
    intro ω ω' h
    exact congrFun h ⟨a, ha⟩
  exact w250976.mpr ⟨hpi.1 a, w721042, hI'⟩

theorem w226678 {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) (y : Fin k → w.A.M.F)
    (R₁ R₂ : ℕ) (h₁ : ∀ v, w904492.w327685 (y v) R₁) (h₂ : ∀ v, w904492.w327685 (y v) R₂) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (w348812 w858857 w557112 hap y R₁ h₁).v565840.v892529 p = (w348812 w858857 w557112 hap y R₂ h₂).v565840.v892529 p := by
  have hd := w904492.w477901 (w348812 w858857 w557112 hap y R₁ h₁) (w348812 w858857 w557112 hap y R₂ h₂) rfl p hp
  have h0 : ∑ v, dist ((w348812 w858857 w557112 hap y R₁ h₁).z v) ((w348812 w858857 w557112 hap y R₂ h₂).z v) = 0 :=
    Finset.sum_eq_zero fun v _ => by
      show dist (y v) (y v) = 0
      exact dist_self _
  exact dist_le_zero.mp (hd.trans h0.le)

theorem w235173 {L : Type*} [w694147 L] (x y : w560912 L) : (x ⊞₂ y).w219048 = x.w219048 ⊞₂ y.w219048 := by
  unfold w560912.w219048
  rw [w560912.w861523, w661912 x (y.v933416 (-y.v463997)), w560912.w861523, w560912.w028171,
    w560912.w115079, w661912 y x]
  congr 1
  ring

theorem w701029 {ι : Type} (c : ℝ≥0) (f : ι → w.A.M.F) (l : List ι) :
    (l.map fun i => c • (f i).w219048).foldr (· ⊞₂ ·) 0 = c • ((l.map f).foldr (· ⊞₂ ·) 0).w219048 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    rw [w560912.w598705, w903466.v171606]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih, w235173, w903466.w658576]

end w920300.w224411
