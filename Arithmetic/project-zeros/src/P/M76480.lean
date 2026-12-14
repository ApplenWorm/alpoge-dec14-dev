module
public import P.M16997
public import P.M26065
import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w500173
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.v359527

theorem w569831 {m N : ℕ} [NeZero N] {E : w131897 → Unit × Fin (m + 1) → ZMod N} (hE : w369767 E) :
    w369767 fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := w063112.w523873 hE ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem w726378 {m N : ℕ} [NeZero N] {E : w131897 → Fin (m + 1) → ZMod N} (hE : w369767 E) :
    w369767 fun o (α : Unit × Fin (m + 1)) => E o α.2 := by
  have h := w063112.w523873 hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o α
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem w212997 {m N : ℕ} [NeZero N] {E E' : w131897 → Fin (m + 1) → ZMod N} (hE : w369767 (v908891 E E')) :
    w369767 (v908891 (fun o (α : Unit × Fin (m + 1)) => E o α.2) fun o (α : Unit × Fin (m + 1)) => E' o α.2) := by
  have h := w063112.w523873 hE
    (((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))).prodCongr
      ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))))
  convert h using 1
  funext o
  simp only [v908891, Equiv.prodCongr_apply, Prod.map]
  refine Prod.ext ?_ ?_ <;> funext α <;> simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem w706022 {w : w883580.w178017} {n r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (g : w566519)
    (f : ℕ → ℕ) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (w518737 : r < (P : ℕ)) (w789783 : v795985.w533285 (P : ℕ) n ϖ (w710799 g f))
    {δ : ℝ} (w522544 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (w248363 : ∀ k ≤ r, w838105 δ (w142633 (w := w) n (v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f))) P)
      (w967363 n ϖ r 0 g f P))
    (h0 : ∀ E : w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), w369767 E → w225675 (w962033 (w967363 (w := w) n ϖ r 0 g f P E)) ≤ δ)
    {E : w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    dist (w967363 n ϖ r 0 g f P E) (w142633 (w := w) n (v795985.w229600 r (w710799 g f)) P E) ≤
      100 * (r + 1) * (δ + √(δ * (r * √((r + 1) * n * Real.log (P : ℕ)) +
        r * √((r + 1) * n * Real.log (P : ℕ)) + r + 1))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set E' : w131897 → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o i => E o ((), i) with w126539
  have w745764 : w369767 E' := w569831 hE
  have w941601 : ∀ k ≤ r, w838105 δ (w883580.Cone.v896483 (w.sys P h7) n (v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f))))
      (v795985.v475459 (w.sys P h7) n ϖ r 0 (w710799 g f)) := by
    intro k hk E₁ E₂ h12
    have h := w248363 k hk (fun o α => E₁ o α.2) (fun o α => E₂ o α.2) (w212997 h12)
    simp only [w142633, w967363, dif_pos h7] at h
    exact h
  have w918091 : ∀ F : w131897 → Fin (r + 1) → ZMod ((P : ℕ) ^ n), w369767 F →
      w225675 (w962033 (v795985.v475459 (w.sys P h7) n ϖ r 0 (w710799 g f) F)) ≤ δ := by
    intro F hF
    have h := h0 (fun o α => F o α.2) (w726378 hF)
    simp only [w967363, dif_pos h7] at h
    exact h
  have hres := w920300.v359527.w134787.w728349 (w.sys P h7) w.w012600 h7 hr w518737 hn hϖ w789783 w522544 hδ1 w941601 w918091 w745764
  have hF : w225675 (w851296 (w.core P).W' E') ^ 2 = (r + 1) * n * Real.log (P : ℕ) := by
    rw [w761826 w745764.1, w745764.H, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hF' : w225675 (w851296 (w.core P).W' E') = √((r + 1) * n * Real.log (P : ℕ)) := by
    rw [← hF, Real.sqrt_sq (w603083 _)]
  simp only [w967363, w142633, dif_pos h7]
  rw [hF'] at hres
  exact hres

end w920300.v359527.w500173
