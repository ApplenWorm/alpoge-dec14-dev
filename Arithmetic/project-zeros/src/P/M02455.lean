module
public import P.M79322
import P.M37323
import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w664613
open w883580 w357961 w357961.w080701 w357961.w560388 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

theorem w505723 {m N : ℕ} [NeZero N] {E : w131897 → Unit × Fin (m + 1) → ZMod N} (hE : w369767 E) :
    w369767 fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := w357961.w075803.w110713.w523873 hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem w119806 {w : w883580.w178017} (r m k n : ℕ) (g : w566519) (i₀ kl w202795 : ℕ) (P : Nat.Primes)
    (hP : 7 ≤ (P : ℕ)) (hmn : m ≤ n) {δ : ℝ}
    {x : (w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : w838105 δ x fun E => w381257 Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • w851296 (w.core P).W' fun o => E o α) ⊞₂
      w883580.Cone.v896483 (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), i)) fun o i => E o ((), i)) :
    w838105 δ x (w221593 (w := w) r m k n g i₀ kl w202795 P) := by
  intro E E' hE
  have w745764 : w369767 E' := w063112.w949131 hE
  rw [w339013 r m k n g i₀ kl w202795 P hP hmn E' (w505723 w745764)]
  exact h E E' hE

end w920300.v359527.w664613
