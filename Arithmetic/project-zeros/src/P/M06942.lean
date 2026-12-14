module
public import P.M26065
public import P.M86618
public import P.M52190
public import P.M60697
public import P.M41420
public import P.M69373
public import P.M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w492190

open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

def w426734 (m : ℕ) (R : Type) : (Fin (m + 1) → R) ≃ (Unit × Fin (m + 1) → R) where
  toFun v x := v x.2
  invFun u i := u ((), i)
  left_inv _ := rfl
  right_inv _ := funext fun _ => rfl

theorem w703452 {w : w883580.w178017} {P : Nat.Primes} [Fact (P : ℕ).Prime] {n m : ℕ} {δ : ℝ}
    {X Y : (w131897 → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : w838105 δ (fun E : w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => X fun o i => E o ((), i))
      (fun E => Y fun o i => E o ((), i))) : w838105 δ X Y := by
  intro E E' hU
  have hU' := v477383.w723595
    (v477383.w546029 ((w426734 m (ZMod ((P : ℕ) ^ n))).prodCongr (w426734 m (ZMod ((P : ℕ) ^ n))))) _ hU
  have key := h (fun o => w426734 m (ZMod ((P : ℕ) ^ n)) (E o)) (fun o => w426734 m (ZMod ((P : ℕ) ^ n)) (E' o)) hU'
  exact key

end w920300.v359527.w492190

namespace w920300.v359527.w902350
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

theorem w610402 {w : w883580.w178017} {n : ℕ} {ϖ : ℝ≥0} {g : w566519} {f : ℕ → ℕ} {r m k i₀ kl w202795 : ℕ}
    (w062960 : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (w518737 : r < (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : v795985.w533285 P n ϖ (w710799 g f)) (w539582 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + w202795)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : w838105 δ (w967363 n ϖ m k g f P) (w221593 (w := w) r m k n g i₀ kl w202795 P)) :
    w838105 (√(4 * δ * √(w183652 P n (v795985.w313887 r m k (w710799 g f)) (v795985.w313887 r m k (w710799 g f)))))
      (w142633 (w := w) n (v795985.w687120 r k (v795985.w313887 r m k (w710799 g f))) P)
      (fun E => w967363 n ϖ m k g f P (w751062 k m E)) := by
  have h' : w838105 δ (fun E : w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) =>
      v795985.v475459 (w.sys P h7) n ϖ m k (w710799 g f) fun o i => E o ((), i))
      (fun E => w883580.Cone.v896483 (w.sys P h7) n (w601501 r m k n g i₀ kl w202795) fun o i => E o ((), i)) := by
    intro E E' hU
    have key := h E E' hU
    simp only [w967363, w221593, dif_pos h7] at key
    exact key
  have hD := w897836.w500434 (w := w) w062960 hrn h7 hn hϖ hB w539582 hδ (w492190.w703452 h')
  have hC := w206622.w749960 (w := w) w062960 h7 w518737 (v795985.w510778 hB) hD
  simp only [w967363, dif_pos h7]
  exact hC

end w920300.v359527.w902350
