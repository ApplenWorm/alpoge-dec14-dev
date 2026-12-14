import P.M97992
import P.M25418

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w167885.w803503
open w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 MvPolynomial w581521.v974137.T
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {A : Subgroup T.G} {ι : Type} {F : T.X → ℂ} {j p : ℕ}
open w399838.K in
theorem w859081 {ℱ : ℕ → ℕ} (w983202 : w399838.w265480 ℱ) : w399838.M.w473056 ℱ := fun T m R h p hp lt V v k z => by
  obtain ⟨x, n⟩ := not_forall.1 (mt (fun e : ∀ x, T.ev x (m.z k) = 0 => (w652441 fun x => (e x).trans (map_zero (T.ev x)).symm : m.z k = 0)) z)
  have b := h.1
  have : w219439 (w975141 b) (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have := (w673381.v376620 (s := w975141 b) h.2.2.2.2.2).comp
  have c : w399838.v811181 ℂ (m.κ → ℂ) ≤ R := by simpa [w399838.v811181, w399838.v405338.ι] using h.2.1
  have u : ∀ j, w399838.v811181 ℂ Unit ≤ j := fun j => by simp [w399838.v811181, w399838.v405338.ι]
  obtain ⟨_, ⟨⟨y, rfl⟩, n⟩, r⟩ := (v783589.w180934 Unit _ _ (w399838.w693945.w641148 (j := 5) b) (u _) (w399838.w693945.v381367 c)
    (fun _ q => q.2 ∈ Set.range (w399838.M.w594299 m) ∧ q.2 k ≠ 0) (w946645 (w975141 b) 5) () () _ ⟨⟨x, rfl⟩, n⟩).1
  rw [w399838.w693945.w400815] at r
  have xs := v783589.w761550.1 Unit _ _ (w399838.w693945.w641148 b) (u _) (w399838.w693945.v381367 c) () _ (·.elim) r
  rw [w399838.w693945.w400815] at xs
  replace xs : w399838.M.w220291 m (ℱ R) y := w399838.M.w763140 xs w983202.w636913
  exact ⟨y, xs.v749107 p hp lt V v, w399838.M.w428288 (xs.v599770 k) n p hp lt V v⟩
end w581521.w167885.w803503
