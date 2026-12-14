module
public import P.M61271
public import P.M35996

@[expose] public section

namespace w439130.w364882
open w439130.V.w618655

variable {G : ℕ → ℕ}

theorem w939866 (h : w767388 G) (b : ℕ) : 10 * (b + 1) ^ 3 ≤ G^[4] b := by
  have h₁ : b + 1 ≤ G^[2] b := h.up (i := 1) (by simpa using h.v269580 b) (by norm_num)
  have h₂ : 3 ≤ G^[2] b := le_trans (by norm_num) (h.w397981 b)
  have h₃ : 10 ≤ G^[3] b := h.up (le_trans (by norm_num) (h.w397981 b)) (by norm_num)
  exact h.v904578 h₃ (h.v049081 h₁ h₂)

theorem w641311 (h : w767388 G) (n g : ℕ) : w565234 n g ≤ G^[5 * n] g := by
  induction n generalizing g with
  | zero => simp [w565234]
  | succ n ih =>
    have hs : w565234 n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3 ≤ G^[5 * n + 1] (10 * (g + 1) ^ 3) :=
      h.v707039 (ih _) (h.w016201 _ _)
    exact h.up (hs.trans (h.w907279 (5 * n + 1) (w939866 h g))) (by omega)

theorem w308054 : w581909 := by
  intro G G' w513829 n g hn
  have h := w513829.1
  have h₅ : 5 * g ≤ G^[99] g :=
    h.up (h.v904578 (i := 2) (le_trans (by norm_num) (h.w397981 g)) (h.w016201 2 g)) (by norm_num)
  calc w565234 n g ≤ G^[5 * n] g := w641311 h n g
    _ ≤ G^[5 * g] g := h.w324033 (by omega) le_rfl
    _ ≤ w126701 G g := h.w519721 h₅
    _ ≤ G' g := by simpa using w513829.2 g

end w439130.w364882
