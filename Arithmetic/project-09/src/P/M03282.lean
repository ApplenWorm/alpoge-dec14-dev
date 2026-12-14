import P.M83401
import P.M44363

noncomputable section
namespace w439130.E
open w357961

def w849034 : Prop := ∀ n m : ℕ, n ≤ m → w756613 2000 n ≤ w933082 m

def w818165 : Prop := ∀ {A : v746865} (d : v622112 A), d.w339979 2000 →
  ∀ (n m : ℕ) (J : ℝ), n ≤ m → (w933082 m : ℝ) ≤ J →
    ∃ W : w178017 d n, W.J = J ∧ W.c₀ = 2000 ∧ W.b = w188202 2000 n ∧ W.C = w355463 2000 n ∧ W ∈ {W : w178017 d n | w744651 ≤ W.t}

theorem w288420 (hW : w009148) (hF : w849034) : w818165 := by
  intro A d hd n m J hnm w513829
  refine hW d 2000 2000 hd (by norm_num) n J ?_
  exact le_trans (by exact_mod_cast hF n m hnm) w513829

end w439130.E
