import P.M90026
import P.M71849

namespace w595962

open w313156

def w610674 (e C : ℕ → ℕ → ℕ) (g k N d : ℕ) : ℕ :=
  (w145952 e C g N (w849611 g k N d) + 1) * w849611 g k N d

def w847343 : Prop :=
  (∀ e C, (w299671 e C → ∀ g k N n, w342026 g N →
      w573386 g k N n (w870981 e C g k N n) (·.natAbs ≤ n)) ∧ (Computable e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => w870981 e C x.1.1 x.1.2 x.2.1 x.2.2)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ g k N d, w342026 g N → (∀ t ≤ w849611 g k N d, w719683 t (e t) (C t)) →
      w573386 g k N d (w610674 e C g k N d) fun _ => True) ∧ (Computable₂ e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => w610674 e C x.1.1 x.1.2 x.2.1 x.2.2)

attribute [local irreducible] Computable in
theorem w712239 : w847343 := by
  refine ⟨fun e C => ⟨fun h _ k _ n level => w176511 h level k n, fun he hC =>
    w496988 he hC (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)⟩, fun e C =>
    ⟨fun g k N d level h => w577018 level fun _ _ L _ _ _ _ o η deg _ w072617 _ =>
      ((w503838 e C).1 g N _ level.1 level.2.1).1 (.trans (by decide) level.2.2) h L o η deg trivial w072617,
      fun he hC => ?_⟩⟩
  have hd : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => w849611 x.1.1 x.1.2 x.2.1 x.2.2 := by
    unfold w849611
    fun_prop
  exact w823596.w686899.mul (w823596.w686899.add (w314518 (by fun_prop) (by fun_prop) he hC hd) (.const 1)) hd

end w595962
