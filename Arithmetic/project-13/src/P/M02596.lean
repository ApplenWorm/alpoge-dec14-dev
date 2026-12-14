module

public import P.M42833
public import P.M45230

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

def w275510 (f : w473935 v642603) : Prop :=
  ∀ {m : ℕ} (c : w895936 m) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → w142571 v642603) (β : κ → ℝ), w803745 v → (∀ i j, (x i j).w892331 (c.I j)) →
    f ⟨v, fun i => c.pow (x i), β⟩ = f ⟨v, fun i => w142571.w849374 (List.ofFn (x i)), β⟩

structure v359527 extends w722610 where
  normal : ∀ x x' : w142571 v642603, x.v818032 → x'.v818032 → ∃ p q r, ∀ a b,
    w322504.w553964 (M := M) ((F x).step a ⊓ (F x').step b) = w585380 p q r a b
  w902800 : w275510 J
  w455826 : ∀ ℓ, ℓ.Prime → w275510 (Δ ℓ)

namespace w722610
variable (P : w722610) (W : ℕ → w816265) (𝒰 : Ultrafilter ℕ)
def w981995 (J : w473935 v642603) (Δ : ℕ → w473935 v642603) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 v642603 ρ κ), s.v225906 w142571.v818032 →
    Tendsto (fun i => P.J (s.w809305 (W i).v644959)) 𝒰 (𝓝 (J s)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → Tendsto (fun i => P.Δ ℓ (s.w809305 (W i).v644959)) 𝒰 (𝓝 (Δ ℓ s))
end w722610

end w357961
