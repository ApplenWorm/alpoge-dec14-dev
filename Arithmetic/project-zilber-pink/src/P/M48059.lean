module

public import P.M92508
public import P.M57919

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w499190)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

def w509575 : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def w431635 : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev w617383 (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev w234091 (p j : ℕ) := w666990 (ZMod (p ^ (j + 1)))
abbrev w864189 (a : w617383 p j) : w131897 → ZMod (p ^ (j + 1)) := v489398 _ w509575 a
abbrev v663444 (l : ℕ) : w617383 p j := Finsupp.single l 1
abbrev v099498 (g : w234091 p j) (l : ℕ) : w617383 p j := g.1 (v663444 l)
def w636091 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) : w036615 := ⟨w687699 _ ι g, {v558972 (p ^ (j + 1)) (ι l)}⟩
def v821188 (W : w630197 p) (ι : ℕ ↪ ℕ) (g : w234091 p j) (β : ℕ →₀ ℝ) : W.M.F :=
  w381257 β.support fun l => w499190 ((w636091 ι g l).top W) ((w636091 ι g l).v480196 W) (β l)
def w151294 (G : w583508 W j) (g : w234091 p j) (s : Finset ℕ) : W.M.F :=
  w381257 s fun l => G.up (j + 1) (w864189 (v099498 g l))
def w071100 (G : w583508 W j) (d : ℕ) : W.M.F := w151294 G 1 (Finset.range d)
def w473735 (p j d : ℕ) (σ : w328301) : Prop :=
  Renaming σ.1 (w490805 (p ^ (j + 1)) w509575 d ∪ w490805 (p ^ (j + 1)) w431635 d) ∧ ∀ l < d,
    w205776 σ (v724479 (p ^ (j + 1)) (w509575 l)) =
      (fun ω => v724479 (p ^ (j + 1)) (w509575 l) ω + v724479 (p ^ (j + 1)) (w431635 l) ω) ∧
    w205776 σ (v724479 (p ^ (j + 1)) (w431635 l)) = v724479 (p ^ (j + 1)) (w431635 l)
def w232149 (p j : ℕ) (u : W.M.F) : Prop := ∃ I, w964890 I u ∧ ∀ l, v558972 (p ^ (j + 1)) (w431635 l) ∉ I
def w636820 (p j : ℕ) (u : W.M.F) : Prop := ∃ I, w964890 I u ∧ ∀ l, v558972 (p ^ (j + 1)) l ∉ I
def w741361 (p j : ℕ) {Δ : Type} (Z : w131897 → Δ) : Prop :=
  ∃ I : Finset v642603, DependsOn Z (I : Set v642603) ∧ ∀ l, v558972 (p ^ (j + 1)) l ∉ I
def v086637 (d : ℕ) (g : w234091 p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  w232149 p j u ∧
    w560912.w746031 ((w036615.v114596 (w490805 (p ^ (j + 1)) w509575 d)).top W) (w457746 W (w490805 (p ^ (j + 1)) w509575 d)) u ∧
    ∀ σ, w473735 p j d σ → σ • (u ⊞₂ v821188 W w431635 g β) = u ⊞₂ v821188 W w431635 g β
def w160238 (G : w583508 W j) (g : w234091 p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, v086637 d g β u ∧ w530770 (w071100 G d) u = w530770 (w071100 G d) (v821188 W w509575 g β)
def w996485 (G : w583508 W j) (g : w234091 p j) : Set W.M.F := closure {u | ∃ β, w160238 G g β u}
theorem w705163 (W : w630197 p) (j : ℕ) :
    ∃ a : w696799 (w234091 p j) W.M, ∀ g y, a.w392085 g y = w687699 _ w509575 g • y :=
  ⟨⟨W.act.v663963 _, fun _ => W.w610832 _⟩, fun _ _ => rfl⟩
def w596133 (W : w630197 p) (j : ℕ) : w696799 (w234091 p j) W.M := (w705163 W j).choose
theorem w482659 (g : w234091 p j) (y : W.M.F) : (w596133 W j).w392085 g y = w687699 _ w509575 g • y :=
  (w705163 W j).choose_spec g y
end w357961.w534253.w357961.w080701
