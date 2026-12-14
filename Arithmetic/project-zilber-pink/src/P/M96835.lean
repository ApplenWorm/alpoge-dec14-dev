module
public import P.M16932
public import P.M23456

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

def w459726 (z : M.F) (q : ℕ) : w560912 (M.Sub (Fin q)) := w768039 fun i : Fin q => z.v933416 (i : ℕ)
def w022620 (z : M.F) (R : ℕ) : M.Sub (Fin (2 * R)) := w264436 fun i : Fin (2 * R) => z.step (R - i)

namespace w657597
variable (𝔟 : w657597 M)
def w625229 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  w322504.w553964 (M := M) (𝔟.w324956 g (2 * R) ⊓ w022620 z R) - R * 𝔟.v857391
def v748064 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ := limUnder atTop fun q : ℕ =>
  (w530770 (w459726 z q) (w560912.v777704 (𝔟.w324956 g q)) - w530770 (w459726 (0 : M.F) q) (w560912.v777704 (𝔟.w324956 g q))) / q
def v382616 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) : M.Sub Unit :=
  (𝔟.w324956 g (2 * R + 1) ⊓ w264436 fun i : Fin (2 * R + 1) =>
    z.step (R - i + if (i : ℕ) < j then 1 else 0)).map (v724479 K _ j) ⊔ z.step (R - j + 1)
end w657597

def w657597.w467236 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) : M.Sub Unit :=
  ⨆ j : Fin (2 * c.R + 1), 𝔟.v382616 g c.z c.R j ⊓ c.z'.step (j - c.R)

structure w569116 (M : w322504.{0} K) where
  step : ℝ → w657597 M
  fin : (Set.range step).Finite
  deg : ∀ a, (step a).w015542
  anti : Antitone step
  left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, step s = step a
  low : ∃ a, step a = w657597.const ⊤
  high : ∃ a, step a = w657597.const ⊥

namespace w569116
variable (c c' : w569116 M)
theorem w566989 {L : Type*} [w694147 L] (f : w657597 M → L) (hf : Monotone f) (ht : f (w657597.const ⊤) = ⊤)
    (hb : f (w657597.const ⊥) = ⊥) : w023178 fun a => f (c.step a) := by
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  refine w023178.v415705 (hf.comp_antitone c.anti) (fun a => ?_) ⟨a₀, by simp only [h₀, ht]⟩
    ⟨a₁, by simp only [h₁, hb]⟩
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun s hs => congrArg f (h s hs)⟩
theorem w663251 (p : K × K) : w023178 fun a => (c.step a).v892529 p :=
  c.w566989 (w657597.v892529 · p) (fun _ _ h => w657597.v422210 h p) (w657597.w166962 _ p) (w657597.w166962 _ p)
def v892529 (p : K × K) : M.F := (c.w663251 p).w392085
theorem w412699 (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : w023178 fun a => (c.step a).w324956 g q :=
  c.w566989 (w657597.w324956 · g q) (fun _ _ h => w657597.w724590 h g q) (by rw [w657597.w494597 _ hg, w800802])
    (by rw [w657597.w494597 _ hg, w738055])
def w324956 (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : w560912 (M.Sub (Fin q)) := (c.w412699 g hg q).w392085
def v201174 : ℝ := ∫ a, (c.step a).v201174
def w545985 : ℝ := limUnder cofinite fun s : K => w530770 (c.v892529 (s, 1)) (c'.v892529 (s, 1))
def w619297 : ℝ := √(c.w545985 c + c'.w545985 c' - 2 * c.w545985 c')
def w625229 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  ∫ a, ((c.step a).w625229 g z R - if a < 0 then z.v463997 else 0)
def v748064 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ :=
  ∫ a, ((c.step a).v748064 g z - if a < 0 then z.v463997 else 0)
end w569116

end w904492
end w357961
