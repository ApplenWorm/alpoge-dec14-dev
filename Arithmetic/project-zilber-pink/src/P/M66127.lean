module

public import P.M65889
import P.M64225

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v746865
open w901829
variable (A : v746865) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]


def w441843 (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.v160903) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.w332342 (ι ⊕ μ) (w550236 S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.w509441 U a₀ ≤ y' ∧
        A.w332342 (Fin n ⊕ μ) (w550236 (w904492.w264436 U) S') (Sum.elim a₀ a') 0 X' y'

def w624801 (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ),
    (∀ j, U j ∈ A.v160903) ∧
    A.w332342 (ι ⊕ Fin n) (w550236 S (w904492.w264436 U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.w509441 U a)

variable {A}
private theorem w417544 {S : A.M.Sub ι} {B : ℝ} : A.w441843 S B ↔ A.w440473 S B := by
  constructor
  · rintro ⟨n, U, a₀, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a₀, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc⟩
  · rintro ⟨ν, _, U, a₀, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a₀ ∘ e.symm, fun _ => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := ((h S' a').trans (v113175.left (b := a₀ ∘ e.symm) e
      (w901829.w823166 e U) fun i => congrArg a₀ (e.symm_apply_apply i))) X y hc
    have := w823654 (A := A) e.symm U a₀
    exact ⟨X', y', hX, by linarith, hc⟩

private theorem w399939 {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.v160903)
    (hc : A.w332342 (ι ⊕ μ) (w550236 S (w904492.w264436 U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.w509441 U a) : A.w624801 S α s := by
  let e := Fintype.equivFin μ
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X, y, fun _ => hU _, hc.v182645 ((Equiv.refl ι).sumCongr e)
    (by rw [w901829.w835936, w901829.w096767, w901829.w823166]) (by simp), ?_⟩
  rw [w823654]
  exact (em (X = ∞)).imp_right hs

theorem w985816 {S : A.M.Sub ι} (h : A.v968609 S) : ∃ B, A.w441843 S B :=
  (w012476 h).imp fun _ => w417544.2

theorem w441843.le {S : A.M.Sub ι} {B : ℝ} (h : A.w441843 S B) (n : ℕ) {s : ℝ}
    (hs : A.w624801 (w427422 n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, U, a, X, y, hU, hc, hs⟩ := hs
  obtain ⟨hX, hb⟩ := ((w417544.1 h).w427422 n).bound hU hc
  exact hs.elim (absurd · hX) fun hs => by linarith

theorem w537740 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.v968609 S) : A.w752167 t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := w012476 h
  obtain ⟨B', hB'⟩ := hB.w373349 (g := Matrix.fromRows t 1) fun v w hvw => by
    have := congrArg (· ∘ Sum.inr) hvw
    simp only [Matrix.fromRows_mulVec, Sum.elim_comp_inr] at this
    convert this using 1 <;> exact (Matrix.one_mulVec _).symm
  exact ne_top_of_le_ne_top hB'.w060948 (w033481 t S)

variable {α s s' : ℝ}
theorem w624801.mono {S : A.M.Sub ι} (h : A.w624801 S α s) (hs : s' ≤ s) :
    A.w624801 S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, h.imp_right hs.trans⟩

theorem w624801.v639631 {S : A.M.Sub ι} (h : A.w624801 S α s) (e : ι ≃ κ) :
    A.w624801 (v639631 e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc.v182645 (e.sumCongr (Equiv.refl _))
    (by rw [w901829.w835936, w901829.w096767]) (by simp), h⟩

theorem w624801.w986273 (S : A.M.Sub ι) (α : ℝ) : A.w624801 S α (α * w322504.w553964 S) := by
  obtain ⟨X, hc⟩ := w332342.w986273 S α
  refine ⟨0, Fin.elim0, Fin.elim0, X, _, fun j => j.elim0, hc.v182645
    (Equiv.sumEmpty ι (Fin 0)).symm (w901829.w810751 w901829.w712731) fun _ => rfl, .inr ?_⟩
  rw [w299144]
  linarith [ENNReal.toReal_nonneg (a := X)]

theorem w624801.v239660 {S : A.M.Sub (ι ⊕ κ)} (h' : A.w624801 (flat S) α s')
    (h : A.w624801 (w771921 S) α s) :
    A.w624801 S α (s + s' + (A.w752167 (w179921 ι κ) S).toReal) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨X'', hX, w120835⟩ := w332342.w688011 hc' hc
  rw [← w901829.w558624, Sum.elim_lam_const_lam_const] at w120835
  refine w399939 (U := Sum.elim U U') (a := Sum.elim a a') (Sum.forall.2 ⟨hU, hU'⟩) w120835
    fun hfin => ?_
  obtain ⟨h12, h0⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 h12
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h12 h0, ENNReal.toReal_add h1 h2] at this
  rw [w035998]
  linarith [hs.resolve_left h0, hs'.resolve_left h1]

theorem w624801.v388986 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {β : ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β)
    (h : A.w624801 (w373349 g S) β s) :
    A.w624801 S α (s + (A.w752167 g S).toReal - w522081 g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := w332342.v388986 (a := fun _ => α) (b := fun _ => β) hg hab hc
  refine w399939 (U := Sum.elim (fun _ : κ => ⊥) U) (a := Sum.elim (fun _ => β) a)
    (Sum.forall.2 ⟨fun _ => A.w440099, hU⟩) (hc'.v182645 (Equiv.sumAssoc ι κ (Fin n))
      (by rw [w901829.w672240, w901829.w558624, w901829.w738055]) (by simp))
    fun hfin => ?_
  obtain ⟨h0, h1⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h0 h1] at this
  rw [w035998, w014384]
  linarith [hs.resolve_left h0]

theorem w624801.w215328 {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.v160903)
    (h : A.w624801 (w550236 S (w904492.w264436 U)) α s) :
    A.w624801 S α (s - A.w509441 U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  refine w399939 (U := Sum.elim U V) (a := Sum.elim (fun _ => α) a) (Sum.forall.2 ⟨hU, hV⟩)
    (hc.v182645 (Equiv.sumAssoc ι μ (Fin n)) (by rw [w901829.w672240, w901829.w558624])
      (by simp)) fun hfin => ?_
  rw [w035998]
  linarith [hs.resolve_left hfin]

end v746865
end w357961
