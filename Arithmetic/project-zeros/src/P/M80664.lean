module

public import P.M61046
public import P.M28524
import P.M12329
import P.M93186

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w365845.w595896
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857

namespace w989354

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem w733925 : w369767 fun ω (α : Fin (r + 1)) => w223371 (p := p) (m := m) ι r α ω := by
  have h := w536483 (ι := ι) (1 : w234091 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (1 : w234091 p m) l) ω) =
      fun ω α => w223371 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [w223371]
    rw [w151609.w981806]
  rwa [e] at h

end w989354

open w989354

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem v062926 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c)
    {η : w250134 p W.M} (hη : w752289 S ι hφ (X := X) (U := U) ξ c η) :
    ∀ s, v050344 (fun (ω : w131897) (α : Fin (r + 1)) => w223371 (p := p) (m := m) ι r α ω) (η.v892529 s) := by
  intro s g hg
  have hunif := w733925 (p := p) (m := m) (r := r) ι
  set η' := w628217.hom (W.act.hom g) (W.w610832 g Unit) η with w018422
  have w423081 : ∀ t, η'.v892529 t = g • η.v892529 t := fun t => by
    rw [w018422, w628217.w884748]
    rfl
  have key : ∀ u : w702044 p, u ≠ 0 → u ≠ 1 →
      η'.v892529 (u : OnePoint (w702044 p)) = η.v892529 (u : OnePoint (w702044 p)) := by
    intro u h0 h1
    rw [w423081]
    have e1 := hη.fib (Units.mk0 u h0) h1
    simp only [Units.val_mk0] at e1
    rw [e1]
    exact w017336 S (Z := w223371 (p := p) (m := m) ι r) hU hUI ok hξ hc hunif _ g hg
  haveI : Infinite (OnePoint (w702044 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have w000881 : ∀ᶠ t in Filter.cofinite, η'.v892529 t = η.v892529 t := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : w702044 p) : OnePoint (w702044 p)),
      ((1 : w702044 p) : OnePoint (w702044 p))} : Set (OnePoint (w702044 p)))).subset ?_
    intro t ht
    induction t using OnePoint.rec with
    | infty => simp
    | coe u =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1⟩ := hmem
      exact ht (key u (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])))
  have w206190 : w530770 η' η = w530770 η' η' :=
    tendsto_nhds_unique (w628217.w784594 (ξ := η') (η := η))
      ((w628217.w784594 (ξ := η') (η := η')).congr' (w000881.mono fun t ht => by
        show w530770 (η'.v892529 t) (η'.v892529 t) = w530770 (η'.v892529 t) (η.v892529 t)
        rw [ht]))
  have w209487 : w530770 η' η = w530770 η η :=
    tendsto_nhds_unique (w628217.w784594 (ξ := η') (η := η))
      ((w628217.w784594 (ξ := η) (η := η)).congr' (w000881.mono fun t ht => by
        show w530770 (η.v892529 t) (η.v892529 t) = w530770 (η'.v892529 t) (η.v892529 t)
        rw [ht]))
  have hd : dist η' η ^ 2 = 0 := by
    rw [v758105, ← w206583, ← w206583]
    linarith
  have h0 : dist η' η = 0 := (pow_eq_zero_iff two_ne_zero).1 hd
  have hs := w628217.w348189 (ξ := η') (η := η) (s := s)
  rw [h0] at hs
  rw [← w423081]
  exact dist_le_zero.1 hs

end w920300.w047857.w365845.w595896
