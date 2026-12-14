module
public import P.M33943
public import P.M94947
public import P.M25480
public import P.M70893
public import P.M74183
public import P.M62551
public import P.M80661

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (η : w250134 p W.M) (s : OnePoint (w702044 p))

theorem w471773 {g : w328301} (hg : ∀ s', g • η.v892529 s' = η.v892529 s') (z : W.M.F) :
    w628217.v748064 s (g • z) η = w628217.v748064 s z η := by
  have hη : η.hom (W.act.hom g) (W.w610832 g Unit) = η :=
    w628217.w028829 _ _ fun s' => by rw [w628217.w884748]; exact hg s'
  conv_lhs => rw [← hη]
  exact w628217.w199524 η s z (W.act.hom g) (W.w610832 g Unit)

theorem w516575 : Continuous fun z : W.M.F => w628217.v748064 s z η := by
  refine LipschitzWith.continuous (K := (w225675 η).toNNReal) (LipschitzWith.of_dist_le_mul fun z z' => ?_)
  have h1 := w628217.w887848 η s z z'
  have h2 := w628217.w887848 η s z' z
  rw [dist_comm z' z] at h2
  rw [Real.dist_eq, abs_le, Real.coe_toNNReal _ (show (0 : ℝ) ≤ w225675 η from dist_nonneg)]
  constructor <;> linarith

theorem w370602 {Δ : Type} {T : w131897 → Δ} {I : Finset v642603} (hT : DependsOn T (I : Set v642603)) {u : W.M.F}
    (hu : w964890 I u) (hinv : ∀ g : w328301, w205776 g T = T → w628217.v748064 s (g • u) η = w628217.v748064 s u η) :
    w628217.v748064 s u η ≤ w628217.v748064 s (w831599 T u) η := by
  refine w894829.w485007 (I₀ := ∅) (Finset.disjoint_empty_right _) hT hu
    (A := {w | w628217.v748064 s u η ≤ w628217.v748064 s w η}) ⟨isClosed_le continuous_const (w516575 η s), ?_, ⟨u, show w628217.v748064 s u η ≤ w628217.v748064 s u η from le_rfl⟩⟩ ?_
  · intro x hx y hy t ht
    have hx' : w628217.v748064 s u η ≤ w628217.v748064 s x η := hx
    have hy' : w628217.v748064 s u η ≤ w628217.v748064 s y η := hy
    refine le_trans ?_ (w628217.w508263 η s x y t ht)
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hx'), mul_nonneg ht.1 (sub_nonneg.2 hy')]
  · intro g J hg _ _
    exact le_of_eq (hinv g hg).symm

end w883580.Cone
