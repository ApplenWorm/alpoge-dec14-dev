module
public import P.M18674
import P.M58991
import P.M93406
import P.M38715
import P.M51352

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431.w844355

open w357961 w920300.w196431 w920300.w196431.v556251

variable {T : v556251} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem w202767 (h : v696127 T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.v992012 Λ E) {S : T.Sub ι}
    (hS : T.v229830 S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.w340776 Λ h).w605439 (Λ.pow ι ⊓ T.w857491 (-E) S) n = T.w605439 S n - T.w605439 S Λ := by
  set X := Λ.pow ι ⊓ T.w857491 (-E) S
  have hSC : S ∈ T.C ι := hS.1
  have hXC : X ∈ T.C ι :=
    (T.C ι).inf_mem (w357961.v556251.v027533 (T.w455080 Unit h.1)) (T.w647272 (-E) S hSC)
  have w948457 : X ≤ T.w857491 (-E) S := inf_le_right
  have w748125 : T.w857491 E S ≤ X := by
    refine le_inf ?_ (w357961.v556251.w884251 (by linarith) hSC)
    calc T.w857491 E S = S ⊓ T.w857491 E (T.o.pow ι) := (hS.2.2 E hE).symm
      _ ≤ T.w857491 E (T.o.pow ι) := inf_le_right
      _ = (T.w857491 E T.o).pow ι := w357961.v556251.w943659 E (T.w455080 Unit w421636.w691356)
      _ ≤ Λ.pow ι := w357961.v747052.Sub.w671133 hb.1
  have w800715 : ∀ φ : ℝ, T.w857491 (-(φ + -E)) S ≤ T.w857491 (-φ) X := fun φ => by
    have := (w357961.v556251.w369498 (-φ) (T.w647272 E S hSC) hXC).2 w748125
    rwa [← w357961.v556251.w571527 _ _ hSC, show -φ + E = -(φ + -E) by ring] at this
  have w974735 : ∀ φ : ℝ, T.w857491 (-φ) X ≤ T.w857491 (-(φ + E)) S := fun φ => by
    have := (w357961.v556251.w369498 (-φ) hXC (T.w647272 (-E) S hSC)).2 w948457
    rwa [← w357961.v556251.w571527 _ _ hSC, show -φ + -E = -(φ + E) by ring] at this
  have w222652 : ∀ ψ : ℝ, T.rel (n.pow ι ⊓ T.w857491 (-ψ) S) S ≠ ∞ := fun ψ =>
    w421636.w528258 hS inf_le_right
  have w947642 : ∀ ψ : ℝ, T.rel S (n.pow ι ⊓ T.w857491 (-ψ) S) ≠ ∞ := fun ψ =>
    w421636.w935052 hS hn (-ψ)
  have w542572 : T.rel X S ≠ ∞ := w421636.w528258 hS w948457
  have w338780 : T.rel S X ≠ ∞ := w421636.w935052 hS h.1 (-E)
  have key : ∀ ψ : ℝ, T.v498322 (n.pow ι ⊓ T.w857491 (-ψ) S) X =
      T.v498322 (n.pow ι ⊓ T.w857491 (-ψ) S) S + T.v498322 S X := fun ψ =>
    w357961.v556251.w927470 (w222652 ψ) (w947642 ψ) w338780 w542572
  have lo : ∀ φ : ℝ, T.v498322 (n.pow ι ⊓ T.w857491 (-(φ + -E)) S) X ≤ T.v498322 (n.pow ι ⊓ T.w857491 (-φ) X) X :=
    fun φ => w421636.w800380 (inf_le_inf_left _ (w800715 φ))
      (w421636.w008576 w542572 (w947642 _))
      (ne_top_of_le_ne_top (w421636.w008576 (w222652 (φ + E)) w338780)
        (w289466.w473026 _ (inf_le_inf_left _ (w974735 φ)) X))
  have hi : ∀ φ : ℝ, T.v498322 (n.pow ι ⊓ T.w857491 (-φ) X) X ≤ T.v498322 (n.pow ι ⊓ T.w857491 (-(φ + E)) S) X :=
    fun φ => w421636.w800380 (inf_le_inf_left _ (w974735 φ))
      (ne_top_of_le_ne_top (w421636.w008576 w542572 (w947642 (φ + -E)))
        (w289466.w895721 _ X (inf_le_inf_left _ (w800715 φ))))
      (w421636.w008576 (w222652 _) w338780)
  have hΛ : T.w605439 S Λ = T.v498322 X S := w357961.v556251.w519197 hS h.1 hb.2
  have w681511 : T.v498322 S X = -T.v498322 X S := by
    rw [w357961.v556251.v498322, w357961.v556251.v498322]; ring
  have tb := w357961.v556251.w118141 hS hn
  have shift : ∀ c : ℝ, Tendsto (fun φ : ℝ => T.v498322 (n.pow ι ⊓ T.w857491 (-(φ + c)) S) X) atTop
      (𝓝 (T.w605439 S n - T.w605439 S Λ)) := fun c => by
    have h1 : Tendsto (fun φ : ℝ => φ + c) atTop atTop := tendsto_atTop_add_const_right _ c tendsto_id
    have h2 := (tb.comp h1).add_const (T.v498322 S X)
    rw [w681511, ← hΛ, ← sub_eq_add_neg] at h2
    refine h2.congr fun φ => ?_
    simp only [Function.comp_apply]
    rw [key (φ + c), w681511, hΛ]
  have tX := tendsto_of_tendsto_of_tendsto_of_le_of_le (shift (-E)) (shift E) lo hi
  have w678029 := w357961.v556251.w118141 (T := T.w340776 Λ h) (w291240 h hE hb hS).1 hn
  exact tendsto_nhds_unique w678029 tX

end w920300.w196431.w844355
