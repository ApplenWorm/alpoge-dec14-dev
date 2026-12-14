module
public import P.M56830
public import P.M61676
import P.M94976

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466 w024046
namespace v232698
variable {R : w913560} (S : v232698 R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem w680685 [DecidableEq σ] {Z : σ → w453644} {E E'} (h : R.w648824 Z E) (h' : R.w648824 Z E') (a) :
    S.w623087 (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  induction a using Pi.single_induction with
  | zero =>
    refine w120280 ?_
    filter_upwards [S.w870895, h.1, h'.1] with p hz hu hu'
    rw [w024046.w483902 hz hu, w024046.w483902 hz hu']
  | add a b ha hb =>
    refine ((w120280 ?_).trans (w024046.w433596 ha hb)).trans
      (w120280 ?_)
    · filter_upwards [S.w870895, h.1] with p hz hu using hz.add _ a b hu
    · filter_upwards [S.w870895, h'.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    have one := w024046.w223233 (S := S) (h.comp (w024046.only q.1))
      (h'.comp (w024046.only q.1)) (Pi.single ((), q.2) t)
    refine ((w120280 ?_).trans one).trans (w120280 ?_)
    · filter_upwards [S.w870895, h.1] with p hz hu using w024046.w453227 hz hu q t
    · filter_upwards [S.w870895, h'.1] with p hz hu using (w024046.w453227 hz hu q t).symm

theorem w312020 {Z : w453644} {z} (h : R.v322820 Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.v115716 z ∧
    ∀ E, R.w648824 (fun _ : Unit => Z) E → S.v035323 x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, hD, w636585, w305471⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, hx⟩ := w024046.w841282 adm w636585.1 w305471
  obtain ⟨g, hg⟩ := w913560.w334142 (Z := fun _ : Unit => L) (Z' := fun _ : Unit => Z) hL.1 h.1
    (w913560.v490046.w456177 hL h)
  refine ⟨g • x, (S.w071747 g x).trans_le ((S.w579976 hx).trans hD), fun E hE => ?_⟩
  have w090448 := (w636585.smul hL.1 g).w930962 hg
  refine ((v035323.v481252 ⟨y, hx, w305471⟩ g).congr (w120280 ?_)).congr
    (w024046.w223233 w090448 hE _)
  filter_upwards [S.w870895, w636585.1] with p hz hu using hz.w163620 _ _ _ hu

private theorem w559971 [DecidableEq σ] {Z : σ → w453644} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.v322820 (Z α) (z α)) {E} (hE : R.w648824 Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.v115716 (z q.1)) ∧ S.v035323 x fun p => S.ζ p (E p) a := by
  induction a using Pi.single_induction with
  | zero =>
    have w109557 : S.D 0 = 0 := by simpa [w593988.zero_smul'] using S.w179796 0 0
    refine ⟨0, by simp [w109557], w156057.congr (w120280 ?_)⟩
    filter_upwards [S.w870895, hE.1] with p hz hu using (w024046.w483902 hz hu).symm
  | add a b ha hb =>
    obtain ⟨x, hx, w949345⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.w417725 x y).trans ?_, (w949345.box ry).congr (w120280 ?_)⟩
    · simpa [add_mul, Finset.sum_add_distrib] using add_le_add hx hy
    · filter_upwards [S.w870895, hE.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    obtain ⟨x, hx, w949345⟩ := S.w312020 (h q.1) q.2
    have hq := hE.comp (w024046.only q.1)
    refine ⟨t • x, ?_, ((w949345 _ hq).smul t).congr (w120280 ?_)⟩
    · rw [S.w179796, Finset.sum_eq_single q
        (fun r _ hr => by rw [Pi.single_eq_of_ne hr, NNReal.coe_zero, zero_mul]) (by simp),
        Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.2
    · filter_upwards [S.w870895, hE.1, hq.1] with p hz hu hu'
      rw [w024046.w453227 hz hu q t, ← hz.smul _ t _ hu']
      congr 1
      ext r
      simp [Pi.single_apply]

omit [Fintype σ] in
private theorem w626162 {Z : σ → w453644} (h : ∀ α, ∃ z, R.v322820 (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).elim fun _ hz => hz.1 () i

private theorem w434225 [DecidableEq σ] {Z : σ → w453644} (l : ∀ α i, Loc (Z α i)) {E} (hE : R.w648824 Z E) {a}
    {x : S.X} (hx : S.v035323 x fun p => S.ζ p (E p) a) : S.v035323 (S.K Z a) fun p => S.ζ p (E p) a := by
  unfold K
  split_ifs with hc
  · obtain ⟨E', w745764, hx'⟩ := hc.2.choose_spec
    exact hx'.congr (S.w680685 (w024046.w248144 _ _ w745764) hE a)
  · exact absurd ⟨l, x, E, w024046.w248144 _ _ hE, hx⟩ hc

private theorem w450643 {Z : σ → w453644} (hi : ¬ R.w212643 Z) (a) : S.K Z a = 0 := by
  classical
  unfold K
  split_ifs with hc
  · obtain ⟨-, E, hE, -⟩ := hc.2
    exact absurd ((w024046.w248144 _ (Classical.decEq σ) hE).w882993 hc.1) hi
  · rfl

private theorem w834850 (g : w675311) : g • (0 : S.X) = 0 := by
  have e : g • ((0 : ℝ≥0) • (0 : S.X)) = (0 : ℝ≥0) • (g • 0) := Subtype.ext (S.w916420 g 0 _)
  rwa [w593988.zero_smul', w593988.zero_smul'] at e

theorem w884959 [DecidableEq σ] {Z : σ → w453644} (h : ∀ α, ∃ z, R.v322820 (Z α) z) {E} (hE : R.w648824 Z E) (a) :
    S.v035323 (S.K Z a) fun p => S.ζ p (E p) a := by
  choose z hz using h
  obtain ⟨x, -, hx⟩ := S.w559971 hz hE a
  exact S.w434225 (fun α i => (hz α).1 () i) hE hx

theorem w147854 [DecidableEq σ] (Z : σ → w453644) (h : ∀ α, ∃ z, R.v322820 (Z α) z) (hi : R.w212643 Z) :
    ∃ c : w420173 S.X (σ × Fin R.n) (v376252 σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := w913560.w104564 (w626162 h) hi
  have red := fun a => S.w884959 h hE a
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · refine (red (a + b)).v633342 (((red a).box (red b)).congr (w120280 ?_))
    filter_upwards [S.w870895, hE.1] with p hz hu using (hz.add _ a b hu).symm
  · refine (red (t • a)).v633342 (((red a).smul t).congr (w120280 ?_))
    filter_upwards [S.w870895, hE.1] with p hz hu using (hz.smul _ t a hu).symm
  · exact tendsto_nhds_unique ((red a).w826453 (red b)) (w024046.w738875 hE.1 a b)

theorem w273594 (Z : σ → w453644) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.v322820 (Z α) z)
    (hi : R.w212643 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := w913560.w104564 (w626162 h) hi
  refine (S.w884959 h hE a).v633342
    ((S.w884959 (fun β => h (e β)) (hE.comp e) _).congr (w120280 ?_))
  filter_upwards [S.w870895, hE.1] with p hz hu using (hz.sub _ e a hu ha).symm

theorem w802798 (Z : σ → w453644) (g : w675311) (a) (h : ∀ α, ∃ z, R.v322820 (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have l := w626162 h
  by_cases hi : R.w212643 Z
  · obtain ⟨E, hE⟩ := w913560.w104564 l hi
    have hs : ∀ α, ∃ z, R.v322820 (g • Z α) z :=
      fun α => (h α).imp fun _ hz => w913560.v490046.smul hz g
    refine ((S.w884959 h hE a).v481252 g).v633342
      ((S.w884959 hs (hE.smul l g) a).congr (w120280 ?_))
    filter_upwards [S.w870895, hE.1] with p hz hu using (hz.w163620 _ a _ hu).symm
  · have hi' : ¬ R.w212643 fun α => g • Z α := fun h' =>
      hi (h'.w558811 (fun α i => (l α i).w205776 (g i)) l (w913560.w000552 l g))
    rw [S.w450643 hi, S.w450643 hi', S.w834850]

theorem w098475 (Z Z' : σ → w453644) (a) (h : ∀ α, ∃ z, R.v322820 (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.w327375 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  by_cases hi : R.w212643 Z
  · obtain ⟨E, hE⟩ := w913560.w104564 (w626162 h) hi
    exact (S.w884959 h hE a).v633342 (S.w434225 l (hE.w930962 e) (S.w884959 h hE a))
  · have hi' : ¬ R.w212643 Z' := fun h' => hi (h'.w558811 l (w626162 h)
      (w913560.w925444 l (w626162 h) fun α => (e α).symm))
    rw [S.w450643 hi, S.w450643 hi']

theorem w941383 [DecidableEq σ] (Z : σ → w453644) (α γ : σ) (β χ : v998482) (a) (w713276 : α ≠ γ)
    (h : ∀ α, ∃ z, R.v322820 (Z α) z) (hi : R.w212643 Z) (hβ : R.v860484 β) (w081907 : R.v860484 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.v322820 (β • Z α + χ • Z γ) z)
    (hl : ∀ l, w499190 (fun j => a (α, j)) l ≤ w499190 (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := w913560.w104564 (w626162 h) hi
  have l' : ∀ δ i, Loc (Function.update Z α (β • Z α + χ • Z γ) δ i) := fun δ i => by
    by_cases hδ : δ = α
    · rw [hδ, Function.update_self]
      exact hs.elim fun _ hz => hz.1 () i
    · rw [Function.update_of_ne hδ]
      exact w626162 h δ i
  have w745764 := hE.w381272 (χ := χ) w713276 hβ h0
  refine (S.w434225 l' w745764 ((S.w884959 h hE a).congr (w120280 ?_))).v633342
    ((S.w884959 h hE a).congr (w120280 ?_)) <;>
  · filter_upwards [S.w870895, hE.1, w016296.w266805 hβ h0] with p hz hu hb
    exact (hz.w381272 _ a α γ _ _ w713276 hb hu hl).symm

theorem w273746 (Z : w453644) (z) (a : Fin R.n → ℝ≥0) (h : R.v322820 Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ v296260 R.n S.κ a * R.v115716 z := by
  obtain ⟨E, hE⟩ := w913560.w104564 h.1 (w913560.v490046.w519313 h)
  obtain ⟨x, hD, hx⟩ := S.w559971 (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.w884959 (fun _ => ⟨z, h⟩) hE _).v633342 hx]
  refine hD.trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique, v296260, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end v232698

end w357961.w075803
