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
  have both := S.w870895.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact w120280 (both.mono fun p hp => (w483902 hp.1 hp.2.1).trans (w483902 hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((w120280 (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (w433596 ha hb)).trans
      (w120280 (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((w120280 (both.mono fun p hp => w453227 hp.1 hp.2.1 q t)).trans
      (w223233 (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (w120280 (both.mono fun p hp => (w453227 hp.1 hp.2.2 q t).symm))

private theorem w136935 [DecidableEq σ] {Z : σ → w453644} {E} (hE : R.w648824 Z E) {x : S.X} {a}
    (h : S.v035323 x fun p => S.ζ p (E p) a) (g : w675311) :
    S.v035323 (g • x) fun p => S.ζ p (fun α => w205776 (g p.1) (E p α)) a :=
  (h.v481252 g).congr (w120280 ((S.w870895.and hE.1).mono fun p hp => hp.1.w163620 _ a (g p.1) hp.2))

theorem w312020 {Z : w453644} {z} (h : R.v322820 Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.v115716 z ∧
    ∀ E, R.w648824 (fun _ : Unit => Z) E → S.v035323 x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, w305471⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := w841282 adm hat.1 w305471
  obtain ⟨g, hg⟩ := w913560.w334142 hL.1 h.1 (w913560.v490046.w456177 hL h)
  refine ⟨g • x, (S.w071747 g x).trans_le ((S.w579976 rep).trans height), fun E hE => ?_⟩
  exact (S.w136935 hat ⟨y, rep, w305471⟩ g).congr (S.w680685 ((hat.smul hL.1 g).w930962 hg) hE _)

private theorem w559971 [DecidableEq σ] {Z : σ → w453644} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.v322820 (Z α) (z α)) {E} (hE : R.w648824 Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.v115716 (z q.1)) ∧ S.v035323 x fun p => S.ζ p (E p) a := by
  have both := S.w870895.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, w156057.congr (w120280 (both.mono fun p hp => (w483902 hp.1 hp.2).symm))⟩
    simpa using (S.w179796 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, w949345⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.w417725 x y).trans ((add_le_add hx hy).trans_eq ?_),
      (w949345.box ry).congr (w120280 (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, w949345⟩ := S.w312020 (h q.1) q.2
    refine ⟨t • x, ?_, ((w949345 _ (hE.comp (only q.1))).smul t).congr (w120280 (both.mono fun p hp => ?_))⟩
    · rw [S.w179796, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← w453227 hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]

omit [Fintype σ] in
private theorem w626162 {Z : σ → w453644} (h : ∀ α, ∃ z, R.v322820 (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i

theorem w884959 [DecidableEq σ] {Z : σ → w453644} (h : ∀ α, ∃ z, R.v322820 (Z α) z) {E} (hE : R.w648824 Z E) (a) :
    S.v035323 (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.w559971 (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', w745764, red⟩ := good.2.choose_spec
    exact red.congr (S.w680685 (w248144 _ _ w745764) hE a)
  · exact absurd ⟨w626162 h, x, E, w248144 _ _ hE, hx⟩ good

private theorem w450643 {Z : σ → w453644} (hi : ¬ R.w212643 Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@w913560.w648824.w882993 _ _ _ (_) _ _ hE l)

theorem w147854 [DecidableEq σ] (Z : σ → w453644) (h : ∀ α, ∃ z, R.v322820 (Z α) z) (hi : R.w212643 Z) :
    ∃ c : w420173 S.X (σ × Fin R.n) (v376252 σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := w913560.w104564 (w626162 h) hi
  have both := S.w870895.and hE.1
  have red := S.w884959 h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (w120280 (both.mono fun p hp => hp.1.add _ a b hp.2))).v633342
      ((red a).box (red b))
  · exact ((red _).congr (w120280 (both.mono fun p hp => hp.1.smul _ t a hp.2))).v633342 ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).w826453 (red b)) (w738875 hE.1 a b)
theorem w273594 (Z : σ → w453644) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.v322820 (Z α) z)
    (hi : R.w212643 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := w913560.w104564 (w626162 h) hi
  exact ((S.w884959 h hE a).congr (w120280 ((S.w870895.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).v633342 (S.w884959 (fun β => h (e β)) (hE.comp e) _)
theorem w802798 (Z : σ → w453644) (g : w675311) (a) (h : ∀ α, ∃ z, R.v322820 (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.v322820 (g • Z α) z := fun α => (h α).imp fun z hz => w913560.v490046.smul hz g
  by_cases hi : R.w212643 Z
  · obtain ⟨E, hE⟩ := w913560.w104564 (w626162 h) hi
    exact (S.w136935 hE (S.w884959 h hE a) g).v633342 (S.w884959 h' (hE.smul (w626162 h) g) a)
  · rw [S.w450643 hi, S.w450643 fun hi' => hi
      (hi'.w558811 (w626162 h') (w626162 h) (w913560.w000552 (w626162 h) g))]
    have zero : S.w415434 g 0 = 0 := by simpa only [w903466.zero_smul'] using S.w916420 g 0 0
    exact Subtype.ext zero
theorem w098475 (Z Z' : σ → w453644) (a) (h : ∀ α, ∃ z, R.v322820 (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.w327375 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.v322820 (Z' α) z := fun α => (h α).imp fun z hz =>
    w913560.v490046.w558811 hz (fun _ => l α) (w913560.w925444 hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.w212643 Z
  · obtain ⟨E, hE⟩ := w913560.w104564 (w626162 h) hi
    exact (S.w884959 h hE a).v633342 (S.w884959 h' (hE.w930962 e) a)
  · rw [S.w450643 hi, S.w450643 fun hi' => hi
      (hi'.w558811 l (w626162 h) (w913560.w925444 (w626162 h) l e).symm)]
theorem w941383 [DecidableEq σ] (Z : σ → w453644) (α γ : σ) (β χ : v998482) (a) (w713276 : α ≠ γ)
    (h : ∀ α, ∃ z, R.v322820 (Z α) z) (hi : R.w212643 Z) (hβ : R.v860484 β) (w081907 : R.v860484 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.v322820 (β • Z α + χ • Z γ) z)
    (hl : ∀ l, w499190 (fun j => a (α, j)) l ≤ w499190 (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := w913560.w104564 (w626162 h) hi
  have h' : ∀ δ, ∃ z, R.v322820 (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.w884959 h' (hE.w381272 w713276 hβ h0) a).congr (w120280 ?_)).v633342 (S.w884959 h hE a)
  filter_upwards [S.w870895, hE.1, w016296.w266805 hβ h0] with p hζ hu unit using hζ.w381272 _ a α γ _ _ w713276 unit hu hl
theorem w273746 (Z : w453644) (z) (a : Fin R.n → ℝ≥0) (h : R.v322820 Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ v296260 R.n S.κ a * R.v115716 z := by
  obtain ⟨E, hE⟩ := w913560.w104564 h.1 (w913560.v490046.w519313 h)
  obtain ⟨x, hx, red⟩ := S.w559971 (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.w884959 (fun _ => ⟨z, h⟩) hE _).v633342 red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, v296260, Finset.sum_mul, mul_assoc]
end v232698

end w357961.w075803
