module

public import P.M91504
public import P.M99929
public import P.M01237
public import P.M13864
public import P.M49432
public import P.M86260
public import P.M09036
public import P.M11702
public import P.M26091

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w155638
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem w572904 {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L} (S : w379801 h c p) (g : w354531 v642603)
    (y : h.W.M.F) : S.v040221 (g • y) = g • S.v040221 y := by
  refine w560912.w014939 (D := Set.univ) dense_univ fun a _ => ?_
  show (w560912.v470658 _ _ _ _).step a = (w322504.w842033 (S.w399316.hom g) (S.w399316.w553964 g Unit) (w560912.v470658 _ _ _ _)).step a
  rw [w560912.w040377, w058570.v050755, w058570.w372066, w322504.w829031, w560912.w040377]
  exact S.w009409 g (y.step a)

private theorem w887994 {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L} (S : w379801 h c p) (g : w354531 v642603)
    (z : S.R.F) : w225675 (g • z) = w225675 z := by
  have h0 : g • (0 : S.R.F) = 0 := w322504.w608777 (S.w399316.hom g) (S.w399316.w553964 g Unit)
  unfold w225675
  conv_lhs => rw [← h0]
  exact _root_.dist_smul g z 0

private theorem w705062 {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L} (S : w379801 h c p) (g : w354531 v642603)
    (z z' : S.R.F) : w530770 (g • z) (g • z') = w530770 z z' := by
  unfold w530770
  rw [w887994, w887994, _root_.dist_smul]

omit [NumberField L] [IsGalois ℚ L] in
private theorem w213165 (A : w058570 L) {σ : Type} (g : w354531 v642603) (s : Finset σ) (u : σ → A.M.F) :
    g • w381257 s u = w381257 s fun i => g • u i := by
  unfold w381257
  induction s.toList with
  | nil => simp only [List.map_nil, List.foldr_nil]; rw [w058570.v050755, w058570.w396783]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [w058570.v050755, w058570.w648701, ← w058570.v050755, ← w058570.v050755, ih]

open Classical in
theorem w727026 (hH : v690086.w416668 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r₁ F → E.v524605 m r₂ F' → E.w431501 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.v886155 m (r₁ + r₂) Q →
      E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, w668408 E.w E.sc m (q z)) → E.w295295 X → j₁ < E.w646443 → j₂ < E.w646443 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    (E.w.w425505 1 (X x) fun o => (0 : 𝓞 L) * E.w.w623945 1 (X y) o) = X x ∧ ∀ u : 𝓞 L,
      w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q (Function.update X x (E.w.w425505 1 (X x) fun o => u * E.w.w623945 1 (X y) o)))) = w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) ∧
      w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q (Function.update X x (E.w.w425505 1 (X x) fun o => u * E.w.w623945 1 (X y) o)))) = w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X)) ∧
      w530770 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q (Function.update X x (E.w.w425505 1 (X x) fun o => u * E.w.w623945 1 (X y) o)))) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q (Function.update X x (E.w.w425505 1 (X x) fun o => u * E.w.w623945 1 (X y) o)))) =
        w530770 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X)) := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ hm1 _ hmn _ hF hF' _ hxy _ _ ht _ _ _ _ _ _ w223311 w513829 _ _
    _ _ _
  refine ⟨?_, fun u => ?_⟩
  · funext o
    simp only [zero_mul, w251105, w757679, add_zero]
  let b := E.w.v072991 1
  let Φ : (∀ z, w778835 E.w.D (q z)) ≃ (∀ z, w778835 E.w.D (q z)) :=
    { toFun := fun v => Function.update v x (v x + w909024 b (q x) (u * w136914 b (v y)))
      invFun := fun v => Function.update v x (v x - w909024 b (q x) (u * w136914 b (v y)))
      left_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz]
      right_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz] }
  set X' := Function.update X x (E.w.w425505 1 (X x) fun o => u * E.w.w623945 1 (X y) o) with hX'
  have hW : (fun o z => X' z o) = fun o => Φ (fun z => X z o) := by
    funext o z
    by_cases hz : z = x
    · subst hz; simp [X', Φ, w251105, b]
    · simp [X', Φ, Function.update_of_ne hz]
  have hJ' : w369767 (fun o z => X' z o) := by
    rw [hW]; exact w063112.w523873 w513829 Φ
  obtain ⟨g, hg⟩ := w369767.conj w513829 hJ'
  have w101753 : ∀ z, w205776 g (X z) = X' z := fun z => by
    funext o
    exact congrFun (congrFun hg o) z
  have hU : ∀ z, w369767 (X z) := (w834876.1 w513829).1
  have hsum : ∀ a : ι → w354910 L, (∀ z, w733139 E.w E.sc E.w229224 E.B m (a z)) → E.w158919 a q X' = g • E.w158919 a q X := by
    intro a ha
    unfold w541013.w158919
    rw [w213165]
    congr 1
    funext z
    rw [← w101753 z]
    exact (E.ℛ.eqv (ha z) (w223311 z) g (X z) (hU z)).symm
  have w123776 : ∀ f : w263970 L, (∀ τ j, f τ j ≤ m) → w733139 E.w E.sc E.w229224 E.B m (E.v500975 f) := fun f hf =>
    ⟨hm1, hmn, E.g, E.w654594, E.w989337, w481474.w680212 E hf⟩
  have h1 := hsum (fun z => E.v500975 (F (t z).1)) fun z => w123776 _ (hF.2.2 _ (ht z).1)
  have h2 := hsum (fun z => E.v500975 (F' (t z).2)) fun z => w123776 _ (hF'.2.2 _ (ht z).2)
  rw [h1, h2, w572904, w572904, w887994, w887994, w705062]
  exact ⟨rfl, rfl, rfl⟩

end w920300.w541013.w155638

end
