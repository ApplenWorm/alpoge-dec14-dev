import P.M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem w061227 {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) :
    swap (H.map (mapRingHom j)) = (swap H).map (mapRingHom j) := by
  induction H using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
    | monomial m r => simp only [map_monomial, coe_mapRingHom, Bivariate.swap_monomial_monomial]

private theorem w850959 {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) (v : L) :
    v892529 (H.map (mapRingHom j)) (j v) = (v892529 H v).map j := by
  ext n
  simp [v892529, eval_map]

private theorem v992182 {L : Type} [Field L] (j : L →+* w340002) (H : L[X][X]) (v : L)
    (h : ∀ y ∈ w715738 (H.map (mapRingHom j)) (j v), y ∈ j.range) :
    (v892529 H v).Splits ∧ ∀ r ∈ w715738 H v, j r ∈ w715738 (H.map (mapRingHom j)) (j v) := by
  unfold w715738 at h ⊢
  rw [w850959] at h ⊢
  have hs : (v892529 H v).Splits := (IsAlgClosed.splits _).of_splits_map j fun a ha => h a (Multiset.mem_toFinset.2 ha)
  refine ⟨hs, fun r hr => ?_⟩
  rw [Multiset.mem_toFinset, hs.roots_map_of_injective j.injective]
  exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.1 hr)

theorem w995643 : w662372 := by
  intro G V n
  have main : ∀ V : Finset w340002, ∃ Y : Finset w340002, ∀ (L : Type) [Field L] (j : L →+* w340002), (∀ y ∈ Y, y ∈ j.range) →
      ∀ H : L[X][X], H.map (mapRingHom j) = G → ∀ v, j v ∈ V → w262278 H n v := by
    induction n with
    | zero => exact fun V => ⟨∅, fun _ _ _ _ H _ v _ => w784912 H v⟩
    | succ n ih =>
      intro V
      obtain ⟨Y, hY⟩ := ih (V.biUnion (w715738 G) ∪ V.biUnion (w715738 (swap G)))
      refine ⟨Y ∪ (V.biUnion (w715738 G) ∪ V.biUnion (w715738 (swap G))), fun L _ j hj H hH v w573381 => ?_⟩
      have w837062 : (swap H).map (mapRingHom j) = swap G := by rw [← w061227, hH]
      have m₁ : ∀ y ∈ w715738 G (j v), y ∈ V.biUnion (w715738 G) ∪ V.biUnion (w715738 (swap G)) := fun y hy =>
        mem_union_left _ (mem_biUnion.2 ⟨_, w573381, hy⟩)
      have m₂ : ∀ y ∈ w715738 (swap G) (j v), y ∈ V.biUnion (w715738 G) ∪ V.biUnion (w715738 (swap G)) := fun y hy =>
        mem_union_right _ (mem_biUnion.2 ⟨_, w573381, hy⟩)
      obtain ⟨a₁, a₂⟩ := v992182 j H v (by rw [hH]; exact fun y hy => hj y (mem_union_right _ (m₁ y hy)))
      obtain ⟨b₁, b₂⟩ := v992182 j (swap H) v (by rw [w837062]; exact fun y hy => hj y (mem_union_right _ (m₂ y hy)))
      rw [hH] at a₂
      rw [w837062] at b₂
      have := hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH
      exact (w156664 H n v).2 ⟨a₁, b₁, fun r hr => this r (m₁ _ (a₂ r hr)), fun r hr => this r (m₂ _ (b₂ r hr))⟩
  obtain ⟨Y, hY⟩ := main V
  refine ⟨Y ∪ G.support.biUnion fun a => (G.coeff a).support.image (G.coeff a).coeff, fun L _ j hj => ?_⟩
  obtain ⟨H, hH⟩ : G ∈ lifts (mapRingHom j) := by
    rw [lifts_iff_coeff_lifts]
    intro a
    have : G.coeff a ∈ lifts j := by
      rw [lifts_iff_coeff_lifts]
      intro b
      by_cases h : (G.coeff a).coeff b = 0
      · exact ⟨0, by rw [h, map_zero]⟩
      · exact hj _ (mem_union_right _ (mem_biUnion.2 ⟨a, mem_support_iff.2 fun h' => h (by rw [h', coeff_zero]),
          mem_image.2 ⟨b, mem_support_iff.2 h, rfl⟩⟩))
    exact this
  exact ⟨H, hH, hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH⟩

theorem v233583 : w050044 → v532899 → w649985 → w670005 → w662372 → v870906 := by
  intro w605979 s1 s2 w089285 w995643 K _ _ σ σ' P U X t hD hU hT hS
  have hm := P.w078760
  by_cases hX : P.m + 1 ≤ X.card
  swap
  · refine ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, ?_, fun x hx => absurd hx (notMem_empty x)⟩
    have hM' : 0 < P.M' := lt_of_lt_of_le (by have := P.hQ; have := P.hD; positivity) P.hM'
    have hN : 0 < P.N := lt_of_lt_of_le (by positivity) P.hN
    have : 2 * P.m ≤ 2 * P.m * P.N := Nat.le_mul_of_pos_right _ hN
    omega
  have mk : ∀ Y : Finset w340002, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* w340002) (S : v232698 K L),
      (∀ y ∈ Y, y ∈ j.range) ∧ S.P = P ∧ S.X = X ∧ S.t = t ∧ (∀ x, j (S.s x) = σ x) ∧ ∀ x, j (S.s' x) = σ' x := by
    intro Y
    obtain ⟨L, _, _, j, s, s', hs, hs', hY, Λ, hΛ⟩ := hT Y
    obtain ⟨A, hA⟩ := hS L s
    obtain ⟨A', hA'⟩ := hS L s'
    have w828684 : (0 : ℝ) < P.Q := by exact_mod_cast P.hQ
    refine ⟨L, inferInstance, inferInstance, j, ⟨P, U * finrank ℚ L, s, s', Λ, A, A', X, t, hD,
      le_mul_of_one_le_left (Nat.cast_nonneg _) hU, ?_, hX, hA, hA'⟩, hY, rfl, rfl, rfl,
      fun x => DFunLike.congr_fun hs x, fun x => DFunLike.congr_fun hs' x⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ w828684] at hΛ
    linarith
  have w053718 : ∀ (L : Type) [Field L] (j : L →+* w340002) (H : L[X][X]) (x y : L),
      ev (H.map (mapRingHom j)) (j x, j y) = 0 ↔ ev H (x, y) = 0 := fun L _ j H x y => by
    simp only [ev, map_mapRingHom_evalEval, map_eq_zero]
  have inj : ∀ (L : Type) [Field L] (j : L →+* w340002), Function.Injective (mapRingHom j) := fun L _ j =>
    Polynomial.map_injective j j.injective
  have w518292 : ∀ (L : Type) [Field L] (j : L →+* w340002) (H : L[X][X]),
      H.map (mapRingHom j) ∈ box P.m P.m ↔ H ∈ box P.m P.m := fun L _ j H => by
    rw [(w605979 w340002 P.m P.m 0 0 _ 0).2.2.2.2.2.1, (w605979 L P.m P.m 0 0 _ 0).2.2.2.2.2.1,
      natDegree_map_eq_of_injective (inj L j)]
    simp only [coeff_map, coe_mapRingHom, natDegree_map]
  obtain ⟨L₁, _, _, j₁, S₁, -, rfl, rfl, rfl, k₁, k₁'⟩ := mk ∅
  obtain ⟨τ, A, hA⟩ := s1 K L₁ S₁
  obtain ⟨w385834, h0, hb, w573381⟩ := s2 K L₁ S₁ τ A hA
  obtain ⟨Y, hY⟩ := w995643 (w385834.map (mapRingHom j₁)) (S₁.X.image σ ∪ S₁.X.image σ') (2 * S₁.P.m + 2)
  obtain ⟨L, _, _, j, S, hj, w188036, w417174, w368920, k, k'⟩ := mk Y
  obtain ⟨H, hH, w845670⟩ := hY L j hj
  have tr : ∀ x, ev w385834 (S₁.v201174 x) = 0 → ev H (S.v201174 x) = 0 := fun x h => by
    refine (w053718 L j H _ _).1 ?_
    rw [hH, k, k', ← k₁, ← k₁']
    exact (w053718 L₁ j₁ w385834 _ _).2 h
  have hp : S.v818032 H := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro rfl
      exact (Polynomial.map_ne_zero_iff (inj L₁ j₁)).2 h0 (by rw [← hH, Polynomial.map_zero])
    · rw [w188036, ← w518292 L j, hH, w518292]; exact hb
    · rw [w417174, w368920]; exact fun x hx => ⟨tr _ (w573381 x hx).1, tr _ (w573381 x hx).2⟩
    · rw [w417174, w188036]
      exact fun x hx => ⟨w845670 _ (by rw [k]; exact mem_union_left _ (mem_image_of_mem _ hx)),
        w845670 _ (by rw [k']; exact mem_union_right _ (mem_image_of_mem _ hx))⟩
  obtain ⟨a, b, c, e, w713276, X', hX', hc, hr⟩ := w089285 K L S H hp
  · rw [w188036, w417174] at hc
    rw [w417174] at hX'
    refine ⟨j a, j b, j c, j e, by simpa only [map_eq_zero] using w713276, X', hX', hc, fun x hx => ?_⟩
    have := congrArg j (hr x hx)
    simpa only [map_add, map_mul, map_zero, k, k'] using this

end w018216.v568754
