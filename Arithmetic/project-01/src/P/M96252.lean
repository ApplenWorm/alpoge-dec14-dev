module
public import P.M90199
public import P.M35996
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 Fintype
open scoped Nat

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x :=
  let ⟨H, hH, hb, hz⟩ := hx
  ⟨H, hH, ((w951798 _ Empty g g' H 0).1 h hb), hz⟩

theorem w654569 : w891841 := by
  intro G G' hGG' hS E g ι κ μ _ _ _ w v hw w573381 hκ
  classical
  obtain ⟨⟨-, -, -, -, w362630, w951566, -⟩, -⟩ := hS
  have hG : w767388 G := hGG'.1
  have w839725 : g ≤ G g := (hG.v269580 g).le
  obtain ⟨b, hbv, w477261, hind⟩ := exists_linearIndependent (gen w) (Set.range v)
  have : Finite b := (Set.finite_range v).subset hbv
  let : Fintype b := Fintype.ofFinite b
  choose pre hpre using fun x : b => hbv x.2
  have w852523 : card b ≤ card (κ × μ) :=
    card_le_of_injective pre fun x x' hx => Subtype.ext (by rw [← hpre x, ← hpre x', hx])
  have hz : E.w889322 g (Subtype.val : b → E.K) :=
    ⟨w573381.1, w852523.trans w573381.2.1, fun x => by rw [← hpre x]; exact w573381.2.2 _⟩
  have hmem : ∀ p, v p ∈ Submodule.span (gen w) (Set.range (Subtype.val : b → E.K)) := fun p => by
    rw [Subtype.range_coe, w477261]
    exact Submodule.subset_span ⟨p, rfl⟩
  choose c hc w144612 using fun p => w951566 E g ι b w Subtype.val (v p) hw hz (w573381.2.2 p) (hmem p)
  have hwG : E.w889322 (G g) w :=
    ⟨hw.1.trans w839725, hw.2.1.trans w839725, fun l => w968506 w839725 (hw.2.2 l)⟩
  choose P Q hP hQ w307765 hPQ using fun p t => w362630 E (G g) ι w (c p t) hwG (hc p t).2 (hc p t).1
  let row : μ → b → κ → MvPolynomial ι ℤ := fun s t j =>
    ∏ j' : κ, if j' = j then P (j', s) t else Q (j', s) t
  have w908846 : ∀ s t j, aeval w (row s t j) = c (j, s) t * ∏ j' : κ, aeval w (Q (j', s) t) := by
    intro s t j
    have hj : ∀ j', aeval w (if j' = j then P (j', s) t else Q (j', s) t) =
        (if j' = j then c (j, s) t else 1) * aeval w (Q (j', s) t) := by
      intro j'
      split_ifs with h
      · subst h
        rw [← hPQ, mul_comm]
      · rw [one_mul]
    simp only [row, map_prod, hj]
    rw [Finset.prod_mul_distrib]
    simp
  have hD : ∀ s t, ∏ j' : κ, aeval w (Q (j', s) t) ≠ 0 := fun s t =>
    Finset.prod_ne_zero_iff.2 fun j' _ => w307765 _ _
  let e := Fintype.equivFin (μ × b)
  refine ⟨card (μ × b), Matrix.of fun i j => row (e.symm i).1 (e.symm i).2 j,
    ⟨?_, fun i j => ?_⟩, ?_⟩
  ·
    have w926297 : g + g * g + g ≤ G g := by
      refine le_trans ?_ (hG.2 g)
      calc g + g * g + g ≤ (g + 2) ^ 2 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hrows : card μ * card b ≤ g * g := by
      rcases Nat.eq_zero_or_pos (card κ) with h0 | h0
      · have : card b = 0 := by
          have := w852523
          rw [card_prod, h0, zero_mul] at this
          omega
        simp [this]
      · have h1 : card μ ≤ g := le_trans (Nat.le_mul_of_pos_left _ h0) (card_prod κ μ ▸ w573381.2.1)
        exact Nat.mul_le_mul h1 (w852523.trans w573381.2.1)
    have : card ι + card (Fin (card (μ × b))) + card κ ≤ g + g * g + g := by
      rw [card_fin, card_prod]
      have := hw.2.1
      omega
    exact hGG'.le (i := 1) (this.trans w926297) (by norm_num)
  ·
    have hb : v992012 (card κ * G (G g)) (row (e.symm i).1 (e.symm i).2 j) :=
      ((w951798 ι κ (G (G g)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun j' _ => by
        split_ifs
        exacts [hP _ _, hQ _ _]).2
    refine (w951798 ι κ _ _ _ 0).1 (hGG'.le (i := 3) ?_ (by norm_num)) hb
    exact hG.v904578 (i := 2) (hκ.trans (hG.w016201 2 g)) le_rfl
  ·
    intro a ha
    have hsum : ∀ s t, ∑ j, a j * c (j, s) t ∈ gen w := fun s t =>
      sum_mem fun j _ => mul_mem (ha j) (hc (j, s) t).1
    have hlhs : ∀ s, ∑ j, a j * v (j, s) = ∑ t : b, (∑ j, a j * c (j, s) t) * t := by
      intro s
      simp_rw [w144612, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hA : ∀ s t, ∑ j, aeval w (row s t j) * a j =
        (∏ j' : κ, aeval w (Q (j', s) t)) * ∑ j, a j * c (j, s) t := by
      intro s t
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [w908846]; ring
    constructor
    · intro h i
      have w579418 := Fintype.linearIndependent_iff.1 hind (fun t => ⟨_, hsum (e.symm i).1 t⟩) (by
        simp only [IntermediateField.smul_def, smul_eq_mul]
        rw [← hlhs]
        exact h _) (e.symm i).2
      simp only [Matrix.of_apply]
      rw [hA, show ∑ j, a j * c (j, (e.symm i).1) (e.symm i).2 = 0 from
        congrArg Subtype.val w579418, mul_zero]
    · intro h s
      rw [hlhs]
      refine Finset.sum_eq_zero fun t _ => ?_
      have h' := h (e (s, t))
      simp only [Matrix.of_apply, Equiv.symm_apply_apply] at h'
      rw [hA] at h'
      rw [(mul_eq_zero.1 h').resolve_left (hD s t), zero_mul]

end w439130.w364882
