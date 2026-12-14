module
public import P.M12591
public import P.M47365
public import P.M05796
public import P.M34549

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w959719
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

private theorem w477839 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (a b : ι → X) (f : ι → ℝ) (c : ℝ) :
    ∀ l : List ι, (∀ i ∈ l, dist (a i) (b i) ≤ f i + c) →
      dist ((l.map a).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * c := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons i l ih =>
    intro hl
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons,
      List.length_cons]
    have h1 := hl i List.mem_cons_self
    have h2 := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine (w357961.w903466.w933315 _ _ _ _).trans ?_
    push_cast
    linarith

theorem w531851 {ι : Type} (l : List ι) {N : ℕ} (hl : l.length ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (f : ι → ℝ) (ω : v052466) (hω : w.w231743 ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ l, (x i).v463997 = 0) (hx : ∀ i ∈ l, w.v090508 (x i) R₀ B₀ (f i))
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (w254653 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.w809109 * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.v090508 ((l.map x).foldr (· ⊞₂ ·) 0) (2 * S) (N * B₀ + w.w809109 * N * S * Real.log (2 * S / e₀))
        ((l.map f).sum + 20 * N * e₀) ∧
      ω.w953472 e₁ fun P => dist (w.v040221 P ((l.map x).foldr (· ⊞₂ ·) 0))
        ((l.map fun i => w.v040221 P (x i)).foldr (· ⊞₂ ·) 0) ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, w423438⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + w.w809109 * N * S * Real.log (2 * S / e₀) with w736681
  set m := w.w809109 * S * Real.log (2 * S / e₀) with w358442
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w336675 : (1 : ℝ) ≤ w.w809109 := w110546.trans w.w284840
  have w595136 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w128625 : (0 : ℝ) < N := by linarith
  have w578794 : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have w992174 : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have w751008 : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) w128625.le
  have w376869 : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos w128625 2)
  have hK : 0 < K := by rw [w423438]; exact div_pos (pow_pos he₁ 2) w376869
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg (by linarith) hS0.le)
    (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have w152520 : 0 ≤ H := by
    have : (N : ℝ) * m = w.w809109 * N * S * Real.log (2 * S / e₀) := by rw [w358442]; ring
    rw [w736681]; nlinarith
  have hex : ∀ i, ∃ y : w.W.M.F, i ∈ l → (w.w152852 y ∧ w510657 y e₀ (R₀ + 2 * e₀) ∧ w.v319926 y ≤ B₀ ∧
      |y.v463997| ≤ 2 * e₀ ∧ dist y (x i) ≤ f i + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ l
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.w533790 (hx i hi) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hcard : (l.length : ℝ) ≤ N := by exact_mod_cast hl
  have hlen0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hle : (l.length : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hcard he₀.le
  have hNe : (0 : ℝ) ≤ N * e₀ := mul_nonneg w128625.le he₀.le
  obtain ⟨w387513, w117776, w957154, w631149, -, w567944⟩ := w.w069898 ω hω z z (H := H) (K := K)
    (m := m) (B₀ := B₀) (e₀ := e₀) he₀ w992174 hR₁ w751008 hK rfl (le_of_eq (by rw [w736681, w358442]; ring)) l hl
    fun i hi => ⟨(hz i hi).1, (hz i hi).2.1, (hz i hi).2.2.1, (hz i hi).2.2.2.1, by
      rw [dist_self]; linarith⟩
  have w437781 : dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) ≤
      (l.map f).sum + l.length * (2 * e₀) :=
    w477839 z x f (2 * e₀) l fun i hi => (hz i hi).2.2.2.2
  refine ⟨⟨((l.map z).foldr (· ⊞₂ ·) 0).w219048, ?_, ?_⟩, ?_⟩
  · have hr : w032032 ((l.map z).foldr (· ⊞₂ ·) 0) (l.length * (R₀ + 2 * e₀)) := by
      unfold w510657 at w117776
      unfold w032032
      exact ⟨w117776.2.1, w117776.2.2⟩
    refine (Ext.IsRat.w219048 w387513 hr).mono ?_ ?_
    · have h1 : (l.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) w751008
      have h2 : (l.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (l.length : ℝ) * (B₀ + m) := w957154
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [w736681, w358442]; ring
  · calc _ ≤ dist ((l.map z).foldr (· ⊞₂ ·) 0).w219048 ((l.map z).foldr (· ⊞₂ ·) 0) +
          dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
      _ ≤ l.length * (2 * e₀) + ((l.map f).sum + l.length * (2 * e₀)) := by
          refine add_le_add ?_ w437781
          have w749115 : w357961.v296260 (w.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact w.W.mass
          rw [v645675.w979750 w749115]
          exact w631149
      _ ≤ (l.map f).sum + 20 * N * e₀ := by nlinarith
  · have w977415 : √(8 * S * K) = e₁ / N := by
      rw [w423438, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', w128625.ne']]
      exact Real.sqrt_sq (div_pos he₁ w128625).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have w531659 : (l.length : ℝ) * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ)) ≤ e₁ := by
      have w007448 : 0 < K * ω.Λ := mul_pos hK ω.w077387
      refine le_trans (mul_le_mul_of_nonneg_right hcard
        (div_nonneg (mul_nonneg (by linarith) w152520) w007448.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ w007448, w423438,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ w376869]
      have : (N : ℝ) * ((Fintype.card w.D : ℝ) * H) * (8 * S * N ^ 2) =
          (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * H) := by ring
      rw [this]
      linarith
    refine v052466.w953472.mono ω w567944 w531659 fun P _ hP => ?_
    have h1 : dist (w.v040221 P ((l.map x).foldr (· ⊞₂ ·) 0)) (w.v040221 P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤
        (l.map f).sum + l.length * (2 * e₀) := by
      refine (w.w412318 P _ _).trans ?_
      rw [dist_comm]
      exact w437781
    have h3 : dist ((l.map fun i => w.v040221 P (z i)).foldr (· ⊞₂ ·) 0)
        ((l.map fun i => w.v040221 P (x i)).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * (2 * e₀) :=
      w477839 (fun i => w.v040221 P (z i)) (fun i => w.v040221 P (x i)) f (2 * e₀) l
        fun i hi => (w.w412318 P _ _).trans (hz i hi).2.2.2.2
    have h4 : (l.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (l.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ w128625).le
        _ = e₁ := by field_simp
    rw [w977415] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.v040221 P ((l.map z).foldr (· ⊞₂ ·) 0))
          ((l.map fun i => w.v040221 P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ ((l.map f).sum + l.length * (2 * e₀)) + l.length * (e₁ / N) +
          ((l.map f).sum + l.length * (2 * e₀)) := add_le_add (add_le_add h1 hP) h3
      _ ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by nlinarith

end w883580.Field.v690086.w959719
