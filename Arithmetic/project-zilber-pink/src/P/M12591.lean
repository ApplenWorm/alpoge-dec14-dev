module
public import P.M30483
public import P.M05796
public import P.M76719
public import P.M47365
public import P.M34549
public import P.M19620
public import P.M87564
public import P.M81169
public import P.M16394
public import P.M07926
public import P.M74183
public import P.M33830

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {sc : w816080}

private theorem w434364 {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, w521195 (y i)) : w521195 (w381257 s fun i => c i • y i) := by
  show w521195 ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0)
  have key : ∀ l : List ι, (∀ i ∈ l, w521195 (y i)) → w521195 ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.w175832
      exact w357961.w080701.w368836.w019281
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons]
      exact (Ext.w038301 w.tov166225.toExt).2.1 _ _ ((Ext.w038301 w.tov166225.toExt).2.2 _ _ (hl i List.mem_cons_self))
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

theorem w250156 {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (c : ι → ℝ≥0) (ω : v052466) (hω : w.w231743 ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ s, (x i).v463997 = 0) (hx : ∀ i ∈ s, w.v090508 (x i) R₀ B₀ e₀) (hc : ∀ i ∈ s, c i ≤ 1)
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (w254653 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.w809109 * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.v090508 (w381257 s fun i => c i • x i) (2 * S) (N * B₀ + w.w809109 * N * S * Real.log (2 * S / e₀))
        (20 * N * e₀) ∧
      ω.w953472 e₁ fun P => dist (w.v040221 P (w381257 s fun i => c i • x i)) (w381257 s fun i => c i • w.v040221 P (x i)) ≤
        20 * N * e₀ + e₁ := by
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
  have hex : ∀ i, ∃ y : w.W.M.F, i ∈ s → (w.w152852 y ∧ w510657 y e₀ (R₀ + 2 * e₀) ∧ w.v319926 y ≤ B₀ ∧
      |y.v463997| ≤ 2 * e₀ ∧ dist y (c i • x i) ≤ e₀ + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.w533790 (w.w933880 (hx i hi) (hc i hi) (by linarith)) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hlen : s.toList.length = s.card := Finset.length_toList s
  have hcard : (s.toList.length : ℝ) ≤ N := by rw [hlen]; exact_mod_cast hs
  have hlen0 : (0 : ℝ) ≤ s.toList.length := Nat.cast_nonneg _
  obtain ⟨w387513, w117776, w957154, w631149, w492105, w567944⟩ := w.w069898 ω hω z (fun i => c i • x i) (H := H) (K := K)
    (m := m) (B₀ := B₀) (e₀ := e₀) he₀ w992174 hR₁ w751008 hK rfl (le_of_eq (by rw [w736681, w358442]; ring)) s.toList
    (by rw [hlen]; exact hs) fun i hi => hz i (Finset.mem_toList.1 hi)
  refine ⟨⟨((s.toList.map z).foldr (· ⊞₂ ·) 0).w219048, ?_, ?_⟩, ?_⟩
  · have hr : w032032 ((s.toList.map z).foldr (· ⊞₂ ·) 0) (s.toList.length * (R₀ + 2 * e₀)) := by
      unfold w510657 at w117776
      unfold w032032
      exact ⟨w117776.2.1, w117776.2.2⟩
    refine (Ext.IsRat.w219048 w387513 hr).mono ?_ ?_
    · have h1 : (s.toList.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) w751008
      have h2 : (s.toList.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (s.toList.length : ℝ) * (B₀ + m) := w957154
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [w736681, w358442]; ring
  · calc _ ≤ dist ((s.toList.map z).foldr (· ⊞₂ ·) 0).w219048 ((s.toList.map z).foldr (· ⊞₂ ·) 0) +
          dist ((s.toList.map z).foldr (· ⊞₂ ·) 0) (w381257 s fun i => c i • x i) := dist_triangle _ _ _
      _ ≤ s.toList.length * (2 * e₀) + s.toList.length * (e₀ + 2 * e₀) := by
          refine add_le_add ?_ w492105
          have w749115 : w357961.v296260 (w.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact w.W.mass
          rw [v645675.w979750 w749115]
          exact w631149
      _ ≤ 20 * N * e₀ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]
  · have w977415 : √(8 * S * K) = e₁ / N := by
      rw [w423438, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', w128625.ne']]
      exact Real.sqrt_sq (div_pos he₁ w128625).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have w531659 : (s.toList.length : ℝ) * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ)) ≤ e₁ := by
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
    have h1 : dist (w.v040221 P (w381257 s fun i => c i • x i)) (w.v040221 P ((s.toList.map z).foldr (· ⊞₂ ·) 0)) ≤
        s.toList.length * (e₀ + 2 * e₀) := by
      refine (w.w412318 P _ _).trans ?_
      rw [dist_comm]
      exact w492105
    have h3 : dist ((s.toList.map fun i => w.v040221 P (z i)).foldr (· ⊞₂ ·) 0)
        (w381257 s fun i => c i • w.v040221 P (x i)) ≤ s.toList.length * (e₀ + 2 * e₀) := by
      show dist (w381257 s fun i => w.v040221 P (z i)) _ ≤ _
      refine (w121177 s _ _).trans ?_
      calc ∑ i ∈ s, dist (w.v040221 P (z i)) (c i • w.v040221 P (x i)) ≤ ∑ _i ∈ s, (e₀ + 2 * e₀) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← w.w048352]
            exact (w.w412318 P _ _).trans (hz i hi).2.2.2.2
        _ = s.toList.length * (e₀ + 2 * e₀) := by rw [Finset.sum_const, nsmul_eq_mul, hlen]
    have h4 : (s.toList.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (s.toList.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ w128625).le
        _ = e₁ := by field_simp
    rw [w977415] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.v040221 P ((s.toList.map z).foldr (· ⊞₂ ·) 0))
          ((s.toList.map fun i => w.v040221 P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ s.toList.length * (e₀ + 2 * e₀) + s.toList.length * (e₁ / N) + s.toList.length * (e₀ + 2 * e₀) :=
          add_le_add (add_le_add h1 hP) h3
      _ ≤ 20 * N * e₀ + e₁ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]

theorem w518522 {ω : v052466} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {R₀ B₀ e₀ τ ε₀ e₁ S : ℝ}
    (J : ∀ i, w.w223076 ω β q n (a i) R₀ B₀ e₀ τ ε₀) (hω : w.w231743 ω) (hε₀ : 0 ≤ ε₀)
    (ha : ∀ i ∈ s, w849085 n (a i)) (hc : ∀ i ∈ s, c i ≤ 1) (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀)
    (w254653 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.w809109 * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.w223076 ω β q n (fun m μ => ∑ i ∈ s, c i * a i m μ) (2 * S)
        (N * B₀ + w.w809109 * N * S * Real.log (2 * S / e₀)) (30 * N * e₀ + e₁) τ (N * ε₀ + e₁),
      ∀ X, J'.Y X = w381257 s fun i => c i • (J i).Y X := by
  classical
  have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have w595136 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := fun X (hX : w369767 X) => w.w250156 s hs hN (fun i => (J i).Y X) c ω hω
    (fun i _ => w223076.v463997 w (J i) hX) (fun i _ => (J i).approx X hX) hc hR₀ hB₀ he₀ w254653 he₁ hS hΛ
  refine ⟨{ Y := fun X => w381257 s fun i => c i • (J i).Y X
            eqv := ?_
            w252960 := fun X hX => w.w434364 s c _ fun i _ => (J i).w252960 X hX
            fix := ?_
            approx := fun X hX => v090508.mono w (hsum X hX).1 le_rfl le_rfl (by nlinarith)
            names := ?_ }, fun X => rfl⟩
  · intro g E hE
    show g • w381257 s (fun i => c i • (J i).Y E) = w381257 s fun i => c i • (J i).Y (w205776 g E)
    rw [w093033]
    exact congrArg (w381257 s) (funext fun i => by rw [smul_comm, (J i).eqv g E hE])
  · intro X hX g hg
    show g • w381257 s (fun i => c i • (J i).Y X) = w381257 s fun i => c i • (J i).Y X
    rw [w093033]
    exact congrArg (w381257 s) (funext fun i => by rw [smul_comm, (J i).fix X hX g hg])
  · intro X hX
    have w264725 := v052466.w600634 ω s (fun _ => ε₀)
      (fun i P => ∀ E : w131897 → ZMod ((P : ℕ) ^ n), w.w625872 P n τ E (fun o => w136914 (w.v072991 β) (X o)) →
        dist (w.v040221 P ((J i).Y X)) (w.v886128.v439092 P n (a i) E) ≤ e₀)
      fun i _ => (J i).names X hX
    unfold w178017.w851305
    refine v052466.w953472.mono ω (v052466.w953472.v873474 ω w264725 (hsum X hX).2) ?_ fun P _ hP E hE => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    · obtain ⟨h1, h2⟩ := hP
      have w745764 : w369767 E ∧ _ := hE
      show dist (w.v040221 P (w381257 s fun i => c i • (J i).Y X))
        (w.v886128.v439092 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E) ≤ _
      rw [w.v886128.w143406 P s a c ha w745764.1]
      have h3 : dist (w381257 s fun i => c i • w.v040221 P ((J i).Y X)) (w381257 s fun i => c i • w.v886128.v439092 P n (a i) E) ≤
          s.card * e₀ := by
        refine (w121177 s _ _).trans ?_
        calc ∑ i ∈ s, dist (c i • w.v040221 P ((J i).Y X)) (c i • w.v886128.v439092 P n (a i) E) ≤ ∑ _i ∈ s, e₀ := by
              refine Finset.sum_le_sum fun i hi => ?_
              erw [w357961.w903466.v039638]
              have hci : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i hi
              exact (mul_le_of_le_one_left dist_nonneg hci).trans (h1 i hi E hE)
          _ = s.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ _ := dist_triangle _ (w381257 s fun i => c i • w.v040221 P ((J i).Y X)) _
        _ ≤ (20 * N * e₀ + e₁) + s.card * e₀ := add_le_add h2 h3
        _ ≤ 30 * N * e₀ + e₁ := by nlinarith

private theorem w945319 {d w809109 N T G e Λ G₀ e₀ : ℝ} (w110546 : 1 ≤ d) (hdc : d ≤ w809109) (w595136 : 1 ≤ N)
    (hT : 100 ≤ T) (w743664 : T ≤ G) (w022898 : 0 < e) (w251178 : e ≤ 1 / T) (w123343 : (G / e) ^ 20 ≤ Λ) (he₀ : 0 < e₀)
    (w254653 : e₀ ≤ 1) (hG₀ : 1 ≤ G₀) (w249829 : Real.log (G₀ / e₀) ≤ T) (hN' : N ≤ Real.exp T)
    (hG : 50 * w809109 * N ^ 2 * T * G₀ ≤ G) :
    2 * (N * (G₀ + 2)) ≤ G ∧
      N * G₀ + w809109 * N * (N * (G₀ + 2)) * Real.log (2 * (N * (G₀ + 2)) / e₀) ≤ G ∧
      d * (8 * (N * (G₀ + 2)) * N ^ 3 *
        (N * G₀ + w809109 * N * (N * (G₀ + 2)) * Real.log (2 * (N * (G₀ + 2)) / e₀))) / (e / 2) ^ 3 ≤ Λ := by
  set S := N * (G₀ + 2) with w677583
  have w336675 : (1 : ℝ) ≤ w809109 := w110546.trans hdc
  have w404670 : 0 < T := by linarith
  have he1 : e ≤ 1 := w251178.trans (by rw [div_le_one w404670]; linarith)
  have w736210 : 0 < G := by linarith
  have w690640 : (1 : ℝ) ≤ N * T := by nlinarith
  have w038467 : (1 : ℝ) ≤ T * G₀ := by nlinarith
  have w966046 : 0 ≤ w809109 * N ^ 2 * T * G₀ := by positivity
  have w849947 : N ^ 2 ≤ N ^ 2 * T * G₀ := by
    have : N ^ 2 * 1 ≤ N ^ 2 * (T * G₀) := mul_le_mul_of_nonneg_left w038467 (by positivity)
    linarith [show N ^ 2 * (T * G₀) = N ^ 2 * T * G₀ by ring]
  have w414681 : N ^ 2 * T * G₀ ≤ w809109 * N ^ 2 * T * G₀ := by
    have : (0 : ℝ) ≤ N ^ 2 * T * G₀ := by positivity
    nlinarith
  have w729139 : N * G₀ ≤ N ^ 2 * T * G₀ := by
    have : N * G₀ * 1 ≤ N * G₀ * (N * T) := mul_le_mul_of_nonneg_left w690640 (by nlinarith)
    nlinarith
  have hS0 : 0 < S := by rw [w677583]; nlinarith
  have w578794 : S ≤ 3 * N * G₀ := by rw [w677583]; nlinarith
  have w823810 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg ((le_div_iff₀ he₀).2 (by nlinarith))
  have w587115 : Real.log N ≤ T := (Real.log_le_iff_le_exp (by linarith)).2 hN'
  have w463900 : Real.log (2 * S / e₀) ≤ 3 * T := by
    have w911673 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
      rw [div_le_iff₀ he₀, mul_assoc, div_mul_cancel₀ _ he₀.ne']
      linarith
    have hpos : 0 < 2 * S / e₀ := div_pos (by linarith) he₀
    have w671275 : 0 < G₀ / e₀ := div_pos (by linarith) he₀
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos w911673
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (by positivity) w671275.ne', Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 5 + T + T := by
          have : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
      _ ≤ 3 * T := by linarith
  have hmid : w809109 * N * S * Real.log (2 * S / e₀) ≤ w809109 * N * (3 * N * G₀) * (3 * T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left w578794 (by positivity)) w463900 w823810 (by positivity)
  have w621097 : w809109 * N * (3 * N * G₀) * (3 * T) = 9 * (w809109 * N ^ 2 * T * G₀) := by ring
  have hH : N * G₀ + w809109 * N * S * Real.log (2 * S / e₀) ≤ G := by
    linarith [w729139, w414681, hmid, w621097, hG, w966046]
  have w109726 : 2 * S ≤ G := by linarith [w578794, w729139, w414681, hG, w966046]
  refine ⟨w109726, hH, ?_⟩
  refine le_trans ?_ w123343
  have hN2 : N ^ 2 ≤ G := by linarith [w849947, w414681, hG, w966046]
  have w360284 : N ^ 3 ≤ G ^ 2 := by
    calc N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ w595136 (by norm_num)
      _ = (N ^ 2) ^ 2 := by ring
      _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
  have w903318 : S ≤ G := by linarith
  have w382075 : d ≤ G := by
    have hN1 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ w595136
    have w089876 : (1 : ℝ) ≤ N ^ 2 * T * G₀ := by linarith
    have : w809109 * 1 ≤ w809109 * (N ^ 2 * T * G₀) := mul_le_mul_of_nonneg_left w089876 (by linarith)
    linarith [show w809109 * (N ^ 2 * T * G₀) = w809109 * N ^ 2 * T * G₀ by ring]
  have w740734 : 0 ≤ N * G₀ + w809109 * N * S * Real.log (2 * S / e₀) := by positivity
  have hnum : d * (8 * S * N ^ 3 * (N * G₀ + w809109 * N * S * Real.log (2 * S / e₀))) ≤ 8 * G ^ 5 := by
    calc d * (8 * S * N ^ 3 * (N * G₀ + w809109 * N * S * Real.log (2 * S / e₀))) ≤
          G * (8 * G * G ^ 2 * G) := by
          refine mul_le_mul w382075 (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left w903318 (by norm_num)) w360284
            (by positivity) (by positivity)) hH w740734 (by positivity)) (by positivity) w736210.le
      _ = 8 * G ^ 5 := by ring
  have w166399 : 0 < (e / 2) ^ 3 := by positivity
  have w415612 : G ≤ G / e := le_div_self w736210.le w022898 he1
  calc d * (8 * S * N ^ 3 * (N * G₀ + w809109 * N * S * Real.log (2 * S / e₀))) / (e / 2) ^ 3 ≤
        8 * G ^ 5 / (e / 2) ^ 3 := div_le_div_of_nonneg_right hnum w166399.le
    _ = 64 * (G / e) ^ 3 * G ^ 2 := by field_simp; ring
    _ ≤ 64 * (G / e) ^ 3 * (G / e) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w736210.le w415612 2)
          (mul_nonneg (by norm_num) (pow_nonneg (div_pos w736210 w022898).le 3))
    _ = 64 * (G / e) ^ 5 := by ring
    _ ≤ (G / e) ^ 15 * (G / e) ^ 5 := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_pos w736210 w022898).le 5)
        have hr' : (100 : ℝ) ≤ G / e := by linarith
        calc (64 : ℝ) ≤ G / e := by linarith
          _ ≤ (G / e) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    _ = (G / e) ^ 20 := by ring

theorem w010814 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N)
    (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.w223076 sc.ω β q sc.n (a i) G₀ G₀ e₀ sc.τ ε₀) (hω : w.w231743 sc.ω) (hε₀ : 0 ≤ ε₀)
    (ha : ∀ i ∈ s, w849085 sc.n (a i)) (hsupp : ∀ i ∈ s, ∀ m μ, a i m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (hc : ∀ i ∈ s, c i ≤ 1) (hle : ∀ m μ, ∑ i ∈ s, c i * a i m μ ≤ 1) (he₀ : 0 < e₀)
    (hε : N * ε₀ + sc.e / 2 ≤ sc.e) (he : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (w249829 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.w809109 * N ^ 2 * sc.T * G₀ ≤ sc.G)
    (w046396 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q)
    (hq : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J' : w.w514595 sc β q (fun m μ => ∑ i ∈ s, c i * a i m μ), ∀ X, J'.Y X = w381257 s fun i => c i • (J i).Y X := by
  classical
  have hT := sc.w487912
  have w022898 := sc.w126749
  have w251178 := sc.w174030
  have w595136 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w404670 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := w251178.trans (by rw [div_le_one w404670]; linarith)
  have hNe : (N : ℝ) * e₀ ≤ 1 := by linarith
  have w254653 : e₀ ≤ 1 := by
    have : e₀ ≤ (N : ℝ) * e₀ := le_mul_of_one_le_left he₀.le w595136
    linarith
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  obtain ⟨w109726, hH, hΛ⟩ := w945319 w110546 w.w284840 w595136 hT sc.w935568 w022898 w251178 sc.w659948 he₀ w254653 hG₀
    w249829 hN' hG
  obtain ⟨J', hJ'⟩ := w.w518522 s hs hN a c J hω hε₀ ha hc hG₀ (by linarith) he₀ w254653 (half_pos w022898)
    rfl hΛ
  obtain ⟨w196975, w639965⟩ := w223076.mono w J' (R' := sc.G) (B' := sc.G) (e' := sc.e) (τ' := sc.τ) (ε' := sc.e)
    w109726 hH (by linarith) le_rfl (by linarith)
  have w990265 : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨{ tow223076 := w196975, w131364 := hω, w321324 := ?_, le_one := hle, supp := ?_, hat := w046396, w221366 := hq },
    fun X => ?_⟩
  · rw [w990265]
    exact w782271 _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)
  · intro m μ h
    obtain ⟨i, hi, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hsupp i hi m μ (right_ne_zero_of_mul w713276)
  · show w196975.Y X = _
    rw [w639965]
    exact hJ' X

theorem w223076.v310850 {ω : v052466} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ha : w849085 1 a)
    {R B e τ ε : ℝ} (J : w.w223076 ω β q 1 a R B e τ ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ J' : w.w223076 ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, w252960 := J.w252960, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  have w513829 := J.names X hX
  unfold w178017.w851305 at w513829 ⊢
  refine v052466.w953472.mono ω w513829 le_rfl fun P _ hP E hE => ?_
  have w745764 : w369767 E ∧ v780494 (fun o => E o ≠ w.w293067 P n (w136914 (w.v072991 β) (X o))) ≤ τ := hE
  have w400209 : w369767 (w357961.w080701.v040221 (P : ℕ) 1 ∘ E) := w745764.1.comp (w884073 (p := (P : ℕ)) hn)
  have w418967 : ∀ o, E o = w.w293067 P n (w136914 (w.v072991 β) (X o)) →
      (w357961.w080701.v040221 (P : ℕ) 1 ∘ E) o = w.w293067 P 1 (w136914 (w.v072991 β) (X o)) := by
    intro o h
    simp only [Function.comp_apply, h, w357961.w080701.v040221]
    rw [ZMod.natCast_val]
    by_cases hP' : P ∈ w.w467740
    · rw [← w.w680422 hP' hn, ZMod.castHom_apply]
    · simp [w178017.w293067, hP']
  have hpr : v780494 (fun o => (w357961.w080701.v040221 (P : ℕ) 1 ∘ E) o ≠ w.w293067 P 1 (w136914 (w.v072991 β) (X o))) ≤
      v780494 (fun o => E o ≠ w.w293067 P n (w136914 (w.v072991 β) (X o))) :=
    MeasureTheory.measureReal_mono (fun o h h' => h (w418967 o h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.v886128.v439092 P n a E = w.v886128.v439092 P 1 a (w357961.w080701.v040221 (P : ℕ) 1 ∘ E) := by
    unfold w883580.w178017.v439092
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.w761562 (w.v886128.sys P h7) ha hn w745764.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  have hH : w.w625872 P 1 τ (w357961.w080701.v040221 (P : ℕ) 1 ∘ E) (fun o => w136914 (w.v072991 β) (X o)) :=
    ⟨w400209, hpr.trans w745764.2⟩
  exact hP _ hH

end w178017

end w883580.Field.v690086
