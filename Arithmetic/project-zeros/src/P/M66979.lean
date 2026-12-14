module

public import P.M71440
public import P.M23067
public import P.M58125
public import P.M20407

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w977064

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.Filter w920300.v173046 w920300.v599355

variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w498495 (r : ℕ) :
    ∑ l : Fin (r + 1), ((r - (l : ℕ) : ℕ) : ℝ) = (((r + 1).choose 2 : ℕ) : ℝ) := by
  have h : ∑ l : Fin (r + 1), (r - (l : ℕ)) = (r + 1).choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => r - l) (r + 1)]
    have h1 := Finset.sum_range_reflect (fun l => l) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.choose_two_right]
  exact_mod_cast h

private theorem w467106 (r : ℕ) : (((r + 1).choose 2 : ℕ) : ℝ) * 2 = r * (r + 1) := by
  have h1 : (r + 1).choose 2 = ∑ i ∈ Finset.range (r + 1), i := by
    rw [Finset.sum_range_id, Nat.choose_two_right]
  have h2 : (r + 1).choose 2 * 2 = (r + 1) * r := by
    rw [h1, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have h3 : ((((r + 1).choose 2 * 2 : ℕ)) : ℝ) = (((r + 1) * r : ℕ) : ℝ) := by rw [h2]
  push_cast at h3
  linarith

private theorem w765001 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem w979112 {Γ : Type} {Z : w131897 → Γ} {a : w.A.M.F} (h : w080701.v050344 Z a ∧ a.v463997 = 0) (c : ℝ≥0) :
    w080701.v050344 Z (c • a) ∧ (c • a).v463997 = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [w560912.w064075, h.2, mul_zero]

private theorem w131576 {ι : Type} (s : Finset ι) : w381257 s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold w381257
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact w903466.w360789 0

theorem w732206 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) {r : ℕ} (hr1 : 1 ≤ r) {q : ℕ} [NeZero q]
    {y : w889322 w (Box fun _ : σ => q)} {R D o : ℝ} (w221876 : 0 ≤ R) (hD0 : 0 ≤ D) (w116903 : 0 ≤ o)
    (hR : ((r : ℝ) + 1) ^ 2 * (R + 1) ≤ S₁)
    (hD : ((r : ℝ) + 1) ^ 2 * (D + S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9) (h : v542217 y R D o) :
    v542217 (w255945 r y) (((r : ℝ) + 1) ^ 2 * (R + δ))
      (((r + 1).choose 2 : ℕ) * D + ((r : ℝ) + 1) ^ 2 * S₁ ^ 6 * Real.log S) (((r : ℝ) + 1) ^ 2 * (o + δ)) := by
  have hS := hr.w414919
  have hS₁ := hr.w890057
  have w648064 := hr.w163366
  have hδ1 := hr.w922889
  have w807230 : (0 : ℝ) < S₁ := by linarith
  have w522544 : 0 ≤ δ := le_trans (one_div_nonneg.2 w807230.le) hr.w458423
  have w386953 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le w807230 w648064) hr.w458423
  have w463900 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w362824 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) w463900
  have w701365 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  set n : ℝ := (r : ℝ) + 1 with hn
  set C : ℝ := (((r + 1).choose 2 : ℕ) : ℝ) with w517777
  have w221389 : C * 2 = r * n := w467106 r
  have w819175 : 0 ≤ C := Nat.cast_nonneg _
  have w143865 : 0 ≤ n := by linarith
  have hrn : (r : ℝ) ≤ n := by linarith
  have w177481 : C ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hrn w143865]
  have hn2 : n + 1 ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by linarith) w143865]
  have hn1 : 1 ≤ n ^ 2 := by linarith
  have w416557 : (r : ℝ) ≤ n ^ 2 := by linarith
  have hR' : n ^ 2 * R + n ^ 2 ≤ S₁ := by linarith [hR]
  have hD' : n ^ 2 * D + n ^ 2 * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by linarith [hD]
  have w340795 : n ^ 2 ≤ S₁ := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) w221876]
  set c : Fin (r + 1) → ℝ≥0 := fun l => (((r - (l : ℕ) : ℕ)) : ℝ≥0) with hc
  have hcR : ∀ l, (c l : ℝ) = ((r - (l : ℕ) : ℕ) : ℝ) := fun l => NNReal.coe_natCast _
  have hc0 : ∀ l, (0 : ℝ) ≤ c l := fun l => (c l).2
  have w652731 : ∀ l, (c l : ℝ) ≤ r := fun l => by rw [hcR]; exact_mod_cast Nat.sub_le _ _
  have hcs : ∑ l, (c l : ℝ) = C := by simp only [hcR]; exact w498495 r
  have hcard : ((Finset.univ : Finset (Fin (r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hnR := mul_le_mul_of_nonneg_right hn1 w221876
  have w446003 := mul_le_mul_of_nonneg_right hn1 hD0
  have w607361 := mul_le_mul_of_nonneg_right hn1 w362824
  have w825093 : R ≤ S₁ := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) w221876]
  have w868476 : D ≤ S / 10 ^ 9 := by linarith
  have w024144 : S / 10 ^ 9 ≤ S := by linarith
  have w908846 : ∀ l, v542217 (y.smul (c l)) (c l * R + δ) (c l * D + S₁ ^ 6 * Real.log S) (c l * o + δ) :=
    fun l => w949402 hr (c l) (by linarith [w652731 l]) w825093 w868476 h
  show v542217 (v663963 (w223430 σ r q) (v477383.w546029 _) (w889322.v361912 fun l : Fin (r + 1) => w889322.smul (c l) y)) _ _ _
  apply w272972
  intro X hX
  have hU := (w834876 (E := fun l ω => X ω l)).1 hX
  choose u hu hdu using fun l => w908846 l _ (hU.1 l)
  obtain ⟨ω, hΛ⟩ := hr.w644784
  have w827815 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, w573381, w672845, -⟩ := w529899 w.w727006 ω hS w386953 hδ1 Finset.univ (by rw [hcard]; linarith)
    (u := u) (R := fun l => (c l : ℝ) * R + δ) (B := fun l => (c l : ℝ) * D + S₁ ^ 6 * Real.log S)
    (fun l _ => hu l)
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((w652731 l).trans w416557) w221876])
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((w652731 l).trans w416557) hD0]) w827815
  have w048101 : ∑ l, ((c l : ℝ) * R + δ) = C * R + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hsB : ∑ l, ((c l : ℝ) * D + S₁ ^ 6 * Real.log S) = C * D + n * (S₁ ^ 6 * Real.log S) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hso : ∑ l, ((c l : ℝ) * o + δ) = C * o + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [w048101, hsB, hcard] at w573381
  refine ⟨v, w573381.mono ?_ ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right w177481 w221876, mul_le_mul_of_nonneg_right hn2 w522544]
  · have h5 : (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 6 := by
      have w095809 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
      calc (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 5 * S₁ := mul_le_mul_of_nonneg_right w095809 w807230.le
        _ = S₁ ^ 6 := by ring
    have w703883 : C * R + n * δ + 1 ≤ S₁ := by
      linarith [mul_le_mul_of_nonneg_right w177481 w221876, mul_le_mul_of_nonneg_left hδ1 w143865]
    have hk : 2 * 10 ^ 5 * (C * R + n * δ + 1) ≤ r * S₁ ^ 6 := by
      linarith [mul_le_mul_of_nonneg_right w701365 (by positivity : (0 : ℝ) ≤ S₁ ^ 6)]
    have hk' := mul_le_mul_of_nonneg_left hk (mul_nonneg w143865 w463900)
    have e : n ^ 2 * S₁ ^ 6 * Real.log S = n * (S₁ ^ 6 * Real.log S) + n * Real.log S * (r * S₁ ^ 6) := by
      rw [hn]; ring
    linarith
  · change dist v (w381257 Finset.univ fun l => (w889322.smul (c l) y).Y fun o => X o l) ≤ _
    have hd := w765001 Finset.univ u fun l => (w889322.smul (c l) y).Y fun o => X o l
    have hd' : ∑ l, dist (u l) ((w889322.smul (c l) y).Y fun o => X o l) ≤ C * o + n * δ := by
      rw [← hso]; exact Finset.sum_le_sum fun l _ => hdu l
    calc _ ≤ dist v (w381257 Finset.univ u) + dist (w381257 Finset.univ u)
          (w381257 Finset.univ fun l => (w889322.smul (c l) y).Y fun o => X o l) := dist_triangle _ _ _
      _ ≤ δ + (C * o + n * δ) := add_le_add w672845 (hd.trans hd')
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right w177481 w116903, mul_le_mul_of_nonneg_right hn2 w522544]

theorem w116971 (r : ℕ) {q : ℕ} [NeZero q] (y : w889322 w (Box fun _ : σ => q)) :
    w117493 (w255945 r y) ≤ Real.sqrt ((r : ℝ) ^ 3) * w117493 y := by
  have hy0 : 0 ≤ w117493 y := by
    unfold w117493
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : w131897 → Box (fun _ : σ × Fin (r + 1) => q), w369767 X
  · obtain ⟨X, hX⟩ := hex
    have hX' : w369767 fun ω => w223430 σ r q (X ω) :=
      w723595 (v477383.w546029 _) X hX
    have hU := (w834876 (E := fun l ω => w223430 σ r q (X ω) l)).1 hX'
    have hx : ∀ l : Fin (r + 1),
        w080701.v050344 (fun ω => w223430 σ r q (X ω) l)
          ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => w223430 σ r q (X ω) l) ∧
        ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => w223430 σ r q (X ω) l).v463997 = 0 :=
      fun l => w979112 ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (r + 1),
        w080701.v050344 (fun ω => w223430 σ r q (X ω) l) (0 : w.A.M.F) ∧ (0 : w.A.M.F).v463997 = 0 :=
      fun l => ⟨fun g _ => w834850 g, w560912.w745794⟩
    have hb := (w128442 w.A hU.2 hx hx0).1
    rw [w131576] at hb
    rw [w865476 _ X hX]
    change w225675 (w381257 Finset.univ fun l : Fin (r + 1) =>
      (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => w223430 σ r q (X ω) l) ≤ _
    have w220495 : ∀ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => w223430 σ r q (X ω) l) 0 ^ 2 ≤
          (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) * w117493 y ^ 2 := by
      intro l
      have e1 : dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => w223430 σ r q (X ω) l) 0 =
          ((r - (l : ℕ) : ℕ) : ℝ) * w117493 y := by
        have hs := w903466.w889675 (((r - (l : ℕ) : ℕ) : ℝ≥0)) (y.Y fun ω => w223430 σ r q (X ω) l)
        rw [NNReal.coe_natCast] at hs
        rw [w865476 y _ (hU.1 l)]
        exact hs
      rw [e1]
      have hc0 : (0 : ℝ) ≤ ((r - (l : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
      have w652731 : ((r - (l : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
      have hn2 : 0 ≤ w117493 y ^ 2 := sq_nonneg _
      have : ((r - (l : ℕ) : ℕ) : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) ≤ (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right w652731 hc0
      nlinarith
    have hsum : ∑ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => w223430 σ r q (X ω) l) 0 ^ 2 ≤
        (r : ℝ) ^ 3 * w117493 y ^ 2 := by
      refine (Finset.sum_le_sum fun l _ => w220495 l).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, w498495]
      have hC := w467106 r
      have hn2 : 0 ≤ w117493 y ^ 2 := sq_nonneg _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have key : (r : ℝ) * (((r + 1).choose 2 : ℕ) : ℝ) ≤ (r : ℝ) ^ 3 := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; simp
        · have h1 : (1 : ℝ) ≤ r := by exact_mod_cast h0
          have e : (r : ℝ) * ((((r + 1).choose 2 : ℕ) : ℝ) * 2) = (r : ℝ) * ((r : ℝ) * (r + 1)) := by rw [hC]
          have hp : 0 ≤ (r : ℝ) ^ 2 * ((r : ℝ) - 1) := mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith
      exact mul_le_mul_of_nonneg_right key hn2
    have w347094 : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
    calc w225675 (w381257 Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => w223430 σ r q (X ω) l)
        ≤ |dist (w381257 Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => w223430 σ r q (X ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt ((r : ℝ) ^ 3 * w117493 y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((r : ℝ) ^ 3) * w117493 y := by rw [Real.sqrt_mul w347094, Real.sqrt_sq hy0]
  · have h0 : w117493 (w255945 r y) = 0 := by
      unfold w117493
      simp [hex]
    rw [h0]
    positivity

end w920300.v599355.w977064
