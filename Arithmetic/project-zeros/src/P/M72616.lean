module

public import P.M13863
public import P.M88908

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}

theorem w603088 {s : Sc} {𝒮 : w889322 A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : w978549 d 𝒮 x z ε D) (hε : ε ≤ ε') (hD : D ≤ D') : w978549 d 𝒮 x z ε' D' := fun L hL => by
  obtain ⟨y, hy, hl⟩ := h L hL
  exact ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩

theorem w401774 {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ w288375 z ∧ z / 2 - 1 ≤ Real.log (w288375 z) ∧ Real.log (w288375 z) ≤ z / 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : (1 : ℝ) ≤ w288375 z :=
    by exact_mod_cast Nat.le_floor (by exact_mod_cast h1 : ((1 : ℕ) : ℝ) ≤ _)
  have below : Real.exp (z / 2) < w288375 z + 1 := Nat.lt_floor_add_one _
  have e2 := Real.add_one_le_exp (1 : ℝ)
  refine ⟨by exact_mod_cast hQ, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith
  · exact (Real.log_le_log (one_pos.trans_le hQ) (Nat.floor_le (by linarith))).trans_eq
      (Real.log_exp _)

variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem v412612 : ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) x (y : A.M.F) (L : w131897 → ℤ)
    (z ς e ε D : ℝ), (∀ p, Eqv (x p) ∧ Le (x p) (w851296 (𝒮 p).W)) → s.w637976 n C₀ ≤ z →
    v322820 s.J z L → IsRat d y (s.t + 1) D → w076961 𝒮 ς e y x L → ς ≤ ε → e + s.w109547 1 ≤ ε →
    w978549 d 𝒮 x z ε D := by
  filter_upwards [v322820.w104601 n (C₀ := C₀) (by omega), w802824 (A := A) (n := n) h₀ 1]
    with s w104601 w305471 𝒮 x y L z ς e ε D hx hz hL hy lift w772462 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g, (w305471 𝒮 ς e _ x _ L' hx (w104601 z L' hz hL') hg
    (lift.g (fun p => (hx p).1) hL.v807956 g)).mono w772462 he⟩

theorem w949448 (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j : ℕ)
    (α z ς e ε D : ℝ) (L : w131897 → ℤ) (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n →
    α ∈ Set.Icc (0 : ℝ) 1 → s.w637976 n C₀ ≤ z → v322820 s.J z L → IsRat d w (s.lam ^ C₁) D →
    D ≤ 2 * s.J ^ 2 → (w953472 ς fun p => dist (A.w420401 p.1 w) ((𝒮 p).v133105 (u p)) ≤ e) →
    (∀ p E, w648824 s E L → dist (w831599 L (u p)) ((𝒮 p).T.w950745 j α E) ≤ s.w109547 1) →
    ς + s.w109547 1 ≤ ε → e + 4 * s.w109547 1 ≤ ε → ε ≤ 1 / 2 →
    w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hC'⟩ := w625418 (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', w769984 (n := n) hA h₀ 1, v412612 (n := n) hA h₀,
    v322820.w104601 n (C₀ := C₀) (by omega), w705811, w194841 1, w889128, w028810 (n + 1)]
    with s proj clip move w104601 ⟨_, _, tpos, anti⟩ hl w247121 ht 𝒮 j α z ς e ε D L w u hj hα hz hL hw hD
      w305471 hpr w772462 he hε
  obtain ⟨w', hw', -, red⟩ := proj 𝒮 L w _ D u hL.v807956 hw (pow_le_pow_right₀ hl C₁.le_succ) hD
  have small : s.w109547 (C₁ + 1) ≤ s.w109547 1 := anti (by omega)
  have lift : w076961 𝒮 (ς + s.w109547 (C₁ + 1)) (e + s.w109547 (C₁ + 1) + s.w109547 1) w'
      (fun p => (𝒮 p).T.w950745 j α) L := w953472.mono (w305471.v873474 red) le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have h₃ := hpr p E hE
    rw [← (𝒮 p).w739804] at h₃
    linarith [dist_triangle (A.w420401 p.1 w') ((𝒮 p).v133105 (w831599 L (u p)))
      ((𝒮 p).v133105 ((𝒮 p).T.w950745 j α E))]
  have one : √(n * v489123 s.v066965) ≤ 1 := by
    have hu : s.t⁻¹ * s.t = 1 := inv_mul_cancel₀ (by linarith)
    have : (n : ℝ) * s.t⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
    exact Real.sqrt_le_one.2 ((mul_le_mul_of_nonneg_left w247121.w433810 n.cast_nonneg).trans this)
  obtain ⟨y, hy, w352298⟩ := clip 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.w793428 j hj α hα E hE).1,
    (w070728 _ hj hα (by linarith [w247121.w622578, w247121.pos]) hE).trans one,
    ((w678998 _ hj hα).w252960 E hE).v463997⟩) (w104601 z L hz hL) (by linarith) (by linarith [tpos 1]) hw' lift
  exact move 𝒮 _ y L z _ _ ε _ (fun p => ⟨(w678998 _ hj hα).eqv, w294548 _ hj hα⟩) hz hL hy w352298
    (by linarith) (by linarith)

set_option maxHeartbeats 400000 in
theorem v863677 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j k : ℕ),
    j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.w637976 n C₀ ≤ z →
    z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j α) (z / 2 + s.w637976 n C₀) ε₁ D₁ →
    w978549 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (w288375 z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(v489123 s.v066965) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j (α - 1 / k)) z
      (ε₁ + ε₂ + 2 * s.v066965 * √(v489123 s.v066965) / k + s.w485201 (κ + 5))
      (D₁ + D₂ + s.v739766 * Real.log (w288375 z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Filter.Eventually.of_forall fun s 𝒮 j k hj => absurd hj j.not_lt_zero⟩
  obtain ⟨C₂, fibre⟩ := w841226 hA h₀ C₁ κ
  obtain ⟨C₃, w851371⟩ := w949448 (n := n) hA h₀ 4
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [fibre, w851371, w272938 n (C₀ := C₀) (by omega), w426592 n h₀ 1,
    v322820.w104601 n (C₀ := C₀) (by omega), w949222 hn κ, w889128, w484879, w607795, w705811,
    w639933 16 (κ + 5), w028810 4, w861565 2 κ, w194841 2, w687751 (2 * C₁) 1, w687751 2 C₂, w163605 4,
    w537993 n (C₀ := C₀) (by omega)]
    with s fibre w851371 vars loc w104601 ⟨b₁, _, _⟩ w247121 w221939 sl ⟨_, _, w836213, _⟩ w423462 ht hlt hl hJC hJ2
      w513829 w976504 𝒮 j k hj hk w666504 α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' w419520 w579690 hε w731726 w027689
  have w333658 : 0 ≤ z := by linarith [w976504.1]
  obtain ⟨w146387, -, w109546⟩ := w401774 w333658
  have w119461 : 0 ≤ Real.log (w288375 z) := Real.log_nonneg (by exact_mod_cast w146387)
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 1 / (k : ℝ) ≤ 1 / 5 := by gcongr
  have hk₁ : 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hα₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hk₁.1]⟩
  obtain ⟨l', hl'⟩ := w112164 (2 * ⌊Real.exp (z - Real.log (w288375 z))⌋₊ + 1)
    {w876262 (z / 2 + s.w637976 n C₀) 0}
  have V := vars z 0 l' hz fun e => hl' (Finset.mem_singleton.2 e.symm)
  dsimp only at V
  obtain ⟨hL, shift, hat⟩ := V
  have w686601 := w355114 (J := s.J) (z := z / 2 + s.w637976 n C₀) (by linarith) (by linarith) 0
  have sY := w355114 (J := s.J) (z := z - Real.log (w288375 z)) (by linarith) (by linarith) l'
  obtain ⟨y₁, r₁, l₁⟩ := w419520 _ w686601
  obtain ⟨y₂, r₂, l₂⟩ := w579690 _ sY
  generalize v339805 (z / 2 + s.w637976 n C₀) 0 = X at *
  generalize v339805 (z - Real.log (w288375 z)) l' = Y at *
  choose g hg using fun v : Fin k => shift (v272779 k v) (by
    rw [v272779, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg v.1.cast_nonneg]
    exact (show ((v : ℕ) : ℝ) ≤ k by exact_mod_cast v.2.le).trans (w666504.trans hlt))
  choose E' w143549 w833858 w671070 using hat
  choose E₁ E₂ u₁₂ w305471 proj using fun p : w353565 C₀ s.J => loc p (𝒮 p).W ((𝒮 p).T.w950745 j (α - 1 / k))
    ((𝒮 p).T.w950745 j (1 / k)) _ _ _ (E' p) (w678998 _ hj hα₁) (w678998 _ hj hk₁) (w294548 _ hj hα₁)
    (w294548 _ hj hk₁) w686601.v807956 sY.v807956 (w104601 z _ (by linarith) hL) (w143549 p) (w833858 p) (w671070 p)
  let U : v232698 d 𝒮 j k α ε₁ ε₂ D₁ D₂ := ⟨X, Y, w686601.v807956, sY.v807956, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    u₁₂, fun p v => w389734 (by linarith) (u₁₂ p) (w305471 p) (hg v)⟩
  obtain ⟨w, hw, red⟩ := fibre 𝒮 j k (w288375 z) α ε₁ ε₂ D₁ D₂ U hj hk w666504 w146387 (by linarith) hα hα'
    hε w731726 w027689
  have hε₀ : ε₁ + ε₂ ≤ 1 / 80 := by
    by_contra h
    nlinarith [hε.trans b₁]
  have hN : 0 ≤ 2 * s.v066965 * √(v489123 s.v066965) / k := by have := w247121.pos; positivity
  have w748634 : s.t⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hN' : 2 * s.v066965 * √(v489123 s.v066965) / k ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [w247121.small, w247121.pos, w221939.2, Real.sqrt_nonneg (v489123 s.v066965)]
  have w270717 : s.w485201 (κ + 5) ≤ 1 / 4 :=
    (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans w748634
  have hD : D₁ + D₂ + s.v739766 * Real.log (w288375 z) + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by
    have h₁ := mul_le_mul (show s.v739766 ≤ s.lam from sl.2) (show Real.log (w288375 z) ≤ C₁ * s.J by
      linarith) w119461 (by linarith)
    rw [pow_one] at hJC
    nlinarith
  change w953472 _ (fun p => dist (A.w420401 p.1 w) ((𝒮 p).v133105 ((𝒮 p).T.w950745 j (α - 1 / k)
    (v642264 (E₁ p) (E₂ p) (w288375 z)) ⊞₂ (𝒮 p).T.w950745 j (1 / k) (E₂ p))) ≤ _) at red
  have w552858 := w851371 𝒮 j (α - 1 / k) z (ε₁ + ε₂ + 3 * s.w109547 1)
    (ε₁ + ε₂ + 12 * s.w109547 1 + 2 * s.v066965 * √(v489123 s.v066965) / k)
    (ε₁ + ε₂ + 2 * s.v066965 * √(v489123 s.v066965) / k + s.w485201 (κ + 5)) _ _ w _ hj hα₁ (by linarith) hL hw hD red
    proj (by linarith only [w423462, w836213 1, hN]) (by linarith only [w423462, hN])
    (by linarith only [hε₀, hN', w270717])
  exact w603088 w552858 le_rfl (by linarith [v106699 hl C₂ C₃])

end w357961.w080701.v645675
