module

public import P.M26907
public import P.M39691
public import P.M90750
public import P.M41504
public import P.M11702

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w092518.w151183

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w422543 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p ∈ R.w002556, ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      haveI := w231743.w107780
      ∑ k, (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
          ((R.w120706 p.1).v885041 (R.w378991 X w698149)) - w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) / 4 ≤
        (R.w120706 p.1).b (w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
          ((R.w120706 p.1).v885041 (R.w378991 X w698149)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w593578, hP⟩ := w745499 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w010438, hB⟩ := w920300.w192360.w166078 (L := L) 1 2
  refine ⟨max (max cF 0) (max w593578 w010438), ?_⟩
  intro w402844 w380836 w908345 w066321 c B
  obtain ⟨w943003, hxF⟩ := hF w402844 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w380836) w908345 w066321 c B
  obtain ⟨w130748, hxP⟩ := hP w402844 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) w380836) w908345 w066321 c B
  have w536415 : w010438 ≤ w402844 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) w380836
  refine ⟨max (max w943003 3) (max w130748 3), ?_⟩
  intro w231743 R hx p hp X w698149 w073787
  haveI := w231743.w107780
  have w163009 : w943003 ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have w808739 : w130748 ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ≤ w231743.x := by linarith
  have hx0 : (0 : ℝ) < w231743.x := by linarith
  have hx1 : (1 : ℝ) ≤ w231743.x := by linarith
  obtain ⟨w332825, w480175, -, -, w223311, -, -, -, -, -, hcard, -⟩ := hxF w231743 R w163009
  have w167635 := hxP w231743 R w808739 p hp X w698149 w073787
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (w332825 p (R.w600635 k)).nonneg ⟨k, rfl⟩ τ u
  have w886785 : ∀ k τ u, R.S k τ u ≤ (w231743.w246276 : ℝ) / 2 := by
    intro k τ u
    have h := w480175 p (R.w600635 k) τ u
    have h0 : ∑ k' ∈ Finset.univ.filter (fun k' => R.w600635 k' = R.w600635 k),
          R.S k' ((R.L' p).w196953 ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) ≤
        ∑ i ∈ Finset.range ((R.L' p).w646443 + 1), ∑ k' ∈ Finset.univ.filter (fun k' => R.w600635 k' = R.w600635 k),
          R.S k' ((R.L' p).w196953 ^ i * τ) (u + i * Real.log (R.L' p).P) :=
      Finset.single_le_sum (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.w600635 k' = R.w600635 k),
          R.S k' ((R.L' p).w196953 ^ i * τ) (u + (i : ℝ) * Real.log (R.L' p).P))
        (fun i _ => Finset.sum_nonneg fun k' _ => hS0 _ _ _) (Finset.mem_range.2 (Nat.succ_pos _))
    have h1 : R.S k τ u ≤ ∑ k' ∈ Finset.univ.filter (fun k' => R.w600635 k' = R.w600635 k),
          R.S k' ((R.L' p).w196953 ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) := by
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact Finset.single_le_sum (f := fun k' => R.S k' τ u) (fun k' _ => hS0 _ _ _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    linarith
  have w947021 : ∀ k τ j, (R.L' p).flat w231743.a₀ (R.S k) τ j ≤ w231743.w246276 := by
    intro k τ j
    show ⌊sInf ((fun μ => R.S k τ (Real.log (w231743.a₀ / μ))) '' (R.L' p).w317654 j)⌋₊ ≤ w231743.w246276
    have hs : sInf ((fun μ => R.S k τ (Real.log (w231743.a₀ / μ))) '' (R.L' p).w317654 j) ≤ (w231743.w246276 : ℝ) := by
      rcases Set.eq_empty_or_nonempty ((fun μ => R.S k τ (Real.log (w231743.a₀ / μ))) '' (R.L' p).w317654 j)
        with he | ⟨y, hy⟩
      · rw [he, Real.sInf_empty]
        exact Nat.cast_nonneg _
      · have hb : BddBelow ((fun μ => R.S k τ (Real.log (w231743.a₀ / μ))) '' (R.L' p).w317654 j) :=
          ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact hS0 _ _ _⟩
        refine (csInf_le hb hy).trans ?_
        obtain ⟨μ, -, rfl⟩ := hy
        have h1 := w886785 k τ (Real.log (w231743.a₀ / μ))
        have h2 : (0 : ℝ) ≤ w231743.w246276 := Nat.cast_nonneg _
        linarith
    exact (Nat.floor_mono hs).trans (Nat.floor_natCast _).le
  have w610489 : (100 : ℝ) ≤ R.Z := R.w472339
  have w019127 : (0 : ℝ) < R.Z := by linarith
  have hh : 0 < w231743.h := lt_of_lt_of_le (pow_pos w019127 _) R.w723118
  have w094685 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have w496086 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have ha0 : w231743.a₀ = w231743.h * w231743.x := rfl
  have hβ : R.β = w231743.a₀ / (R.q₀ : ℝ) ^ 3 := by rw [R.β_eq, ha0]
  have w856921 : 0 < w231743.a₀ := by rw [ha0]; exact mul_pos hh hx0
  have w814361 : 0 ≤ R.β := by rw [hβ]; positivity
  have w054397 : R.β ≤ w231743.a₀ := by rw [hβ]; exact div_le_self w856921.le (one_le_pow₀ w094685)
  have w312361 : (R.L' p).g.β = R.β := R.w174129 p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold w541013.A
    rw [w312361]
    show ((R.β * R.Z).toNNReal : ℝ) = R.β * R.Z
    rw [Real.coe_toNNReal _ (mul_nonneg w814361 w019127.le)]
  have w251034 : 1 ≤ w908345 := by
    have hT : (100 : ℝ) ≤ R.Z ^ w908345 := R.w120267 ▸ R.sc'.w487912
    have hgen : ∀ n : ℕ, (100 : ℝ) ≤ R.Z ^ n → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        norm_num at hn
      · exact h
    exact hgen w908345 hT
  have w281617 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨1⟩
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ w094685 (by omega)
  have hI1 : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  have w939158 : Real.sqrt w231743.I ≤ w231743.I := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ w231743.I by linarith), Real.sqrt_nonneg (w231743.I : ℝ)]
  have hxa : (w231743.I : ℝ) * w231743.x ^ 4 ≤ w231743.x ^ (4 * (a + 30)) := by
    have h1 : (w231743.I : ℝ) * w231743.x ^ 4 ≤ w231743.x ^ a * w231743.x ^ 4 :=
      mul_le_mul_of_nonneg_right w231743.w420302 (by positivity)
    have h2 : w231743.x ^ a * w231743.x ^ 4 = w231743.x ^ (a + 4) := by
      rw [Real.rpow_add hx0, ← Real.rpow_natCast]
      norm_num
    have h3 : w231743.x ^ (a + 4) ≤ w231743.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.w128842])
    linarith
  have w036682 : Real.sqrt w231743.I * w231743.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc Real.sqrt w231743.I * w231743.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ w231743.I * w231743.x ^ 4 * (R.q₀ : ℝ) ^ 3 := by gcongr
      _ ≤ w231743.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        mul_le_mul hxa hq3 (by positivity) (by positivity)
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * w231743.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.w357577
  have w862927 : w231743.x ^ 120 ≤ R.Z := by
    have w931850 : w231743.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ w094685)) R.w357577
    have w754139 : w231743.x ^ ((120 : ℕ) : ℝ) ≤ w231743.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.w128842])
    rw [Real.rpow_natCast] at w754139
    linarith
  have w125084 : w231743.w246276 = ⌈w231743.x * Real.log w231743.x ^ 2⌉₊ := rfl
  have w823810 : 0 < Real.log w231743.x := Real.log_pos (by linarith)
  have w922451 : Real.log w231743.x ≤ w231743.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have w400513 : 1 ≤ w231743.w246276 := by
    rw [w125084]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have w677183 : (w231743.w246276 : ℝ) ≤ (R.L' p).Z := by
    show (w231743.w246276 : ℝ) ≤ R.Z
    rw [w125084]
    have hy0 : 0 ≤ w231743.x * Real.log w231743.x ^ 2 := by positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : w231743.x * Real.log w231743.x ^ 2 ≤ w231743.x ^ 3 := by
      have : Real.log w231743.x ^ 2 ≤ w231743.x ^ 2 := pow_le_pow_left₀ w823810.le w922451 2
      nlinarith
    have w772767 : (2 : ℝ) ≤ w231743.x ^ 117 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 117)
    have w378192 : (1 : ℝ) ≤ w231743.x ^ 3 := one_le_pow₀ hx1
    have h120 : w231743.x ^ 3 + 1 ≤ w231743.x ^ 120 := by
      rw [show w231743.x ^ 120 = w231743.x ^ 3 * w231743.x ^ 117 by ring]
      nlinarith
    linarith
  have w604799 : ∀ k, (R.L' p).w323743 w231743.w246276 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q := by
    intro k
    refine ⟨w400513, ?_, w677183, w920300.w541013.w481474.w680212 (R.L' p) (w947021 k), w223311⟩
    have h := w677183.trans R.w941426
    exact_mod_cast h
  have hU : w369767 (fun o => ((fun k => X k o), fun b => w698149 b o)) := w073787
  have w844594 : (R.L' p).w295295 (q := fun _ : R.w558414 => w231743.q) X :=
    w357961.w080701.w063112.w812984 (E := fun o k => X k o) (E' := fun o b => w698149 b o) hU
  have hdist : dist ((R.w120706 p.1).v885041 (R.w378991 X w698149)) v887503.o ≤ ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [hA]
    show _ ≤ R.β * R.Z * R.sc'.T
    rw [R.w120267]
    have e1 : w231743.a₀ * Real.sqrt w231743.I * w231743.x ^ 4 =
        R.β * (Real.sqrt w231743.I * w231743.x ^ 4 * (R.q₀ : ℝ) ^ 3) := by
      rw [hβ, div_mul_eq_mul_div, eq_div_iff w496086.ne']
      ring
    calc dist ((R.w120706 p.1).v885041 (R.w378991 X w698149)) v887503.o ≤ w231743.a₀ * Real.sqrt w231743.I * w231743.x ^ 4 := w167635.2
      _ = R.β * (Real.sqrt w231743.I * w231743.x ^ 4 * (R.q₀ : ℝ) ^ 3) := e1
      _ ≤ R.β * R.Z := mul_le_mul_of_nonneg_left w036682 w814361
      _ ≤ R.β * R.Z * R.Z ^ w908345 := le_mul_of_one_le_right (mul_nonneg w814361 w019127.le) (one_le_pow₀ (by linarith))
  have w032394 : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) / 4 := by
    rw [hA]
    show R.β * R.Z * (R.Z ^ 2)⁻¹ ≤ _
    have e2 : R.β * R.Z * (R.Z ^ 2)⁻¹ = R.β / R.Z := by
      field_simp <;> ring
    rw [e2, Real.rpow_neg hx0.le, show ((8 : ℝ)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have w774608 : (4 : ℝ) ≤ w231743.x ^ 112 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 112)
    have w376869 : 4 * w231743.x ^ 8 ≤ w231743.x ^ 120 := by
      rw [show w231743.x ^ 120 = w231743.x ^ 8 * w231743.x ^ 112 by ring]
      nlinarith [pow_pos hx0 8]
    have h4 : 4 * w231743.x ^ 8 ≤ w231743.I * R.Z := w376869.trans (w862927.trans (le_mul_of_one_le_left w019127.le hI1))
    have w418287 : w231743.x ^ 8 ≠ 0 := (pow_pos hx0 8).ne'
    have hy0 : 0 ≤ (w231743.x ^ 8)⁻¹ := inv_nonneg.2 (pow_pos hx0 8).le
    have w315725 : w231743.a₀ * (w231743.x ^ 8 * (w231743.x ^ 8)⁻¹) = w231743.a₀ := by rw [mul_inv_cancel₀ w418287, mul_one]
    have hint := mul_le_mul_of_nonneg_left h4 (show 0 ≤ w231743.a₀ * (w231743.x ^ 8)⁻¹ / 4 by positivity)
    have hbz : R.β / R.Z ≤ w231743.a₀ / R.Z := div_le_div_of_nonneg_right w054397 w019127.le
    refine hbz.trans ?_
    rw [div_le_iff₀ w019127]
    linarith [hint, w315725]
  have w034648 : (R.L' p).v364617 w010438 := (R.w487660 p.1 p.2).mono w536415
  have w568529 : (Fintype.card R.w558414 : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have key := hB (R.L' p) w034648 (ν := R.w558414) w231743.w246276 (fun k => (R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k)))
    (fun _ => w231743.q) X w568529 w604799 w844594 ((R.w120706 p.1).v885041 (R.w378991 X w698149)) w167635.1 hdist
  have w415429 : ∑ k, (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
          ((R.w120706 p.1).v885041 (R.w378991 X w698149)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.w120706 p.1).b (w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
          ((R.w120706 p.1).v885041 (R.w378991 X w698149)) := key
  linarith

end w920300.w092518.w151183
