module
public import P.M54298

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388
open w075803

private theorem w949000 {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) :
    ∃ t : ℝ≥0, x < t ∧ (t : ℝ) < y ∧ ∃ q : ℚ, (t : ℝ) = q := by
  obtain ⟨q, hxq, w566506⟩ := exists_rat_btwn h
  exact ⟨⟨q, h0.trans hxq.le⟩, hxq, w566506, q, rfl⟩

private theorem v095923 {ι : Type} [Fintype ι] {d e g : ι → ℝ} {T Λ C δ ρ α w230125 w683657 γ : ℝ} (hd : ∀ f, 0 ≤ d f)
    (he : ∀ f, 0 ≤ e f) (hg : ∀ f, T * ((e f - 1) * Λ - C * e f) ≤ g f) (hT : 0 < T) (hδ : 0 < δ)
    (h₁ : ∑ f, d f * e f ≤ 3 / 2) (h₂ : 1 / 2 + α + δ / 2 - 3 * ρ ≤ ∑ f, d f * (e f - 1)) (hρ : ρ ≤ δ / 20)
    (ha : w230125 < α + ρ) (hb : w683657 < 1 / 2 + ρ) (hΛ : (1 + 3 * |C|) * 4 / δ ≤ Λ) (hγ : γ ≤ T * ((w230125 + w683657) * Λ + C)) :
    γ < ∑ f, d f * g f := by
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have w009943 : (1 + 3 * |C|) * 4 ≤ Λ * δ := by rwa [div_le_iff₀ hδ] at hΛ
  set S := ∑ f, d f * e f
  set E := ∑ f, d f * (e f - 1)
  have hS : C * S ≤ |C| * (3 / 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Finset.sum_nonneg fun f _ => mul_nonneg (hd f) (he f))).trans
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg C))
  have hE := mul_le_mul_of_nonneg_left h₂ w437587.le
  have w694965 := mul_le_mul_of_nonneg_left hρ w437587.le
  have hτ : (w230125 + w683657) * Λ < (α + ρ + (1 / 2 + ρ)) * Λ := mul_lt_mul_of_pos_right (by linarith) w437587
  have key : (w230125 + w683657) * Λ + C < Λ * E - C * S := by linarith [le_abs_self C, abs_nonneg C]
  have sum : T * (Λ * E - C * S) = ∑ f, d f * (T * ((e f - 1) * Λ - C * e f)) := by
    simp only [S, E, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  calc γ ≤ T * ((w230125 + w683657) * Λ + C) := hγ
    _ < T * (Λ * E - C * S) := mul_lt_mul_of_pos_left key hT
    _ = _ := sum
    _ ≤ ∑ f, d f * g f := Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hg f) (hd f)

theorem w319606 {X : w213904} {D : w453802} (hA : w090859 D) (hD : w664789 X D) (hL : w291391 X) : w069126 := by
  by_contra w713276
  obtain ⟨R₀, δ, a, b, c, hδ, h₀⟩ := w082812 w713276
  obtain ⟨C, hC⟩ := hA
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (20 / δ)
  have w937546 : (0 : ℝ) < r₀ := (by positivity : (0 : ℝ) < 20 / δ).trans_le hr₀
  have hr1 : 1 ≤ r₀ :=
    Nat.one_le_cast.1 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast w937546.ne'))
  set ρ : ℝ := 1 / r₀
  have w401770 : 0 < ρ := by positivity
  have hρ : ρ ≤ δ / 20 := by
    rw [div_le_iff₀ hδ] at hr₀
    rw [div_le_div_iff₀ w937546 (by norm_num)]
    linarith
  have hlc : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) → _ := fun hu hu0 =>
    h₀.w501957 (u := _) fun i => ⟨hu0 i, hu i⟩
  have hpos : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i := fun i =>
    ⟨(h₀.pos i).1, (h₀.pos i).1.trans (h₀.pos i).2, h₀.add i ▸ by have := (h₀.pos i).1; omega⟩
  have hac : ∀ i, a i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_right _ _
  have hbc : ∀ i, b i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_left _ _
  obtain ⟨-, hα0, hα, -⟩ := hlc hac fun i => (hpos i).1
  set α := (v921748.fin a).depth R₀
  obtain ⟨w230125, w035608, w584952, w342685, hqa⟩ := w949000 hα0
    (lt_min (by linarith : α < α + ρ) (by linarith : α < 3 / 5))
  obtain ⟨w683657, w843468, w204984, w477336, hqb⟩ := w949000 (by norm_num)
    (lt_min (by linarith : (1 / 2 : ℝ) < 1 / 2 + ρ) (by norm_num : (1 / 2 : ℝ) < 3 / 5))
  have w747460 : w230125 ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (α + ρ) (3 / 5)]
  have w804262 : w683657 ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (1 / 2 + ρ) (3 / 5)]
  have w131844 : 1 / 2 < w683657 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    exact w843468
  obtain ⟨k, T, Λ, N₀, P₀, hr, hka, w777486, hn, hT, hΛ, hθ, hph, hg, w591162, w401109, w884442, w576522, hF⟩ :=
    hC r₀ ((1 + 3 * |C|) * 4 / δ) w230125 w683657 hr1 w747460 w131844.le w804262
  subst hr hka w777486
  have hk : k.w244226 := ⟨hθ,
    ⟨(NNReal.coe_pos.1 (hα0.trans_lt w035608)),
      w747460.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩,
    ⟨w131844, w804262.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩, w591162, w884442, w576522⟩
  let R := w436387 R₀ k.n
  have h : w839332 R δ a b c := ⟨h₀.1, h₀.2, h₀.3, h₀.4, h₀.5⟩
  have ha : (v921748.fin a).depth R < k.w230125 := w035608
  obtain ⟨F, w203289, w392273⟩ := h.v830027 hr1
  have hτ : ∀ l, 0 < k.τ l ∧ k.τ l < 2 ∧ ∃ q : ℚ, (k.τ l : ℝ) = q := by
    have two : (3 / 5 : ℝ≥0) < 2 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
    have hA : 0 < k.w230125 ∧ k.w230125 < 2 ∧ ∃ q : ℚ, (k.w230125 : ℝ) = q := ⟨hk.w230125.1, w747460.trans_lt two, w342685, hqa⟩
    have hB : 0 < k.w683657 ∧ k.w683657 < 2 ∧ ∃ q : ℚ, (k.w683657 : ℝ) = q :=
      ⟨lt_trans (by norm_num) w131844, w804262.trans_lt two, w477336, hqb⟩
    have h1 : (0 : ℝ≥0) < 1 ∧ (1 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((1 : ℝ≥0) : ℝ) = q := ⟨one_pos, one_lt_two, 1, by simp⟩
    have h32 : (0 : ℝ≥0) < 3 / 2 ∧ (3 / 2 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((3 / 2 : ℝ≥0) : ℝ) = q :=
      ⟨by positivity, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, 3 / 2, by push_cast; rfl⟩
    intro l
    fin_cases l
    exacts [hA, hB, hA, hB, h1, h1, h32]
  obtain ⟨W⟩ := hL R k.τ hn hτ
  have hγ : k.γ₁ < ∑ f, (v921748.fin (F.u f)).depth R * k.g (F.e f) :=
    v095923 (e := fun f => (F.e f : ℝ)) (fun f => (F.ok f).2.le) (fun f => Nat.cast_nonneg _)
      (fun f => hg _ (F.he f).1 (F.he f).2) hT hδ w203289 (by rw [mul_one_div]; exact w392273) hρ
      (lt_min_iff.1 w584952).1 (lt_min_iff.1 w204984).1 hΛ w401109
  obtain ⟨C₁, w215285, hC₁⟩ := w739276 h hk ha F hn W hγ
  obtain ⟨C₂, w628665, hC₂⟩ := w089215 h hk ha F hn W w215285
  set η := k.w353116 / (2 * (1 + C₂))
  have hη : 0 < η := by positivity
  have h0 : w668408 R k.τ 0 := by
    convert w755063 R (fun l => (hτ l).1) 0 using 1
  obtain ⟨s, hs⟩ := W.approx hD hn h0 _ (w209957 h hk ha F) hη
  have hN : 0 < s.N := div_pos s.ε_pos s.w722946
  have w354342 : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) →
      ∀ᶠ p in R.w113581, ¬ (p.2 : ℕ) ∣ u p.1 :=
    fun hu hu0 => (R.w042499 _ (h.w501957 fun i => ⟨hu0 i, hu i⟩).1
      (.of_forall fun i => by simp [w220534, (hu0 i).ne'])).mono
        fun p hp hd => hp (Int.natCast_dvd_natCast.2 hd)
  obtain ⟨p, hp, w619423, w740289, hb, hc⟩ := (hs.and <| ((W.w641148.const_mul_atTop hN).eventually_ge_atTop
    (max N₀ (max P₀ 1))).and <| (W.small s.N).and <| (w354342 hbc fun i => (hpos i).2.1).and
    (w354342 (fun _ => le_rfl) fun i => (hpos i).2.2)).exists
  have : Fact (p.2 : ℕ).Prime := ⟨p.2.2⟩
  set N := s.N * W.σ p
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) ((le_max_right _ _).trans w619423)
  have w291740 : N ≤ (p.2 : ℕ) := le_trans (by nlinarith [pow_le_pow_left₀ zero_le_one hN1 2]) w740289
  have w612022 : k.w872074 D p.2 N :=
    hF p.2 N (((le_max_left _ _).trans ((le_max_right _ _).trans w619423)).trans w291740)
      ((le_max_left _ _).trans w619423) w740289
  obtain ⟨ℓ, hℓ, hq⟩ := hp
  have hr : 0 ≤ η * ℓ := by positivity
  have w218117 : ∀ q ∈ k.w140197 F, w919496.rel (W.ev s q.1) (W.ev s q.2) ≤ η * ℓ := fun q hq' => by
    have := hq q (List.mem_cons_of_mem _ hq')
    rw [w970817 h hk F w612022 p.1 q hq', mul_zero, sub_zero] at this
    exact (le_abs_self _).trans this
  have hlast := hC₂ s _ hr w218117 (hC₁ s _ hr w218117)
  have w112245 := w529687 h w612022 p.1 hb hc
  have := (abs_le.1 (hq _ List.mem_cons_self)).1
  have w233689 : 2 * (1 + C₂) * η = k.w353116 := mul_div_cancel₀ _ (by positivity)
  have w342150 : 0 < η * ℓ := by positivity
  linarith [mul_le_mul_of_nonneg_left w112245 hℓ.le, congrArg (· * ℓ) w233689, mul_nonneg w628665 w342150.le]

end w357961.w560388
