module

public import P.M36528
public import P.M87224

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w668215
variable {P : Type} {G : w615083 P}

theorem w139462 {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hc : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
  have := (h.hasFDerivAt.lim k hc).mono_left Nat.hyperfilter_le_atTop
  simpa [div_eq_inv_mul] using this

theorem w805392 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.w281695 (G.w281695 a b r) b τ) = G.d q (G.w281695 a b (r + τ * (1 - r))) := by
  have h0 : 0 ≤ τ * (1 - r) := mul_nonneg hτ.1 (sub_nonneg.2 hr.2)
  have hm : r + τ * (1 - r) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by nlinarith [hr.2, hτ.2]⟩
  refine (w894271 _ (w164988 G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [w517370 G a b hr hm, w631648 G a b hr, sub_add_cancel_left, abs_neg, abs_of_nonneg h0, mul_assoc]
  · rw [w631648 G a b hm, w631648 G a b hr]; ring

theorem w705300 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.w281695 (G.w281695 a b r) a τ) = G.d q (G.w281695 a b (r - τ * r)) := by
  have h0 : 0 ≤ τ * r := mul_nonneg hτ.1 hr.1
  have hm : r - τ * r ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [hr.1, hτ.2], by linarith [hr.2]⟩
  refine (w894271 _ (w164988 G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [w517370 G a b hr hm, G.v866139 _ a, w087353 G a b hr, sub_sub_cancel, abs_of_nonneg h0, mul_assoc]
  · rw [G.v866139 _ a, G.v866139 _ a, w087353 G a b hm, w087353 G a b hr]; ring

noncomputable def v532100 {Q : Type} (w617739 : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then w617739 b (t / β) else w617739 a (-t / α)

namespace w848504
variable {Q : Type} {G₁ : v412880 Q} {w617739 : P → ℝ → Q}

theorem w618434 {z a b : P} (h : w848504 G z G₁ w617739) (hab : G.d a b = G.d z a + G.d z b) (ha : 0 < G.d z a)
    (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (v532100 w617739 a b (G.d z a) (G.d z b) s) (v532100 w617739 a b (G.d z a) (G.d z b) t) = |s - t| := by
  have w224517 : ∀ s t : ℝ, 0 ≤ s → t < 0 → G₁.d (w617739 a (-t / G.d z a)) (w617739 b (s / G.d z b)) = s - t := fun s t hs ht => by
    rw [h.w227008 hab (div_nonneg (by linarith) ha.le) (div_nonneg hs hb.le), div_mul_cancel₀ _ ha.ne',
      div_mul_cancel₀ _ hb.ne']
    ring
  unfold v532100
  split_ifs with hs ht ht
  · rw [h.w014641 b (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div, abs_of_pos hb,
      div_mul_cancel₀ _ hb.ne']
  · rw [G₁.v866139, w224517 s t hs (not_le.1 ht), abs_of_nonneg (by linarith)]
  · rw [w224517 t s ht (not_le.1 hs), abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [h.w014641 a (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div, abs_div,
      abs_of_pos ha, div_mul_cancel₀ _ ha.ne', neg_sub_neg, abs_sub_comm]

theorem w705690 {a b q : P} {r κ : ℝ} (h : w848504 G (G.w281695 a b r) G₁ w617739) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : HasDerivAt (fun s => G.d q (G.w281695 a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (w617739 q s) (v532100 w617739 a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.w281695 a b r)) * κ * t + (s * G.d q (G.w281695 a b r)) ^ 2 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hr.1
  have h1 := sub_pos.2 hr.2
  unfold v532100
  split_ifs with ht
  · have hτ : 0 ≤ t / ((1 - r) * G.d a b) := by positivity
    refine (h.w328603 b q hs hτ ((w139462        hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [w979913 hτ] with n         ⟨hn, hn'⟩
      rw [w805392 a b q hr' hn', G.v866139       _ q]
      congr 4
      field_simp
    · rw [w631648 G a b hr', G.v866139 _ q]
      field_simp
      ring
  · have hτ : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) (by positivity)
    refine (h.w328603 a q hs hτ ((w139462 hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [w979913 hτ] with n ⟨hn, hn'⟩
      rw [w705300 a b q hr' hn', G.v866139 _ q]
      congr 4
      field_simp
      ring
    · rw [G.v866139 _ a, w087353 G a b hr', G.v866139 _ q]
      field_simp
      ring

theorem w266305 {a b q : P} {r θ : ℝ} (h : w848504 G (G.w281695 a b r) G₁ w617739) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.w281695 a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (v532100 w617739 a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (v532100 w617739 a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    w514807 G₁ (v532100 w617739 a b (r * G.d a b) ((1 - r) * G.d a b)) (w617739 q s)
      (s • G.d q (G.w281695 a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hdist : ∀ t : ℝ, dist (s • G.d q (G.w281695 a b r) • !₂[Real.cos θ, Real.sin θ] : v297605) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.w281695 a b r)) * Real.cos θ * t + (s * G.d q (G.w281695 a b r)) ^ 2 := fun t => by
    simp only [w624310, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s * G.d q (G.w281695 a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine w176920 G₁ hγ (fun t => (h.w705690 hr hab hd hs t).trans_eq (hdist t).symm) 0 ?_
  refine (pow_left_inj₀ (G₁.w147118 ..) dist_nonneg two_ne_zero).1 ?_
  rw [hdist, v532100, ite_eq_left le_rfl, zero_div, G₁.v866139, h.w171398 b q hs, G.v866139 _ q]
  ring

end w848504

theorem w822960 {Q₁ : Type} {G₁ : w615083 Q₁} {w617739 : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : w848504 G (G.w281695 a b r) G₁.tov412880 w617739) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.w281695 a b s)) (-Real.cos θ * G.d a b) r) {A B Q : v297605}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.w281695 a b r) • !₂[Real.cos θ, Real.sin θ]) (w146387 : 0 < Q 1) {T : ℝ} (hT : 1 < T) :
    ∃ f : v297605 → Q₁, (∀ p ∈ {w : v297605 | 0 ≤ w 1 ∧ w 1 < T * Q 1}, ∀ p' ∈ {w : v297605 | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      G₁.d (f p) (f p') = dist p p') ∧ ∀ i, G₁.d (f (![A, B, Q] i)) (w617739 (![a, b, q] i) 1) = 0 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have w404670 : 0 < T := one_pos.trans hT
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have ha : G.d (G.w281695 a b r) a = r * G.d a b := by rw [G.v866139, w087353 G a b hr']
  have hb := w631648 G a b hr'
  have hγ := h.w618434 (a := a) (b := b) (by rw [ha, hb]; ring) (ha ▸ hα) (hb ▸ hβ)
  rw [ha, hb] at hγ
  have w196455 := h.w266305 hr hd hab hγ w404670.le
  rw [← hQ] at w196455
  obtain ⟨f, hf, w702938⟩ := w644767 G₁ hγ (Q := T • Q) (mul_pos w404670 w146387) w196455
  have w857992 : ∀ s, G₁.d (f !₂[s, 0]) (v532100 w617739 a b (r * G.d a b) ((1 - r) * G.d a b) s) = 0 := fun s => by
    have := w702938 s 0 one_pos
    rw [sub_zero, one_smul, zero_smul, add_zero] at this
    rw [this, w132621]
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · have := w857992 (-(r * G.d a b))
    rwa [v532100, ite_eq_right (by linarith), neg_neg, div_self hα.ne', ← hA] at this
  · have := w857992 ((1 - r) * G.d a b)
    rwa [v532100, ite_eq_left hβ.le, div_self hβ.ne', ← hB] at this
  · have hl : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
    have hf := w702938 0 T⁻¹ hl
    have w167635 : ((1 - T⁻¹) • !₂[0, 0] + T⁻¹ • T • Q : v297605) = Q := by
      ext i; fin_cases i <;> simp [w404670.ne']
    rw [w167635, v532100, ite_eq_left le_rfl, zero_div] at hf
    show G₁.d (f Q) (w617739 q 1) = 0
    rw [hf, G₁.v866139]
    refine w164988 G₁ ⟨inv_nonneg.2 w404670.le, hl.le⟩ (le_of_eq ?_) (le_of_eq ?_)
    · rw [h.w171398 b q zero_le_one, h.w171398 b q w404670.le]
      field_simp
    · rw [h.w014641 q zero_le_one w404670.le, h.w171398 b q w404670.le, abs_of_nonpos (by linarith)]
      field_simp
      ring

theorem w901870 (h : ℝ) : Convex ℝ {w : v297605 | 0 ≤ w 1 ∧ w 1 < h} :=
  (convex_Ico (0 : ℝ) h).is_linear_preimage (f := fun w : v297605 => w 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem w670284 {h : ℝ} {c : v297605} (h0 : 0 < c 1) (h1 : c 1 < h) : {w : v297605 | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  (by fun_prop : Continuous fun w : v297605 => w 1).continuousAt.preimage_mem_nhds (Ico_mem_nhds h0 h1)

theorem w773758 (G : w615083 P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.w281695 a b r))
    (hd : HasDerivAt (fun s => G.d q (G.w281695 a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : v297605) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.w281695 a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.w735106 ∧ (∀ O, G.v974137 O → F'.v974137 O) ∧
      ∀ (x : w048932 P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.w185712 N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, w617739, w245098, w107972, hcone⟩ := w686946 G (G.w281695 a b r)
  have w146387 : 0 < Q 1 := by simpa [hQ] using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hT : 1 < 1 + c 1 / Q 1 := lt_add_of_pos_right _ (div_pos hc w146387)
  have w244452 : (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 := by field_simp
  obtain ⟨f, hf, w085086⟩ := w822960 hcone hr hab hd hA hB hQ w146387 hT
  rw [w244452] at hf
  have hH := w901870 (Q 1 + c 1)
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : v297605 | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := fun i => by
    fin_cases i
    · simpa [hA] using add_pos w146387 hc
    · simpa [hB] using add_pos w146387 hc
    · simpa [w146387.le] using hc
  obtain ⟨F', hhom, w768060, hle⟩ := G₁.w712004 f _ hH c (w670284 hc (lt_add_of_pos_left _ w146387)) hf
  refine ⟨F', hhom, fun O hO => w768060 O (w245098 O hO), fun x N ε l hN hε hl w329077 => ?_⟩
  have w399197 : ∀ v, G₁.d (w617739 (x.y v) 1) (f (∑ j, l v j • ![A, B, Q] j)) ≤ ε := fun v => by
    refine w062871 _ hε ((v319330 _ f _ hH hf _ hmem _ (hl v).1 (hl v).2 _).trans (le_trans ?_ (w329077 v)))
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ((hl v).1 i)
    rw [w894271 _ (w085086 i)]
    exact pow_le_pow_left₀ (G₁.w147118 ..) (hcone.w259407 _ _) 2
  have h1 := hle { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } fun v => by
    rw [add_sub_cancel]
    exact hH.sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
  have h2 := G₁.w596918 (x := { x with y := fun v => w617739 (x.y v) 1 }) hN _ hε w399197
  simp only [add_sub_cancel] at h1
  exact h1.trans (h2.trans (add_le_add_left (w107972 x) _))

end w668215

end w357961
