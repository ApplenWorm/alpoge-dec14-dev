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
  have hn : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) (hyperfilter ℕ) atTop := by
    simpa using tendsto_natCast_atTop_atTop.mono_left
      (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  simpa [div_eq_inv_mul] using h.hasFDerivAt.lim k hn

theorem w805392 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.w281695 (G.w281695 a b r) b τ) = G.d q (G.w281695 a b (r + τ * (1 - r))) := by
  have h1 := mul_le_mul_of_nonneg_right hτ.2 (sub_nonneg.2 hr.2)
  refine w894271 _ (w164988 G ⟨by nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hr.2), hr.1],
    by linarith [hr.2]⟩ ((G.w707229 a (G.w281695 a b r) _).trans_eq ?_) (le_of_eq ?_)) q
  · rw [w087353 G a b hr, w087353 G _ b hτ, w631648 G a b hr]; ring
  · rw [w631648 G _ b hτ, w631648 G a b hr]; ring

theorem w705300 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.w281695 (G.w281695 a b r) a τ) = G.d q (G.w281695 a b (r - τ * r)) := by
  have hza : G.d (G.w281695 a b r) a = r * G.d a b := by rw [G.v866139, w087353 G a b hr]
  have h1 := mul_le_mul_of_nonneg_right hτ.2 hr.1
  refine w894271 _ (w164988 G
    ⟨by linarith [hr.1], by linarith [hr.2, mul_nonneg hτ.1 hr.1]⟩
    (le_of_eq ?_) ((G.w707229 _ (G.w281695 a b r) b).trans_eq ?_)) q
  · rw [G.v866139, w631648 G _ a hτ, hza]; ring
  · rw [G.v866139 _ (G.w281695 a b r), w087353 G _ a hτ, hza, w631648 G a b hr]; ring

noncomputable def v532100 {Q : Type} (w617739 : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then w617739 b (t / β) else w617739 a (-t / α)

namespace w848504
variable {Q : Type} {G₁ : v412880 Q} {w617739 : P → ℝ → Q}

theorem w618434 {z a b : P} (h : w848504 G z G₁ w617739) (hab : G.d a b = G.d z a + G.d z b)
    (ha : 0 < G.d z a) (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (v532100 w617739 a b (G.d z a) (G.d z b) s) (v532100 w617739 a b (G.d z a) (G.d z b) t) =
      |s - t| := by
  have key : ∀ u v : ℝ, 0 ≤ u → v < 0 →
      G₁.d (w617739 b (u / G.d z b)) (w617739 a (-v / G.d z a)) = |u - v| := fun u v hu w573381 => by
    rw [G₁.v866139, h.w227008 hab (div_nonneg (by linarith) ha.le) (div_nonneg hu hb.le),
      div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne', abs_of_nonneg (by linarith)]
    ring
  unfold v532100
  split_ifs with hs ht ht
  · rw [h.w014641 _ (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div,
      abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
  · exact key s t hs (not_le.1 ht)
  · rw [G₁.v866139, key t s ht (not_le.1 hs), abs_sub_comm]
  · rw [h.w014641 _ (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div,
      abs_div, abs_of_pos ha, div_mul_cancel₀ _ ha.ne', abs_sub_comm s t]
    congr 1; ring

theorem w705690 {a b q : P} {r κ : ℝ} (h : w848504 G (G.w281695 a b r) G₁ w617739)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.w281695 a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (w617739 q s) (v532100 w617739 a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.w281695 a b r)) * κ * t + (s * G.d q (G.w281695 a b r)) ^ 2 := by
  obtain ⟨hr0, hr1⟩ := hr
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0.le, hr1.le⟩
  have hk := w139462 hd (t / G.d a b)
  have w904699 : G.d (G.w281695 a b r) q = G.d q (G.w281695 a b r) := G.v866139 ..
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
  unfold v532100
  split_ifs with ht
  · have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr1) hab
    refine (h.w328603 b q hs (div_nonneg ht hβ.le) (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [w979913 (div_nonneg ht hβ.le)] with n ⟨hn, hm⟩
      rw [w805392 a b q hr' hm, w904699]
      congr 4; field_simp
    · rw [w631648 G a b hr', div_mul_cancel₀ _ hβ.ne', w904699]; field_simp; ring
  · have hα : 0 < r * G.d a b := mul_pos hr0 hab
    have ht' : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) hα.le
    refine (h.w328603 a q hs ht' (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [w979913 ht'] with n ⟨hn, hm⟩
      rw [w705300 a b q hr' hm, w904699]
      congr 4; field_simp; ring
    · rw [G.v866139 _ a, w087353 G a b hr', div_mul_cancel₀ _ hα.ne', w904699]; field_simp; ring

theorem w266305 {a b q : P} {r θ : ℝ} (h : w848504 G (G.w281695 a b r) G₁ w617739)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.w281695 a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (v532100 w617739 a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (v532100 w617739 a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    w514807 G₁ (v532100 w617739 a b (r * G.d a b) ((1 - r) * G.d a b)) (w617739 q s)
      (s • G.d q (G.w281695 a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hX : ∀ t, dist (s • G.d q (G.w281695 a b r) • !₂[Real.cos θ, Real.sin θ] : v297605) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.w281695 a b r)) * Real.cos θ * t + (s * G.d q (G.w281695 a b r)) ^ 2 :=
    fun t => by
      rw [w624310]; simp
      linear_combination (s * G.d q (G.w281695 a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine w176920 G₁ hγ (fun t => (h.w705690 hr hab hd hs t).trans_eq (hX t).symm) 0 ?_
  rw [← pow_left_inj₀ (G₁.w147118 ..) dist_nonneg two_ne_zero, hX, v532100, if_pos le_rfl, zero_div,
    G₁.v866139, h.w171398 _ _ hs, G.v866139]
  ring

end w848504

theorem w822960 {Q₁ : Type} {G₁ : w615083 Q₁} {w617739 : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : w848504 G (G.w281695 a b r) G₁.tov412880 w617739) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.w281695 a b s)) (-Real.cos θ * G.d a b) r) {A B Q : v297605}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.w281695 a b r) • !₂[Real.cos θ, Real.sin θ]) (w146387 : 0 < Q 1) {T : ℝ}
    (hT : 1 < T) :
    ∃ f : v297605 → Q₁, (∀ p ∈ {w : v297605 | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      ∀ p' ∈ {w : v297605 | 0 ≤ w 1 ∧ w 1 < T * Q 1}, G₁.d (f p) (f p') = dist p p') ∧
        ∀ i, G₁.d (f (![A, B, Q] i)) (w617739 (![a, b, q] i) 1) = 0 := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have hza : G.d (G.w281695 a b r) a = r * G.d a b := by rw [G.v866139, w087353 G a b hr']
  have hzb := w631648 G a b hr'
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have hγ := h.w618434 (a := a) (b := b) (by rw [hza, hzb]; ring) (hza ▸ hα) (hzb ▸ hβ)
  rw [hza, hzb] at hγ
  have w404670 : 0 < T := by linarith
  obtain ⟨f, hf, hf'⟩ := w644767 G₁ hγ (q := w617739 q T) (Q := T • Q) (mul_pos w404670 w146387)
    (by rw [hQ]; exact h.w266305 hr hd hab hγ w404670.le)
  have e0 : ∀ s, f !₂[s, 0] = G₁.w281695 (v532100 w617739 a b _ _ s) (w617739 q T) 0 := fun s => by
    simpa using hf' s 0 zero_lt_one
  have w857782 : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · show G₁.d (f A) (w617739 a 1) = 0
    rw [hA, e0, v532100, if_neg (not_le.2 (by linarith)), neg_neg, div_self hα.ne']
    exact w132621 G₁ _ _
  · show G₁.d (f B) (w617739 b 1) = 0
    rw [hB, e0, v532100, if_pos hβ.le, div_self hβ.ne']
    exact w132621 G₁ _ _
  · have e := hf' 0 T⁻¹ w857782
    rw [smul_smul, inv_mul_cancel₀ w404670.ne', one_smul,
      show (1 - T⁻¹) • (!₂[0, 0] : v297605) = 0 by ext j; fin_cases j <;> simp, zero_add] at e
    show G₁.d (f Q) (w617739 q 1) = 0
    rw [e, v532100, if_pos le_rfl, zero_div, G₁.v866139]
    refine w164988 G₁ ⟨(inv_pos.2 w404670).le, w857782.le⟩ ?_ ?_
    · rw [h.w171398 _ _ zero_le_one, h.w171398 _ _ w404670.le, one_mul, inv_mul_cancel_left₀ w404670.ne']
    · rw [h.w014641 _ zero_le_one w404670.le, h.w171398 _ _ w404670.le, abs_sub_comm,
        abs_of_pos (by linarith)]
      exact le_of_eq (by field_simp)

theorem w901870 (h : ℝ) : Convex ℝ {w : v297605 | 0 ≤ w 1 ∧ w 1 < h} :=
  have hl : IsLinearMap ℝ fun w : v297605 => w 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  (convex_halfSpace_ge hl 0).inter (convex_halfSpace_lt hl h)

theorem w670284 {h : ℝ} {c : v297605} (h0 : 0 < c 1) (h1 : c 1 < h) :
    {w : v297605 | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  mem_of_superset ((isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : v297605 →L[ℝ] ℝ).continuous
    ).mem_nhds ⟨h0, h1⟩) fun _ hw => ⟨hw.1.le, hw.2⟩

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
  have w146387 : 0 < Q 1 := by
    rw [hQ]; simpa using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  obtain ⟨f, hf, w784771⟩ := w822960 hcone hr hab hd hA hB hQ w146387
    (lt_add_of_pos_right 1 (div_pos hc w146387))
  rw [show (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 by field_simp] at hf
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : v297605 | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := by
    intro i; fin_cases i <;> simp [hA, hB, hc, w146387.le] <;> linarith
  obtain ⟨F', hhom, w768060, hle⟩ := G₁.w712004 f _ (w901870 _) c
    (w670284 hc (by linarith)) hf
  refine ⟨F', hhom, fun O hO => w768060 O (w245098 O hO), fun x N ε l hN hε hl w329077 => ?_⟩
  calc _ ≤ G₁.val { x with y := fun v => f (∑ j, l v j • ![A, B, Q] j) } :=
        (hle _ fun v => by
          simpa using (w901870 _).sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
          ).trans_eq (by simp)
    _ ≤ G₁.val { x with y := fun v => w617739 (x.y v) 1 } + ε * N :=
      G₁.w596918 (x := { x with y := fun v => w617739 (x.y v) 1 }) hN _ hε fun v => by
        refine w062871 _ hε ((v319330 _ f _ (w901870 _) hf _ hmem _ (hl v).1 (hl v).2
          _).trans ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _)
            ((hl v).1 i)).trans (w329077 v)))
        rw [w894271 _ (w784771 i)]
        exact pow_le_pow_left₀ (G₁.w147118 ..) (hcone.w259407 _ _) 2
    _ ≤ G.val x + ε * N := by linarith [w107972 x]

end w668215

end w357961
