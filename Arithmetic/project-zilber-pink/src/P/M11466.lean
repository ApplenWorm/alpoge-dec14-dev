module
public import P.M47972
public import P.M30227
public import P.M45441
public import P.M91936

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017)

theorem w858911 {σ : Type} (s : Finset σ) {N : ℕ} (hs : s.card ≤ N) (p : σ → w.A.M.F)
    (hp0 : ∀ i ∈ s, (p i).v463997 = 0) {R δ S E : ℝ} (B e : σ → ℝ) (hp : ∀ i ∈ s, w.v090508 (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) (hE : E = ∑ i ∈ s, e i + 4 * N * δ) :
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (∑ i ∈ s, B i + N * 2000 * S * Real.log (2 * S / δ)) ∧
      dist v (w381257 s p) ≤ E ∧ ∀ ν : v746865.v001272 w.A,
        w.d.w664959 ν v ≤ ∑ i ∈ s, (B i - w228578 ν (p i)) + N * 2000 * S * Real.log (2 * S / δ) + E * w606687 ν := by
  classical
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have w076856 : 0 ≤ E - ∑ i ∈ s, e i := by rw [hE]; simp only [add_sub_cancel_left]; positivity
  rcases s.eq_empty_or_nonempty with rfl | w713276
  · have hK : 0 ≤ (N : ℝ) * 2000 * S * Real.log (2 * S / δ) := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · simp [h0]
      · have hN : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        have w578794 : R + 2 ≤ S := by rw [hS]; nlinarith
        have hl : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
        positivity
    simp only [Finset.sum_empty] at w076856 ⊢
    refine ⟨0, (IsRat.v665726 w.w727006).mono (by linarith) (by linarith), ?_, fun ν => ?_⟩
    · simp [w381257]
      linarith
    · rw [w713359]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ E) (w874321 ν)
      linarith
  · have hN1 : 1 ≤ N := le_trans (Finset.card_pos.mpr w713276) hs
    have w271105 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have w578794 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
    have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
    have key : ∀ i ∈ s, ∃ q : w.A.M.F, w.A.w152852 q ∧ w510657 q δ (R + 2) ∧ w.d.D q ≤ B i ∧
        dist q (p i) ≤ e i + 2 * δ ∧ |q.v463997| ≤ 2 * δ := fun i hi => w230864 w (hp i hi) hδ hδ1
    choose! q hq using key
    have w424023 := w145776 w hδ hδ1 hR hS (s.toList.map q) (by simpa using hs) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_toList] at hi
      exact ⟨(hq i hi).1, (hq i hi).2.1⟩)
    have hsum : ∀ f : w.A.M.F → ℝ, ((s.toList.map q).map f).sum = ∑ i ∈ s, f (q i) := fun f => by
      rw [List.map_map]
      exact Finset.sum_map_toList s _
    have hlen : (s.toList.map q).length = s.card := by simp
    have hne' : s.toList.map q ≠ [] := by simpa using w713276.ne_empty
    have hy : (s.toList.map q).foldr (· ⊞₂ ·) 0 = w381257 s q := rfl
    rw [hy, hlen] at w424023
    obtain ⟨hfin, w113729, w292515⟩ := w424023
    have w850081 : |(w381257 s q).v463997| ≤ 2 * N * δ := by
      rw [w586851]
      calc |∑ i ∈ s, (q i).v463997| ≤ ∑ i ∈ s, |(q i).v463997| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ s, 2 * δ := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.2
        _ = s.card * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * N * δ := by nlinarith
    have w877104 : dist (w381257 s q) (w381257 s p) ≤ ∑ i ∈ s, e i + 2 * s.card * δ := by
      calc dist (w381257 s q) (w381257 s p) ≤ ∑ i ∈ s, dist (q i) (p i) := w121177 s q p
        _ ≤ ∑ i ∈ s, (e i + 2 * δ) := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.1
        _ = ∑ i ∈ s, e i + 2 * s.card * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    have w515696 : ∀ ν : v746865.v001272 w.A, ∀ i ∈ s,
        w.d.w664959 ν (q i) ≤ B i - w228578 ν (p i) + (e i + 2 * δ) * w606687 ν := by
      intro ν i hi
      have h1 := (abs_le.mp (w799140 ν (q i) (p i))).1
      have h2 := mul_le_mul_of_nonneg_right (hq i hi).2.2.2.1 (w874321 ν)
      have h3 := (hq i hi).2.2.1
      rw [w662189]
      linarith
    refine ⟨(w381257 s q).w219048, ⟨?_, w766844 _, ?_, ?_⟩, ?_, fun ν => ?_⟩
    · rw [w560912.w219048]
      exact hfin.v933416 _
    · have hm := w113729 hne'
      have hr : w032032 (w381257 s q) S := w032032.mono ⟨hm.2.1, hm.2.2⟩ (by nlinarith)
      have h := hr.v933416 (-(w381257 s q).v463997)
      rw [abs_neg] at h
      rw [w560912.w219048]
      exact w032032.mono h (by nlinarith)
    · rw [w145007]
      have h := w292515 (v746865.v001272.triv w.A)
      rw [hsum] at h
      simp only [v622112.w115126] at h
      have h2 : ∑ i ∈ s, w.d.D (q i) ≤ ∑ i ∈ s, B i := Finset.sum_le_sum fun i hi => (hq i hi).2.2.1
      have h4 : (s.card : ℝ) * (2000 * S * Real.log (2 * S / δ)) ≤ N * (2000 * S * Real.log (2 * S / δ)) :=
        mul_le_mul_of_nonneg_right hcard hK
      linarith
    · calc dist (w381257 s q).w219048 (w381257 s p) ≤ dist (w381257 s q).w219048 (w381257 s q) + dist (w381257 s q) (w381257 s p) :=
            dist_triangle _ _ _
        _ ≤ E := by
          rw [w986819, hE]
          nlinarith
    · rw [w969120]
      have h := w292515 ν
      rw [hsum] at h
      have h2 : ∑ i ∈ s, w.d.w664959 ν (q i) ≤
          ∑ i ∈ s, (B i - w228578 ν (p i) + (e i + 2 * δ) * w606687 ν) :=
        Finset.sum_le_sum fun i hi => w515696 ν i hi
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h2
      have w082701 := w874321 ν
      have h3 : (∑ i ∈ s, (e i + 2 * δ)) * w606687 ν ≤ E * w606687 ν := by
        refine mul_le_mul_of_nonneg_right ?_ w082701
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hE]
        nlinarith
      have h4 : (s.card : ℝ) * (2000 * S * Real.log (2 * S / δ)) ≤ N * (2000 * S * Real.log (2 * S / δ)) :=
        mul_le_mul_of_nonneg_right hcard hK
      linarith

theorem w848870 {w₁ p : w.A.M.F} {R₁ B₁ R B e δ S E : ℝ} (h₁ : IsRat w.d w₁ R₁ B₁) (hp0 : p.v463997 = 0)
    (hp : w.v090508 p R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR₁ : 1 ≤ R₁) (hR : 1 ≤ R) (hS : S = R₁ + R + 4)
    (hE : E = e + 8 * δ) :
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (B₁ + B + 2000 * S * Real.log (2 * S / δ)) ∧ dist v (w₁ ⊞₂ p) ≤ E ∧
      ∀ ν : v746865.v001272 w.A,
        w.d.w664959 ν v ≤ w.d.w664959 ν w₁ + B - w228578 ν p + 2000 * S * Real.log (2 * S / δ) + E * w606687 ν := by
  have hw₁ : w.v090508 w₁ R₁ (w.d.D w₁) 0 := ⟨w₁, ⟨h₁.fin, h₁.mean, h₁.range, le_rfl⟩, by simp⟩
  obtain ⟨a, ha, ham, w200276, w437290, w662719⟩ := w230864 w hw₁ hδ hδ1
  obtain ⟨b, hb, w367314, w619306, w700477, w960643⟩ := w230864 w hp hδ hδ1
  have w873088 : R₁ + 2 ≤ S := by linarith
  have w773264 : R + 2 ≤ S := by linarith
  have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have w046396 : ∀ ν : v746865.v001272 w.A, w.d.w664959 ν (a ⊞₂ b) ≤
      w.d.w664959 ν a + w.d.w664959 ν b + 2000 * S * Real.log (2 * S / δ) := fun ν =>
    w.d.w659418 ν w.w727006.box hδ (by linarith) ha hb (w510657.mono' ham w873088) (w510657.mono' w367314 w773264)
  have w850081 : |(a ⊞₂ b).v463997| ≤ 4 * δ := by
    rw [w560912.w115079]
    calc |a.v463997 + b.v463997| ≤ |a.v463997| + |b.v463997| := abs_add_le _ _
      _ ≤ 4 * δ := by linarith
  have w731726 : w.d.D w₁ ≤ B₁ := h₁.ht
  refine ⟨(a ⊞₂ b).w219048, ⟨?_, w766844 _, ?_, ?_⟩, ?_, fun ν => ?_⟩
  · rw [w560912.w219048]
    exact (ha.box hb).v933416 _
  · have hm := w510657.box hδ ham w367314
    have hr : w032032 (a ⊞₂ b) S := w032032.mono ⟨hm.2.1, hm.2.2⟩ (by linarith)
    have h := hr.v933416 (-(a ⊞₂ b).v463997)
    rw [abs_neg] at h
    rw [w560912.w219048]
    exact w032032.mono h (by linarith)
  · rw [w145007]
    have h := w046396 (v746865.v001272.triv w.A)
    simp only [v622112.w115126] at h
    linarith
  · calc dist (a ⊞₂ b).w219048 (w₁ ⊞₂ p) ≤ dist (a ⊞₂ b).w219048 (a ⊞₂ b) + dist (a ⊞₂ b) (w₁ ⊞₂ p) :=
          dist_triangle _ _ _
      _ ≤ 4 * δ + (dist a w₁ + dist b p) := by
          rw [w986819]
          exact add_le_add w850081 (w933315 a b w₁ p)
      _ ≤ E := by rw [hE]; linarith
  · rw [w969120]
    have h := w046396 ν
    have w082701 := w874321 ν
    have w350689 := (abs_le.mp (w799140 ν a w₁)).1
    have hb1 := (abs_le.mp (w799140 ν b p)).1
    have w158765 := mul_le_mul_of_nonneg_right w437290 w082701
    have hb2 := mul_le_mul_of_nonneg_right w700477 w082701
    have w238992 : (0 + 2 * δ + (e + 2 * δ)) * w606687 ν ≤ E * w606687 ν :=
      mul_le_mul_of_nonneg_right (by rw [hE]; linarith) w082701
    simp only [w662189] at h ⊢
    linarith

end w883580
