module

public import P.M24752
public import P.M17583
public import P.M03106
public import P.M10356

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w406974

open w883580 w357961 w357961.w080701 w903466

variable (w : w883580.w178017)

theorem w189648 {sc : w816080} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc q a) (J' : w.w514595 sc q' a) {Δ : Type} [Fintype Δ] {c : w131897 → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : w131897 → ZMod q'} (hX' : w369767 X')
    (w658256 : Indep X' c) (κ : Δ → ℤ) {X : w131897 → ZMod q} (hX : w369767 X) {τ₀ : ℝ} (w242663 : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : v780494 (fun o => w136914 X o ≠ κ (c o) + w136914 X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ w851296 w.A.tow058570 c) (J'.Y X' ⊞₂ w851296 w.A.tow058570 c) ≤
      50 * sc.e + 4 * w176568 (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.w282656
  have w363424 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.A.w420401 P (J.Y X) ⊞₂ w.A.w420401 P (w851296 w.A.tow058570 c))
        (w.A.w420401 P (J'.Y X') ⊞₂ w.A.w420401 P (w851296 w.A.tow058570 c)) ≤ 2 * sc.e + 4 * w176568 (τ₀ + sc.τ) sc.T := by
    have n₁ : sc.ω.w953472 sc.e _ := J.names X hX
    have n₂ : sc.ω.w953472 sc.e _ := J'.names X' hX'
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω n₁ n₂)
      (by linarith [le_trans sc.w174030 (one_div_le_one_div_of_le (by norm_num) sc.w487912)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have w683593 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 w768970) (Nat.cast_nonneg _)).trans sc.w746105
    obtain ⟨E', w783851, w237958, w745764, -⟩ := w467527 hX' w658256 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have w091341 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w363424]
      push_cast
      have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
      linarith only [w773064, J'.hat]
    obtain ⟨E, w730890⟩ : ∃ E : w131897 → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have w800729 := Indep.w381272 w783851 w237958 (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have w904687 : w369767 E := by rw [w730890]; exact w800729.1
    have w515585 : w239044 (sc.τ / 10) E (fun o => κ (c o) + w136914 X' o) := by
      refine ⟨w904687, ?_⟩
      refine le_trans (v724198.w344807 (A := fun ω => E ω ≠ w398963 ((P : ℕ) ^ sc.n) (fun o => κ (c o) + w136914 X' o) ω)
        (B := fun ω => E' ω ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [w398963] at hB ⊢
      rw [w730890]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, w636585⟩ := J.w624427 w hX P hP
    have w081106 : w239044 (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + w136914 X' o) := w239044.w043208 w636585 hpr
    have w713276 : v780494 (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (w239044.w652197 w081106 w515585).trans (by linarith)
    have hcf := w.w358116 P J.w321324 J.le_one (w239044.w405995 w636585) w904687 w713276 w242663 w683593
    have w074268 : w239044 sc.τ E' (w136914 X') := ⟨w783851, by linarith⟩
    have d₁ := h₁ E₀ (w239044.mono w636585 (by linarith))
    have d₂ := h₂ E' w074268
    have hcone : w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c = w.v439092 P sc.n a E' ⊞₂ w851296 (w.A.res P) c := by
      simp only [w178017.v439092, dif_pos h7]
      rw [← (w.core P).w740514 hc, ← (w.core P).w046540, ← (w.core P).w046540]
      congr 1
      have hs := w883580.Cone.w465249 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.w321324
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) w783851 w237958
      simp only [one_smul] at hs
      rw [w730890]
      exact hs
    rw [w405871 P hc]
    calc dist (w.A.w420401 P (J.Y X) ⊞₂ w851296 (w.A.res P) c) (w.A.w420401 P (J'.Y X') ⊞₂ w851296 (w.A.res P) c)
        ≤ dist (w.A.w420401 P (J.Y X) ⊞₂ w851296 (w.A.res P) c) (w.v439092 P sc.n a E₀ ⊞₂ w851296 (w.A.res P) c) +
          dist (w.v439092 P sc.n a E₀ ⊞₂ w851296 (w.A.res P) c) (w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c) +
          dist (w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c) (w.A.w420401 P (J'.Y X') ⊞₂ w851296 (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * w176568 (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (w933315 _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (w933315 _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (w933315 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * w176568 (τ₀ + sc.τ) sc.T := by ring
  have hH : H c ≤ sc.G := by
    have h1 := w340130 hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.w487912]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.w935568]
  have hG : 100 ≤ sc.G := le_trans sc.w487912 sc.w935568
  have he : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 := le_trans sc.w174030 (by rw [div_le_one (by linarith [sc.w487912])]; linarith [sc.w487912])
  have hF0 : (w851296 w.A.tow058570 c).v463997 = 0 := (w.A.tow058570.w292090 (w437213 hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have w922682 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := w443747 w hc hsq he he1 (by rw [w922682]; exact hH)
  rw [w922682] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.w560566 sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) w892596
  linarith

end w920300.w648824.w406974
