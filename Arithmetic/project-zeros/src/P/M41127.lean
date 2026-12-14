module

public import P.M24752
public import P.M17583
public import P.M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208

open w883580 w357961 w357961.w080701 w903466

variable (w : w883580.w178017)

theorem w991921 {sc : w816080} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc q a) (J' : w.w514595 sc q' a) {w856897 : ℕ} (w815254 : 1 ≤ w856897)
    (hcop : ∀ P ∈ sc.ω.S, Nat.Coprime w856897 P) {Δ : Type} [Fintype Δ] {c : w131897 → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : w131897 → ZMod q'} (hX' : w369767 X')
    (w658256 : Indep X' c) (κ : Δ → ℤ) {X : w131897 → ZMod q} (hX : w369767 X)
    (hpr : v780494 (fun o => w136914 X o ≠ κ (c o) + w856897 * w136914 X' o) ≤ sc.τ / 4) :
    dist (J.Y X ⊞₂ w851296 w.A.tow058570 c) (J'.Y X' ⊞₂ w851296 w.A.tow058570 c) ≤ 50 * sc.e := by
  have hτ : 0 < sc.τ := sc.w282656
  have w363424 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.A.w420401 P (J.Y X) ⊞₂ w.A.w420401 P (w851296 w.A.tow058570 c))
        (w.A.w420401 P (J'.Y X') ⊞₂ w.A.w420401 P (w851296 w.A.tow058570 c)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.w953472 sc.e _ := J.names X hX
    have n₂ : sc.ω.w953472 sc.e _ := J'.names X' hX'
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω n₁ n₂)
      (by linarith [le_trans sc.w174030 (one_div_le_one_div_of_le (by norm_num) sc.w487912)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    obtain ⟨E', w783851, w237958, w745764, -⟩ := w467527 hX' w658256 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have w091341 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w363424]
      push_cast
      have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
      linarith only [w773064, J'.hat]
    have w167009 : Nat.Coprime w856897 ((P : ℕ) ^ sc.n) := Nat.Coprime.pow_right _ (hcop P hP)
    obtain ⟨β, w971392⟩ : ∃ β : (ZMod ((P : ℕ) ^ sc.n))ˣ, (β : ZMod ((P : ℕ) ^ sc.n)) = (w856897 : ZMod _) :=
      ⟨ZMod.unitOfCoprime w856897 w167009, ZMod.coe_unitOfCoprime w856897 w167009⟩
    have hb := Indep.w381272 w783851 w237958 (fun _ => Units.mulLeft β)
    have w522971 : w369767 (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) := hb.1
    have w211779 : Indep (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) c := hb.2
    obtain ⟨E, w730890⟩ : ∃ E : w131897 → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) :=
      ⟨_, rfl⟩
    have w800729 := Indep.w381272 w783851 w237958
      (fun d => (Units.mulLeft β).trans (Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
    have w904687 : w369767 E := by rw [w730890]; exact w800729.1
    have w515585 : w239044 sc.τ E (w136914 X) := by
      refine ⟨w904687, ?_⟩
      have hsum := v724198.w268309 (B := fun ω => E' ω ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 X') ω)
        (C := fun ω => w136914 X ω ≠ κ (c ω) + w856897 * w136914 X' ω)
        (A := fun ω => E ω ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [w398963] at hB ⊢
        rw [w730890]
        beta_reduce
        rw [hC, hB, w971392]
        push_cast
        ring
    have w074268 : w239044 sc.τ E' (w136914 X') := ⟨w783851, by linarith⟩
    have d₁ := h₁ E w515585
    have d₂ := h₂ E' w074268
    have hcone : w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c = w.v439092 P sc.n a E' ⊞₂ w851296 (w.A.res P) c := by
      simp only [w178017.v439092, dif_pos h7]
      rw [← (w.core P).w740514 hc, ← (w.core P).w046540, ← (w.core P).w046540]
      congr 1
      have hs := w883580.Cone.w465249 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.w321324
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) w522971 w211779
      have hu := w883580.Cone.w865065 (w.sys P h7) J.w321324 β w783851
      simp only [one_smul] at hs
      rw [hu] at hs
      rw [w730890]
      exact hs
    rw [w405871 P hc]
    calc dist (w.A.w420401 P (J.Y X) ⊞₂ w851296 (w.A.res P) c) (w.A.w420401 P (J'.Y X') ⊞₂ w851296 (w.A.res P) c)
        ≤ dist (w.A.w420401 P (J.Y X) ⊞₂ w851296 (w.A.res P) c) (w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c) +
          dist (w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c) (w.A.w420401 P (J'.Y X') ⊞₂ w851296 (w.A.res P) c) :=
          dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (w933315 _ _ _ _) ?_) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (w933315 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e := by ring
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

end w920300.v476208
