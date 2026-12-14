module
public import P.M85243
public import P.M70864
public import P.M08298
public import P.M58629
public import P.M10520
public import P.M50030
public import P.M89781
public import P.M59184
public import P.M65838
public import P.M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366

open w883580 w357961 w357961.w080701 w903466

theorem w226583 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : ℕ} [NeZero Q]
    [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T / 2)
    (J : σ → w.w514595 sc Q a) (ζ : w551197 w sc q a) {B : w131897 → σ → ZMod Q} {Z : w131897 → σ → ZMod q}
    (w182151 : w369767 fun o => (B o, Z o)) :
    w530770 (w.v377735 (q := fun _ => Q) (a := fun _ => a) J (fun α o => B o α + ((Z o α).val : ZMod Q)))
             (w851296 w.A.tow058570 B) ≤
      Real.sqrt (Fintype.card σ) / sc.T * w225675 (w851296 w.A.tow058570 B) := by
  classical
  set F := w851296 w.A.tow058570 B with hF
  have hpi : w369767 (fun o α => (B o α, Z o α)) := by
    exact v477383.w723595
      (v477383.w546029 (Equiv.arrowProdEquivProdArrow σ (fun _ => ZMod Q) (fun _ => ZMod q)).symm) _ w182151
  obtain ⟨w916552, hind⟩ := (w834876 (E := fun α o => (B o α, Z o α))).1 hpi
  obtain ⟨hB, w512847, w279470⟩ := w250976.1 w182151
  obtain ⟨w470804, w611917⟩ := (w834876 (E := fun α o => B o α)).1 hB
  have hX : w369767 fun o => w961946 (B o) (Z o) :=
    v477383.w723595 v307400.w876560 _ w182151
  obtain ⟨w441261, -⟩ := (w834876 (E := fun α o => w961946 (B o) (Z o) α)).1 hX
  set a : σ → w.A.M.F := fun α => (J α).Y (fun o => B o α + ((Z o α).val : ZMod Q)) with ha
  set b : σ → w.A.M.F := fun α => ζ.Y (fun o => Z o α) with hb
  set f : σ → w.A.M.F := fun α => w851296 w.A.tow058570 (fun o => B o α) with hf
  have w741467 : ∀ α, v050344 (fun o => (B o α, Z o α)) (a α) ∧ (a α).v463997 = 0 := fun α =>
    ⟨((J α).fix _ (w441261 α)).mono (w063112.w733382 (fun o => (B o α, Z o α)) fun p => p.1 + (p.2.val : ZMod Q)),
      (J α).mean _ (w441261 α)⟩
  have hfb : ∀ α, v050344 (fun o => (B o α, Z o α)) (b α) ∧ (b α).v463997 = 0 := fun α =>
    ⟨(ζ.fix _ (w063112.w949131 (w916552 α))).mono (w063112.w733382 (fun o => (B o α, Z o α)) Prod.snd),
      ζ.mean _ (w063112.w949131 (w916552 α))⟩
  have hff : ∀ α, v050344 (fun o => (B o α, Z o α)) (f α) ∧ (f α).v463997 = 0 := fun α =>
    ⟨(w866599 (w470804 α).1).mono (w063112.w733382 (fun o => (B o α, Z o α)) Prod.fst),
      v477383.w521421 _ (w470804 α).1⟩
  have hFf : w381257 Finset.univ f = F := w883580.w950493 w.A w611917 fun α => (w470804 α).1
  have h1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have hL := w883580.w216970 w.A hind a f w741467 hff (1 / 2)
  have hR := w883580.w216970 w.A hind b f hfb hff (1 / 2)
  rw [h1, one_smul, hFf] at hL hR
  simp only [one_smul] at hL hR
  have hcell : ∀ α, dist (a α ⊞₂ f α) (b α ⊞₂ f α) ≤ 1 / sc.T := by
    intro α
    have h := ζ.cell Q hq hQ (J α) (fun o => B o α) (fun o => Z o α) (w916552 α)
    have he : v156606 (fun o => B o α) (w136914 fun o => Z o α) = fun o => B o α + ((Z o α).val : ZMod Q) := by
      funext o
      simp [v156606, w136914]
    rw [he] at h
    exact h
  have hfix : ∀ k, v050344 (fun o => (B o k, Z o k)) (a k ⊞₂ f k) ∧ (a k ⊞₂ f k).v463997 = 0 := fun k =>
    ⟨w181844.w005887 (w741467 k).1 (hff k).1, by rw [w560912.w115079, (w741467 k).2, (hff k).2, add_zero]⟩
  have w774790 : ∀ k, v050344 (fun o => (B o k, Z o k)) (b k ⊞₂ f k) ∧ (b k ⊞₂ f k).v463997 = 0 := fun k =>
    ⟨w181844.w005887 (hfb k).1 (hff k).1, by rw [w560912.w115079, (hfb k).2, (hff k).2, add_zero]⟩
  have w469865 := w883580.w780726 w.A hind _ _ hfix w774790
  have hT : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w718289 : dist (w381257 Finset.univ fun k => a k ⊞₂ f k) (w381257 Finset.univ fun k => b k ⊞₂ f k) ≤
      Real.sqrt (Fintype.card σ) / sc.T := by
    have hs : dist (w381257 Finset.univ fun k => a k ⊞₂ f k) (w381257 Finset.univ fun k => b k ⊞₂ f k) ^ 2 ≤
        (Real.sqrt (Fintype.card σ) / sc.T) ^ 2 := by
      rw [w469865, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ k, dist (a k ⊞₂ f k) (b k ⊞₂ f k) ^ 2 ≤ ∑ _k : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hcell k) 2
        _ = (Fintype.card σ : ℝ) / sc.T ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, one_pow]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hs
  have hpz : v050344 Z (w381257 Finset.univ b) ∧ (w381257 Finset.univ b).v463997 = 0 :=
    ⟨(w889322.v361912 fun _ : σ => ζ.tow889322).fix Z w512847, (w889322.v361912 fun _ : σ => ζ.tow889322).mean Z w512847⟩
  have w647399 : w530770 (w381257 Finset.univ b) F = 0 := by
    have h := w352282.w437832 w279470.symm (w518011 hpz.2) hpz.1 ((w140289 B).1.zero) (w866599 hB.1)
    rwa [w360789, w468558] at h
  have e1 := w539883.w275848 F (w381257 Finset.univ a) 1
  have e2 := w539883.w275848 F (w381257 Finset.univ b) 1
  rw [one_smul, hL] at e1
  rw [one_smul, hR] at e2
  have hq4 := w097848 (w381257 Finset.univ fun k => a k ⊞₂ f k) (w381257 Finset.univ fun k => b k ⊞₂ f k) F 0
  rw [w087532, w087532] at hq4
  have hn : dist F 0 = w225675 F := rfl
  rw [hn] at hq4
  have w484146 : 0 ≤ w225675 F := dist_nonneg
  change w530770 (w381257 Finset.univ a) F ≤ _
  rw [w044525] at w647399
  rw [w044525 (w381257 Finset.univ fun k => a k ⊞₂ f k) F,
    w044525 (w381257 Finset.univ fun k => b k ⊞₂ f k) F] at hq4
  have hm := mul_le_mul_of_nonneg_right w718289 w484146
  rw [w044525]
  linarith

end w920300.v468098.w990366
