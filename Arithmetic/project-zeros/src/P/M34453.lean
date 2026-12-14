module
public import P.M07945
public import P.M88786
public import P.M41967
public import P.M55972
public import P.M00916
public import P.M38826
public import P.M22129
public import P.M16394
public import P.M50305
public import P.M95397
public import P.M58996

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w350791
open w883580 w357961 w357961.w080701 w903466 w920300.v477383

open w920300.w648824 w920300.w648824.w585457 in
set_option maxHeartbeats 800000 in
private theorem w650355 {w : w883580.w178017} {sc : w816080} (hT : w648824.w841544 sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (w155925 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (a α))
    (c : σ → ℝ≥0) (w351557 : ∀ α, c α ≤ 1) {S : ℝ} (hS : ∑ α, Real.log (Q α) ≤ S) :
    v974137 (w889322.v361912 fun α => w889322.smul (c α) (J α).tow223076.tow889322) S 8 (w648824.v670591 sc 1 * √(Fintype.card σ)) := by
  classical
  intro X X' hX hX' τ w551961 hτ1 hpr
  have w532320 : 0 ≤ w001460 τ S := Real.sqrt_nonneg _
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w735590 : 0 < sc.T := by linarith
  have w801486 : 0 ≤ v670591 sc 1 := Real.rpow_nonneg w735590.le _
  show dist (w381257 Finset.univ fun α => c α • (J α).Y fun o => X o α)
    (w381257 Finset.univ fun α => c α • (J α).Y fun o => X' o α) ≤ v670591 sc 1 * √(Fintype.card σ) + 8 * w001460 τ S
  rcases isEmpty_or_nonempty σ with w789497 | w203449
  · have w990265 : (fun α => c α • (J α).Y fun o => X o α) = fun α => c α • (J α).Y fun o => X' o α :=
      funext fun α => isEmptyElim α
    rw [w990265, dist_self]; positivity
  obtain ⟨N, w902749⟩ : ∃ N : ℕ, N = Fintype.card σ := ⟨_, rfl⟩
  rw [← w902749] at hσ ⊢
  have w128625 : 0 < N := w902749 ▸ Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast w128625
  have he0 : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := sc.w424259
  have hG : 100 ≤ sc.G := w879478.trans sc.w935568
  have w754179 := w261272.w341620 hT
  have w968923 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w735590.le _
  have w690640 : (N : ℝ) ≤ sc.T := by linarith
  have w729139 : 10 * (N : ℝ) ≤ sc.G := by linarith [sc.w935568]
  have w546120 := sc.w282656
  have w242877 := w261272.w542251 (sc := sc)
  have w828013 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have w951511 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left w828013 w546120.le) w242877
  have w908112 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
  have w925897 : sc.τ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ sc.T) w546120.le
    linarith
  have w018434 := w261272.w852755 hT
  have w037412 : v670591 sc 1 ≤ 1 := by
    unfold v670591; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have w024697 : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right w690640 he0.le
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by linarith
  have w111153 : ∀ α, w369767 fun o => X o α := fun α => w644756 (X := fun α o => X o α) hX α
  have w243591 : ∀ α, w369767 fun o => X' o α := fun α => w644756 (X := fun α o => X' o α) hX' α
  have hΛ := w071776 hG he0 he1 hN1 w729139 sc.w659948
  obtain ⟨hA, hC⟩ := w.w250156 Finset.univ (N := N) (w902749 ▸ le_rfl) w128625
    (fun α => (J α).Y fun o => X o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (w111153 α))
    (fun α _ => (J α).approx _ (w111153 α)) (fun α _ => w351557 α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  obtain ⟨hA', hC'⟩ := w.w250156 Finset.univ (N := N) (w902749 ▸ le_rfl) w128625
    (fun α => (J α).Y fun o => X' o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (w243591 α))
    (fun α _ => (J α).approx _ (w243591 α)) (fun α _ => w351557 α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  have hM := v052466.w600634 sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (w111153 α)
  have hM' := v052466.w600634 sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (w243591 α)
  obtain ⟨β, w499597⟩ : ∃ β : w131897 → Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))),
      β = fun o => if X o = X' o then none else some (X o, X' o) := ⟨_, rfl⟩
  have hβ : Loc β := by
    rw [w499597]
    exact (hX.1.v908891 hX'.1).comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have w356743 : √(H β) ≤ 2 * w001460 τ S := by
    rw [w499597]; exact w804160 hX.1 hX'.1 w551961 hτ1 hpr hS
  have w869096 : sc.ω.w953472 (((∑ _α : σ, sc.e) + sc.e / 4) + ((∑ _α : σ, sc.e) + sc.e / 4))
      fun P => dist (w.A.w420401 P (w381257 Finset.univ fun α => c α • (J α).Y fun o => X o α))
        (w.A.w420401 P (w381257 Finset.univ fun α => c α • (J α).Y fun o => X' o α)) ≤
        2 * (20 * N * sc.e + sc.e / 4) + 2 * (N * sc.e) + 4 * (2 * w001460 τ S + 2 * sc.e) := by
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω hM hC)
      (v052466.w953472.v873474 sc.ω hM' hC')) le_rfl ?_
    rintro P hP ⟨⟨hn, hc⟩, ⟨hn', hc'⟩⟩
    have w134757 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have w190203 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have w773064 : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * Q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
      have h2 := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α := by nlinarith [w773064 α, w190203 α]
      exact_mod_cast h'
    have w710847 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q α : ℝ) ≤ sc.τ / 10 := fun α => by
      rw [div_le_iff₀ (w190203 α)]; push_cast; nlinarith [w773064 α]
    obtain ⟨E, w904687, w455779⟩ := w177933 (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) hm
    obtain ⟨E', w783851, w821947⟩ := w177933 (X := fun α o => X' o α) hX' (m := (P : ℕ) ^ sc.n) hm
    have w430404 : ∀ α, v780494 (fun o => E α o ≠ w398963 _ (w136914 fun o => X o α) o) ≤ sc.τ / 10 :=
      fun α => (w455779 α).trans (w710847 α)
    have w907337 : ∀ α, v780494 (fun o => E' α o ≠ w398963 _ (w136914 fun o => X' o α) o) ≤ sc.τ / 10 :=
      fun α => (w821947 α).trans (w710847 α)
    have h3 : dist (w381257 Finset.univ fun α => c α • w.A.w420401 P ((J α).Y fun o => X o α))
        (w381257 Finset.univ fun α => c α • w.v439092 P sc.n (a α) (E α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.w420401 P ((J α).Y fun o => X o α)) (c α • w.v439092 P sc.n (a α) (E α)) :=
            w121177 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [w903466.v039638]
            exact (mul_le_of_le_one_left dist_nonneg (w351557 α)).trans
              (hn α (Finset.mem_univ α) (E α) ⟨w644756 w904687 α, (w430404 α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w902749]
    have w977972 : dist (w381257 Finset.univ fun α => c α • w.A.w420401 P ((J α).Y fun o => X' o α))
        (w381257 Finset.univ fun α => c α • w.v439092 P sc.n (a α) (E' α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.w420401 P ((J α).Y fun o => X' o α)) (c α • w.v439092 P sc.n (a α) (E' α)) :=
            w121177 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [w903466.v039638]
            exact (mul_le_of_le_one_left dist_nonneg (w351557 α)).trans
              (hn' α (Finset.mem_univ α) (E' α) ⟨w644756 w783851 α, (w907337 α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w902749]
    obtain ⟨f, hf⟩ : ∃ f : Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))) → (σ → ZMod ((P : ℕ) ^ sc.n)),
        f = fun c => c.elim 0 fun x α => (((x.1 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) -
          (((x.2 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have w763468 : ∀ o, (∀ α, E α o = w398963 ((P : ℕ) ^ sc.n) (w136914 fun o => X o α) o) →
        (∀ α, E' α o = w398963 ((P : ℕ) ^ sc.n) (w136914 fun o => X' o α) o) → ((fun α => E α o) - fun α => E' α o) = f (β o) := by
      intro o h1 h2
      funext α
      simp only [Pi.sub_apply, h1 α, h2 α, w499597, hf]
      split_ifs with h
      · simp [w398963, w136914, h]
      · simp [w398963, w136914]
    have hπ : v780494 (fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) ≤ N * (sc.τ / 5) := by
      calc _ ≤ v780494 fun o => ∃ α ∈ (Finset.univ : Finset σ),
              E α o ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 fun o => X o α) o ∨ E' α o ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 fun o => X' o α) o :=
            v724198.w344807 fun o ho => by
              by_contra hcon
              push Not at hcon
              exact ho (w763468 o (fun α => (hcon α (Finset.mem_univ α)).1)
                fun α => (hcon α (Finset.mem_univ α)).2)
        _ ≤ ∑ α ∈ (Finset.univ : Finset σ), v780494 fun o =>
              E α o ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 fun o => X o α) o ∨ E' α o ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 fun o => X' o α) o :=
            w883580.w370327 _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), (sc.τ / 10 + sc.τ / 10) := Finset.sum_le_sum fun α _ =>
            (v724198.w268309 fun o h1 h2 h3 => h3.elim h1 h2).trans (add_le_add (w430404 α) (w907337 α))
        _ = N * (sc.τ / 5) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w902749]; ring
    have hD : Loc fun o => (fun α => E α o) - fun α => E' α o :=
      (w904687.1.v908891 w783851.1).comp fun x : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) => x.1 - x.2
    have w023342 := w213588 hD hβ f
    have w452736 := w063112.w814336 fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have w683593 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.w694196 P hP).2) (Nat.cast_nonneg _)).trans sc.w746105
    have w823810 : 0 ≤ (sc.n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hcard : Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) = N * (sc.n * Real.log P) := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, w902749]
    have w601777 : N * (sc.τ / 5) ≤ sc.e ^ 4 := by
      have := mul_le_mul_of_nonneg_right w690640 w546120.le
      have : 0 ≤ sc.e ^ 4 := by positivity
      linarith
    have w193989 : (v780494 fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) *
        Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.e ^ 4 := by
      rw [hcard]
      have h1 : (N : ℝ) * (sc.n * Real.log P) ≤ N * sc.T := mul_le_mul_of_nonneg_left w683593 (by positivity)
      have h2 := mul_le_mul hπ h1 (by positivity) (by positivity)
      have h3 : N * (sc.τ / 5) * (N * sc.T) ≤ sc.τ * sc.T ^ 3 := by
        have hNN : (N : ℝ) * N ≤ sc.T * sc.T := mul_le_mul w690640 w690640 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left hNN (by positivity : 0 ≤ sc.τ * sc.T)
        have e1 : (N : ℝ) * (sc.τ / 5) * (N * sc.T) = sc.τ * sc.T * (N * N) / 5 := by ring
        have e2 : sc.τ * sc.T ^ 3 = sc.τ * sc.T * (sc.T * sc.T) := by ring
        have : 0 ≤ sc.τ * sc.T * (N * N) := by positivity
        rw [e1, e2]; linarith
      linarith
    have w740289 := w261272.w363831 (sc := sc) w452736 (hπ.trans w601777) w193989
    have w152520 : 0 ≤ H β := w763856 β
    have hsq : √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ 2 * w001460 τ S + 2 * sc.e := by
      calc √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ √((√(H β) + 2 * sc.e) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt w152520, Real.sqrt_nonneg (H β)]
        _ = √(H β) + 2 * sc.e := Real.sqrt_sq (by positivity)
        _ ≤ 2 * w001460 τ S + 2 * sc.e := by linarith
    have hcone : ∀ F : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), (w369767 fun o α => F α o) →
        (w381257 Finset.univ fun α => c α • w.v439092 P sc.n (a α) (F α)) =
          w381257 Finset.univ fun α => w.v439092 P sc.n (fun m μ => c α * a α m μ) (F α) := fun F hF => by
      congr 1; funext α
      exact (w.w501392 P (J α).w321324 (c α) (w644756 (X := F) hF α)).symm
    have w245098 := w101486 (w := w) P w134757 (a := fun α m μ => c α * a α m μ)
      (fun α => (J α).w321324.smul (c α)) (fun α m μ => mul_le_one' (w351557 α) ((J α).le_one m μ)) w904687 w783851
    rw [← hcone E w904687, ← hcone E' w783851] at w245098
    rw [dist_comm] at w977972 hc'
    have t1 := dist_triangle4 (w.A.w420401 P (w381257 Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (w381257 Finset.univ fun α => c α • w.A.w420401 P ((J α).Y fun o => X o α))
      (w381257 Finset.univ fun α => c α • w.v439092 P sc.n (a α) (E α))
      (w381257 Finset.univ fun α => c α • w.v439092 P sc.n (a α) (E' α))
    have t2 := dist_triangle4 (w.A.w420401 P (w381257 Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (w381257 Finset.univ fun α => c α • w.v439092 P sc.n (a α) (E' α))
      (w381257 Finset.univ fun α => c α • w.A.w420401 P ((J α).Y fun o => X' o α))
      (w.A.w420401 P (w381257 Finset.univ fun α => c α • (J α).Y fun o => X' o α))
    linarith
  have hsum : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w902749]
  have w790301 := w261272.w067999 hG he0 he1 hN1 w729139 sc.w659948
  have w762077 := w894505 hG he0 he1 hN1 w729139 sc.w659948 w790301
  have w578794 : 2 * ((N : ℝ) * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)) := by positivity
  have key := w.w761885 hA hA' (by positivity : (0 : ℝ) < sc.e / 64) w578794 w578794 hK sc.ω w869096
    (by rw [hsum]; linarith)
  have w478989 : Real.sqrt (8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) *
      (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)))) = sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1))) =
      (sc.e / 8) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [w478989] at key
  have w828566 : 1 ≤ √(N : ℝ) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hN1
  have w099388 : v670591 sc 1 ≤ v670591 sc 1 * √(N : ℝ) := le_mul_of_one_le_right w801486 w828566
  have heN : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
  linarith


theorem w210502 {w : w883580.w178017} {sc : w816080} (hT : w648824.w841544 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    (ρ₀ : ℝ≥0) (hσ : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)] (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (g α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q α) ≤ S) :
    v974137 (v173046.w782227 ρ₀ J) S (8 * (r + ρ₀)) ((r + ρ₀) * w648824.v670591 sc 1 * √(Fintype.card (Φ × Fin (r + 1)))) := by
  classical
  set K : ℝ≥0 := (r : ℝ≥0) + ρ₀ with hK
  have w579527 : ∀ α : Φ × Fin (r + 1), (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) ≤ K := fun α => by
    rw [hK]; gcongr; exact_mod_cast Nat.sub_le _ _
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) / K with hc
  have hc1 : ∀ α, c α ≤ 1 := fun α => div_le_one_of_le₀ (w579527 α) bot_le
  have w982931 : ∀ α, K * c α = (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) := fun α => by
    rcases eq_or_ne K 0 with h0 | h0
    · have h := w579527 α
      rw [h0] at h ⊢
      rw [zero_mul]; exact (le_antisymm h bot_le).symm
    · exact mul_div_cancel₀ _ h0
  have hM := v477383.w171939 K (w650355 hT hσ w869645 J c hc1 hS)
  have hY : ∀ Z, (v173046.w782227 ρ₀ J).Y Z =
      ((w889322.v361912 fun α => w889322.smul (c α) (J α).tow223076.tow889322).smul K).Y Z := by
    intro Z
    show (w381257 Finset.univ fun α => _) = K • w381257 Finset.univ fun α => c α • _
    rw [w357961.w080701.w024786]
    congr 1; funext α
    rw [smul_smul, w982931]
    rfl
  have hKr : (K : ℝ) = r + ρ₀ := by rw [hK]; push_cast; ring
  intro X X' hX hX' τ h0 h1 hpr
  rw [hY, hY]
  have key := hM X X' hX hX' τ h0 h1 hpr
  rw [hKr] at key
  linarith

end w920300.v359527.w350791
