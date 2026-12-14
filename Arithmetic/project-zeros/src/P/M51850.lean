module

public import P.M16091
import P.M13521
import P.M21759
import P.M73642
import P.M10499
import P.M30703
import P.M89178
import P.M70864
import P.M89966

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w182518

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem w440379 {V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : w369767 V) :
    w369767 fun o => (w961946 (V o).1 (V o).2, (V o).2) := by
  let e : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
    { toFun := fun a => (w961946 a.1 a.2, a.2)
      invFun := fun a => (fun α => a.1 α - ((a.2 α).val : ZMod (q α)), a.2)
      left_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [w961946]
      right_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [w961946] }
  exact w723595 (v477383.w546029 e) V hV

omit [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
theorem w816993 (V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    w851296 w.A.tow058570 (fun o => (w961946 (V o).1 (V o).2, (V o).2)) = w851296 w.A.tow058570 V := by
  refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · rw [h]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext ?_ h2
    funext α
    have := congrFun h1 α
    simp only [w961946] at this
    rw [h2] at this
    exact add_right_cancel this

theorem w081572 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hT : w841544 sc)
    (ζ : ∀ α, w551197 w sc (q α) (a α)) (ζ' : ∀ α, w551197 w sc (q' α) (a α)) (hζ : ∀ α, w464626 (ζ α))
    (hζ' : ∀ α, w464626 (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.w514595 sc (Q α) (a α))
    {V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : w369767 V) :
    dist ((w889322.v361912 fun α => (ζ α).tow889322).Y (fun o => w961946 (V o).1 (V o).2) ⊞₂
        w851296 w.A.tow058570 (fun o => (V o).1))
      ((w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2) ⊞₂ w851296 w.A.tow058570 (fun o => (V o).1)) ≤
      √(Fintype.card σ) * v670591 sc 2 := by
  classical
  have w336062 : w369767 fun o => (V o).1 := (w352282.w477848 hV).1
  have w575570 : w369767 fun o => w961946 (V o).1 (V o).2 := (w352282.w477848 (w440379 hV)).1
  have hW : w369767 fun o α => ((V o).1 α, (V o).2 α) := by
    have h := w723595
      (v477383.w546029 (v477383.w750526 (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)))) V hV
    exact h
  obtain ⟨w429013, w725009⟩ := w834876.mp hW
  obtain ⟨w195509, w667053⟩ := w834876.mp w336062
  obtain ⟨w310439, -⟩ := w834876.mp w575570
  have w707145 := w883580.w950493 w.A w667053 fun k => (w195509 k).1
  have hA : ∀ k, v050344 (fun o => ((V o).1 k, (V o).2 k)) ((ζ k).Y fun o => w961946 (V o).1 (V o).2 k) ∧
      ((ζ k).Y fun o => w961946 (V o).1 (V o).2 k).v463997 = 0 := fun k =>
    ⟨v050344.mono ((ζ k).fix _ (w310439 k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [w961946, h.1, h.2],
      (ζ k).mean _ (w310439 k)⟩
  have hB : ∀ k, v050344 (fun o => ((V o).1 k, (V o).2 k)) ((ζ' k).Y fun o => (V o).2 k) ∧
      ((ζ' k).Y fun o => (V o).2 k).v463997 = 0 := fun k =>
    ⟨v050344.mono ((ζ' k).fix _ (w352282.w477848 (w429013 k)).2.1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.2],
      (ζ' k).mean _ (w352282.w477848 (w429013 k)).2.1⟩
  have hF : ∀ k, v050344 (fun o => ((V o).1 k, (V o).2 k)) (w851296 w.A.tow058570 fun o => (V o).1 k) ∧
      (w851296 w.A.tow058570 fun o => (V o).1 k).v463997 = 0 := fun k =>
    ⟨v050344.mono (w866599 (w195509 k).1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.1],
      by simpa [w889322.w780036] using (w889322.w780036 (w := w) (1 : ℝ≥0)).mean _ (w195509 k)⟩
  have e1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have w365380 := w883580.w216970 w.A w725009 _ _ hA hF (1 / 2)
  have w769371 := w883580.w216970 w.A w725009 _ _ hB hF (1 / 2)
  rw [e1, one_smul] at w365380 w769371
  simp only [one_smul] at w365380 w769371
  have hsq := w883580.w780726 w.A w725009 _ _
    (fun k => ⟨w849039.w005887 (hA k).1 (hF k).1, by rw [w560912.w115079, (hA k).2, (hF k).2, add_zero]⟩)
    (fun k => ⟨w849039.w005887 (hB k).1 (hF k).1, by rw [w560912.w115079, (hB k).2, (hF k).2, add_zero]⟩)
  have hk : ∀ k, dist ((ζ k).Y (fun o => w961946 (V o).1 (V o).2 k) ⊞₂ w851296 w.A.tow058570 fun o => (V o).1 k)
      ((ζ' k).Y (fun o => (V o).2 k) ⊞₂ w851296 w.A.tow058570 fun o => (V o).1 k) ≤ v670591 sc 2 := fun k =>
    w920300.w648824.w686576 (hq k) (hQ k) (w869645 k) hT (J k) (hζ k) (hζ' k) (w429013 k)
  have hP : (w889322.v361912 fun α => (ζ α).tow889322).Y (fun o => w961946 (V o).1 (V o).2) ⊞₂
      w851296 w.A.tow058570 (fun o => (V o).1) = w381257 Finset.univ fun k =>
        (ζ k).Y (fun o => w961946 (V o).1 (V o).2 k) ⊞₂ w851296 w.A.tow058570 fun o => (V o).1 k := by
    rw [← w365380, w707145]
    rfl
  have hP' : (w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2) ⊞₂
      w851296 w.A.tow058570 (fun o => (V o).1) = w381257 Finset.univ fun k =>
        (ζ' k).Y (fun o => (V o).2 k) ⊞₂ w851296 w.A.tow058570 fun o => (V o).1 k := by
    rw [← w769371, w707145]
    rfl
  rw [hP, hP']
  have e2 : 0 ≤ v670591 sc 2 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hs : dist (w381257 Finset.univ fun k =>
        (ζ k).Y (fun o => w961946 (V o).1 (V o).2 k) ⊞₂ w851296 w.A.tow058570 fun o => (V o).1 k)
      (w381257 Finset.univ fun k => (ζ' k).Y (fun o => (V o).2 k) ⊞₂ w851296 w.A.tow058570 fun o => (V o).1 k) ^ 2 ≤
      (√(Fintype.card σ) * v670591 sc 2) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ ∑ _k : σ, v670591 sc 2 ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
      _ = _ := by simp [Finset.card_univ]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) e2) two_ne_zero).mp hs

theorem w879843 {V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : w369767 V) :
    (∀ α, w369767 fun o => ((V o).1 α, (V o).2 α)) ∧ w380137 fun α o => ((V o).1 α, (V o).2 α) := by
  have hW : w369767 fun o => (v477383.w750526 (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (V o) :=
    w723595 (v477383.w546029 v477383.w750526) V hV
  exact (w834876 (E := fun α o => ((V o).1 α, (V o).2 α))).mp hW

theorem w007610 {q₀ w489927 : ℕ} [NeZero q₀] [NeZero w489927] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    {w183258 : w551197 w sc q₀ a₀} {w400036 : w551197 w sc w489927 a₀} (w856923 : w464626 w183258) (w990027 : w464626 w400036)
    {Z : w131897 → ZMod q₀} {X : w131897 → ZMod w489927} (w437781 : w369767 fun o => (Z o, X o))
    (hDX : w369767 fun o => (Z o + ((X o).val : ZMod q₀), X o)) :
    dist (θ • w851296 w.A.tow058570 (fun o => (Z o, X o))) (w183258.Y fun o => Z o + ((X o).val : ZMod q₀)) ^ 2 ≤
      dist (θ • w851296 w.A.tow058570 (fun o => (Z o, X o))) (w400036.Y X) ^ 2 + 6 / sc.T := by
  obtain ⟨w575570, w815779, w114231⟩ := w352282.w477848 hDX
  obtain ⟨-, -, w384499⟩ := w352282.w477848 w437781
  have w938349 : w369767 fun o => Z o + ((X o).val : ZMod q₀) := w575570
  have w256722 : w369767 X := w815779
  have w209094 : Indep (fun o => Z o + ((X o).val : ZMod q₀)) X := w114231
  have w654951 : Indep X Z := Indep.symm w384499
  have w427552 : v050344 (fun o => Z o + ((X o).val : ZMod q₀)) (w183258.Y fun o => Z o + ((X o).val : ZMod q₀)) :=
    w183258.fix _ w938349
  have w953869 : v050344 X (w400036.Y X) := w400036.fix _ w256722
  have e1 : w851296 w.A.tow058570 (fun o => (Z o, X o)) =
      w851296 w.A.tow058570 (v908891 (fun o => Z o + ((X o).val : ZMod q₀)) X) := by
    refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [v908891, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      simp only [Prod.mk.injEq]
      exact ⟨add_right_cancel h1, h2⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [v908891, h1, h2]
  have e2 : w851296 w.A.tow058570 (fun o => (Z o, X o)) = w851296 w.A.tow058570 (v908891 X Z) := by
    refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [v908891, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · simp only [Prod.mk.injEq] at h
      simp only [v908891, h.1, h.2]
  have iA := (w075432 (W := w.A.tow058570) w209094 w427552).1
  have w571457 := (w075432 (W := w.A.tow058570) w654951 w953869).1
  rw [← e1] at iA
  rw [← e2] at w571457
  have n746359 := w856923.w803044 _ w938349
  have w191004 := w856923.w489817 _ w938349
  have w523663 := w990027.w803044 _ w256722
  have pB := w990027.w489817 _ w256722
  rw [v758105, v758105, w126598, w126598, w044525 (w851296 _ _) (w183258.Y _),
    w044525 (w851296 _ _) (w400036.Y X), iA, w571457]
  have hT : 0 < sc.T := by linarith [sc.w487912]
  have w965683 : (0 : ℝ) ≤ θ := θ.2
  have w663229 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at n746359 w191004 w523663 pB
  have w952356 : 0 < 1 / sc.T := by positivity
  have w911673 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [w911673]
  nlinarith [mul_le_mul_of_nonneg_left (show w530770 (w400036.Y X) (w851296 w.A.tow058570 X) -
    w530770 (w183258.Y fun o => Z o + ((X o).val : ZMod q₀)) (w851296 w.A.tow058570 fun o => Z o + ((X o).val : ZMod q₀)) ≤
      2 * (1 / sc.T) by linarith) w965683]

theorem w016474 {q₀ w489927 Q₀ : ℕ} [NeZero q₀] [NeZero w489927] [NeZero Q₀] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : w841544 sc) {w400036 : w551197 w sc w489927 a₀} (w990027 : w464626 w400036)
    (hq : (w489927 : ℝ) * sc.T ^ 4 ≤ q₀) (hQ : (q₀ : ℝ) * sc.T ^ 10 ≤ Q₀)
    (w869645 : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.w514595 sc Q₀ a₀)
    {Z : w131897 → ZMod q₀} {X : w131897 → ZMod w489927} (w437781 : w369767 fun o => (Z o, X o)) :
    dist (θ • w851296 w.A.tow058570 (fun o => (Z o, X o))) (w400036.Y X) ^ 2 ≤ 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) := by
  have w815779 : w369767 X := (w352282.w477848 w437781).2.1
  have w523663 := w990027.w803044 X w815779
  obtain ⟨E, hE, -⟩ := w264918 (ZMod Q₀) w437781.1
  have hG := w740293.w741716 J hE
  have w889606 := hT.2.1
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w824006 : w225675 (w851296 w.A.tow058570 (fun o => (Z o, X o))) ^ 2 = Real.log ((q₀ : ℝ) * w489927) := by
    rw [w761826 w437781.1, w369767.H w437781, Fintype.card_prod, ZMod.card, ZMod.card]
    push_cast
    rfl
  have w190203 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have w363424 : (0 : ℝ) < w489927 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w489927)
  have w216720 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have w985840 : (w489927 : ℝ) ≤ q₀ := le_trans (le_mul_of_one_le_right w363424.le w216720) hq
  have w071167 : (q₀ : ℝ) ≤ Q₀ := le_trans (le_mul_of_one_le_right w190203.le w957931) hQ
  have l1 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log w190203 w071167).trans w869645
  have w079641 : Real.log w489927 ≤ Real.log q₀ := Real.log_le_log w363424 w985840
  rw [Real.log_mul w190203.ne' w363424.ne'] at w824006
  have hd : dist (θ • w851296 w.A.tow058570 (fun o => (Z o, X o))) (w400036.Y X) ≤
      w225675 (θ • w851296 w.A.tow058570 (fun o => (Z o, X o))) + w225675 (w400036.Y X) := by
    have := dist_triangle (θ • w851296 w.A.tow058570 (fun o => (Z o, X o))) 0 (w400036.Y X)
    rwa [dist_comm _ (0 : w.A.M.F), w678941.v078252, w678941.v078252] at this
  rw [w889675] at hd
  have w965683 : (0 : ℝ) ≤ θ := θ.2
  have w663229 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at w523663
  have w952356 : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; linarith
  have n0 : 0 ≤ w225675 (w851296 w.A.tow058570 (fun o => (Z o, X o))) := by
    rw [← w678941.v078252]; exact dist_nonneg
  have n1 : 0 ≤ w225675 (w400036.Y X) := by
    rw [← w678941.v078252]; exact dist_nonneg
  have d0 := dist_nonneg (x := θ • w851296 w.A.tow058570 (fun o => (Z o, X o))) (y := w400036.Y X)
  have w826614 : ((θ : ℝ) * w225675 (w851296 w.A.tow058570 (fun o => (Z o, X o)))) ^ 2 ≤
      2 * sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_pow]
    have : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (w225675 (w851296 w.A.tow058570 (fun o => (Z o, X o))))]
  nlinarith [sq_nonneg ((θ : ℝ) * w225675 (w851296 w.A.tow058570 (fun o => (Z o, X o))) - w225675 (w400036.Y X))]

theorem w418292 {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    (ζ : ∀ α, w551197 w sc (q α) (a α)) (ζ' : ∀ α, w551197 w sc (q' α) (a α)) (hζ : ∀ α, w464626 (ζ α))
    (hζ' : ∀ α, w464626 (ζ' α)) {V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : w369767 V) :
    dist (θ • w851296 w.A.tow058570 V) ((w889322.v361912 fun α => (ζ α).tow889322).Y (fun o => w961946 (V o).1 (V o).2)) ≤
      dist (θ • w851296 w.A.tow058570 V) ((w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2)) +
        √(6 * Fintype.card σ / sc.T) := by
  classical
  obtain ⟨w123109, w418712⟩ := w879843 hV
  obtain ⟨w988464, -⟩ := w879843 (w440379 hV)
  have w737560 : w851296 w.A.tow058570 V =
      w381257 Finset.univ fun α => w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [w883580.w950493 w.A w418712 (fun α => (w123109 α).1)]
    refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have w960908 : θ • w851296 w.A.tow058570 V =
      w381257 Finset.univ fun α => θ • w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [w737560, w883580.w024786]
  have hx : ∀ α, v050344 (fun o => ((V o).1 α, (V o).2 α))
      (θ • w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α))).v463997 = 0 :=
    fun α => ⟨(w889322.w780036 (w := w) θ).fix _ (w123109 α), (w889322.w780036 (w := w) θ).mean _ (w123109 α)⟩
  have hB : ∀ α, v050344 (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).v463997 = 0 := by
    intro α
    have hX' : w369767 fun o => (V o).2 α := (w352282.w477848 (w123109 α)).2.1
    refine ⟨v050344.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have w187344 := w883580.w780726 w.A w418712 _ _ hx hB
  have w982678 : (w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2) =
      w381257 Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  have hA : ∀ α, v050344 (fun o => ((V o).1 α, (V o).2 α)) ((ζ α).Y fun o => w961946 (V o).1 (V o).2 α) ∧
      ((ζ α).Y fun o => w961946 (V o).1 (V o).2 α).v463997 = 0 := by
    intro α
    have hD' : w369767 fun o => w961946 (V o).1 (V o).2 α := (w352282.w477848 (w988464 α)).1
    refine ⟨v050344.mono ((ζ α).fix _ hD') (fun ω ω' h => ?_), (ζ α).mean _ hD'⟩
    simp only [Prod.mk.injEq] at h
    simp only [w961946, h.1, h.2]
  have dA := w883580.w780726 w.A w418712 _ _ hx hA
  have w239323 : (w889322.v361912 fun α => (ζ α).tow889322).Y (fun o => w961946 (V o).1 (V o).2) =
      w381257 Finset.univ fun α => (ζ α).Y fun o => w961946 (V o).1 (V o).2 α := rfl
  rw [w239323, w982678, w960908]
  have hsum : (∑ α, dist (θ • w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α)))
      ((ζ α).Y fun o => w961946 (V o).1 (V o).2 α) ^ 2) ≤
      (∑ α, dist (θ • w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α))) ((ζ' α).Y fun o => (V o).2 α) ^ 2) +
        Fintype.card σ * (6 / sc.T) := by
    calc _ ≤ ∑ α, (dist (θ • w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α)))
          ((ζ' α).Y fun o => (V o).2 α) ^ 2 + 6 / sc.T) :=
          Finset.sum_le_sum fun α _ => w007610 hθ (hζ α) (hζ' α) (w123109 α) (w988464 α)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← dA, ← w187344] at hsum
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have hs0 : 0 ≤ 6 * (Fintype.card σ : ℝ) / sc.T := by positivity
  have hs := Real.sq_sqrt hs0
  have hsn := Real.sqrt_nonneg (6 * (Fintype.card σ : ℝ) / sc.T)
  have e : (Fintype.card σ : ℝ) * (6 / sc.T) = 6 * (Fintype.card σ : ℝ) / sc.T := by ring
  rw [e] at hsum
  nlinarith [dist_nonneg (x := w381257 Finset.univ fun α => θ • w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α)))
      (y := w381257 Finset.univ fun α => (ζ α).Y fun o => w961946 (V o).1 (V o).2 α),
    dist_nonneg (x := w381257 Finset.univ fun α => θ • w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α)))
      (y := w381257 Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α)]

theorem w147611 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : w841544 sc) (ζ' : ∀ α, w551197 w sc (q' α) (a α)) (hζ' : ∀ α, w464626 (ζ' α))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.w514595 sc (Q α) (a α))
    {V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : w369767 V) :
    dist (θ • w851296 w.A.tow058570 V) ((w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2)) ≤
      √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
  classical
  obtain ⟨w123109, w418712⟩ := w879843 hV
  obtain ⟨w988464, -⟩ := w879843 (w440379 hV)
  have w737560 : w851296 w.A.tow058570 V =
      w381257 Finset.univ fun α => w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [w883580.w950493 w.A w418712 (fun α => (w123109 α).1)]
    refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have w960908 : θ • w851296 w.A.tow058570 V =
      w381257 Finset.univ fun α => θ • w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [w737560, w883580.w024786]
  have hx : ∀ α, v050344 (fun o => ((V o).1 α, (V o).2 α))
      (θ • w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • w851296 w.A.tow058570 (fun o => ((V o).1 α, (V o).2 α))).v463997 = 0 :=
    fun α => ⟨(w889322.w780036 (w := w) θ).fix _ (w123109 α), (w889322.w780036 (w := w) θ).mean _ (w123109 α)⟩
  have hB : ∀ α, v050344 (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).v463997 = 0 := by
    intro α
    have hX' : w369767 fun o => (V o).2 α := (w352282.w477848 (w123109 α)).2.1
    refine ⟨v050344.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have w187344 := w883580.w780726 w.A w418712 _ _ hx hB
  have w982678 : (w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2) =
      w381257 Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  rw [w982678, w960908, ← Real.sqrt_sq dist_nonneg, w187344]
  apply Real.sqrt_le_sqrt
  calc _ ≤ ∑ _α : σ, 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => w016474 hθ hT (hζ' α) (hq α) (hQ α) (w869645 α) (J α) (w123109 α)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end w920300.w182518
