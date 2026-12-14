module
public import P.M26065
public import P.M82320
public import P.M15877
public import P.M00916
public import P.M23067
public import P.M90891

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w920300.v359527.w091343
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

theorem w559572 {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {R R' o : ℝ} (h : w790130 y R o) (hR : R ≤ R') :
    w790130 y R' o := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, w032032.mono hu hR, hd⟩

theorem w470486 (i : Fin 3) : ∀ u : ℤ, w071925 i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [w071925] at hu <;> subst hu <;> norm_num

theorem w359784 (v : v617641) : (w364621 v : ℝ) ≤ 4 := by
  cases v <;> norm_num [w364621]

theorem w329723 : w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

theorem w451702 {a : ℝ} (ha : 2 ≤ a) :
    (∀ v, (|(![0, 1, 2] : Fin 3 → ℤ) v| : ℝ) ≤ a) ∧ (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ a ∧
      (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ a := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · fin_cases v <;> simp <;> linarith
  · simp; linarith
  · simp; linarith

theorem w104388 {sc : w816080} (hT : (3600 : ℝ) ≤ sc.T) : 60 / sc.T ≤ w648824.v670591 sc 5 := by
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hs0 : 0 < sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos w404670 _
  have e : w648824.v670591 sc 5 = (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    exact Real.rpow_neg w404670.le _
  have hsr : sc.T ^ ((1 / 3 : ℝ) ^ 5) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w264636 : 60 ≤ Real.sqrt sc.T := by
    have h : Real.sqrt 3600 = 60 := by
      rw [show (3600 : ℝ) = 60 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h]
    exact Real.sqrt_le_sqrt hT
  have w414016 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt w404670.le
  rw [e, div_le_iff₀ w404670, inv_mul_eq_div, le_div_iff₀ hs0]
  nlinarith [mul_le_mul_of_nonneg_right w264636 (Real.sqrt_nonneg sc.T)]

theorem w364539 {sc : w816080} (hT : (3600 : ℝ) ≤ sc.T) :
    3 * (3 * w648824.v670591 sc 5 + 20 / sc.T) ≤ 10 * w648824.v670591 sc 5 := by
  have h := w104388 hT
  have e : 3 * (20 / sc.T) = 60 / sc.T := by ring
  linarith

theorem w585040 {sc : w816080} (w890153 : w648824.w841544 sc) : (3600 : ℝ) ≤ sc.T :=
  calc (3600 : ℝ) ≤ 10 ^ 4 := by norm_num
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := w890153.1

theorem w617058 {sc : w816080} (hT : (1 : ℝ) ≤ sc.T) (w743664 : sc.T ≤ sc.G) (n : ℕ) : sc.G ^ n ≤ sc.G ^ (n + 1) :=
  pow_le_pow_right₀ (hT.trans w743664) (Nat.le_succ n)

theorem w805722 (m q : ℕ) :
    Real.log (∏ _α : Unit × Fin (m + 1), (q : ℝ)) ≤ (m + 1) * Real.log q := by
  simp [Finset.prod_const, Real.log_pow]

theorem w943809 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {q q' : Φ × Fin (m + 1) → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : v617641) (ρ₀ : ℝ≥0) {k : ℝ} (hρ : (ρ₀ : ℝ) ≤ k)
    (Y : w889322 w (∀ α, ZMod (q α))) {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    v974137 (w889322.smul (w364621 v) (v173046.v493246 q' v ρ₀ Y)) S (8 * (m + k)) 0 := by
  refine w132258 (w171939 (w364621 v) (v173046.w201624 (q' := q') v ρ₀ Y hS)) ?_ (by simp)
  have h4 := w359784 v
  have h0 : (0 : ℝ) ≤ w364621 v := NNReal.coe_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w401770 : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg _
  calc (w364621 v : ℝ) * (2 * ((m : ℝ) + ρ₀)) ≤ 4 * (2 * ((m : ℝ) + k)) :=
        mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
    _ = 8 * (m + k) := by ring

theorem w801460 {Γ : Type} [Fintype Γ] {sc : w816080} (hT : (1 : ℝ) ≤ sc.T) {ϖ : ℝ≥0} (w070453 : sc.T ≤ ϖ) (R : ℕ)
    {z : Fin 3 → w889322 w Γ} {S Λ : ℝ} (h : ∀ v, v974137 (z v) S Λ 0) :
    v974137 (w889322.smul 3 (w482450 w999859 (1, 0) ϖ R z)) S (3 * Λ) (6 / sc.T) := by
  have hϖ : (0 : ℝ) < ϖ := by linarith
  have w010919 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  refine w132258 (w171939 3 (w361056 w999859 w329723 (by norm_num) w010919 R h)) (by norm_num) ?_
  have : (2 : ℝ) / ϖ ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) w070453
  have e : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have w727708 : 6 / sc.T = 3 * (2 / sc.T) := by ring
  rw [e, w727708]
  linarith

end w920300.v359527.w091343

namespace w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

theorem w935643 {sc : w816080} (w890153 : w648824.w841544 sc) {m k : ℕ} (w062960 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (hst : w849085 sc.n a) (ha : ∀ j μ, a j μ ≤ 1) {q q' : ℕ} [NeZero q] [NeZero q']
    (J : w.w514595 sc q a) (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (w463900 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (w070453 : sc.T ≤ ϖ) (w482701 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (w889387 : (R : ℝ) ≤ sc.G ^ 4) :
    v477383.v542217 (w002081 m k J q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * w648824.v670591 sc 5) ∧
    v477383.v974137 (w002081 m k J q' ϖ R) ((m + 1) * Real.log q) (24 * (m + k)) (6 / sc.T) ∧
    ∀ v : v617641, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      w790130 (w889322.smul (w364621 v) (v173046.v493246 (fun _ : Unit × Fin (m + 1) => q') v (w794213 k v)
        (v173046.w782227 (Q := fun _ : Unit × Fin (m + 1) => q) (w794213 k v) fun _ => J))) (R / ϖ) (w648824.v670591 sc 5) := by
  have hT : (3600 : ℝ) ≤ sc.T := w091343.w585040 w890153
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w845218 : (0 : ℝ) < ϖ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w539763 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have w142431 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have w967377 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ w845218]
    linarith
  have w833458 : ∀ v : v617641, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      v477383.v542217 (w889322.smul (w364621 v) (v173046.v493246 (fun _ : Unit × Fin (m + 1) => q') v (w794213 k v)
        (v173046.w782227 (Q := fun _ : Unit × Fin (m + 1) => q) (w794213 k v) fun _ => J))) (sc.G ^ 4) (sc.G ^ 20)
        (1 / sc.T) ∧
      w790130 (w889322.smul (w364621 v) (v173046.v493246 (fun _ : Unit × Fin (m + 1) => q') v (w794213 k v)
        (v173046.w782227 (Q := fun _ : Unit × Fin (m + 1) => q) (w794213 k v) fun _ => J))) (R / ϖ) (w648824.v670591 sc 5) := by
    intro v w573381
    have hρ : (w794213 k v : ℝ) ≤ k := by cases v <;> simp [w794213]
    have hc : (w364621 v : ℝ) + m + w794213 k v ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [w091343.w359784 v]
    exact ⟨v173046.w658928.w521067 w890153 v w573381 (w364621 v) (w794213 k v) hc (fun _ => J) (fun _ _ => hQ)
        (fun _ => hq') (fun _ => w142431) hcard,
      w091343.w559572 (v173046.w341179 w890153 v w573381 (w794213 k v) (w364621 v) hc (fun _ => J) (fun _ => hq')
        (fun _ => w463900) hcard) w967377⟩
  refine ⟨?_, ?_, fun v w573381 => (w833458 v w573381).2⟩
  · unfold w002081 w966174
    refine w975957 (w514321.w577562 (o := w648824.v670591 sc 5) w890153 w999859 le_rfl (by push_cast; linarith)
      w091343.w329723 (w091343.w451702 (by linarith)) ϖ w070453 w482701 R w889387 _
      (fun i => (w833458 _ (w091343.w470486 i)).2) (fun i => (w833458 _ (w091343.w470486 i)).1))
      (w091343.w617058 w857782 sc.w935568 4) (w091343.w617058 w857782 sc.w935568 30) (w091343.w364539 hT)
  · unfold w002081 w966174
    refine w132258 (w091343.w801460 w857782 w070453 R fun i => w091343.w943809 (w071925 i) (w794213 k (w071925 i))
      (k := k) (by cases w071925 i <;> simp [w794213]) _ (w091343.w805722 m q)) (by linarith) le_rfl

theorem w905653 {sc : w816080} (w890153 : w648824.w841544 sc) {g : w566519} {f : ℕ → ℕ} (w044520 : ∀ i, f i ≤ sc.n) {r k m : ℕ}
    (hr : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) {Q q' : ℕ} [NeZero Q] [NeZero q']
    (J₁ : ∀ α, w.w514595 sc Q (w557181 g f r k α)) (w119405 : ∀ α, w.w514595 sc Q (w929982 g f r m α))
    (hQ : 3 ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (w463900 : Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (w070453 : sc.T ≤ ϖ) (w482701 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (w889387 : (R : ℝ) ≤ sc.G ^ 4) :
    v477383.v542217 (w703146 r k m J₁ w119405 q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * w648824.v670591 sc 5) ∧
    v477383.v974137 (w703146 r k m J₁ w119405 q' ϖ R) ((r + 1) * Real.log Q) (24 * r) (6 / sc.T) := by
  have hT : (3600 : ℝ) ≤ sc.T := w091343.w585040 w890153
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w845218 : (0 : ℝ) < ϖ := by linarith
  have w539763 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have w119461 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have w967377 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ w845218]
    linarith
  have hc : ∀ v : v617641, (w364621 v : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun v => by
    have := w091343.w359784 v
    push_cast
    linarith
  have w964083 : v477383.v542217 (w889322.smul (w364621 none) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') none 0
        (v173046.w782227 (Q := fun _ => Q) 0 w119405))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      w790130 (w889322.smul (w364621 none) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') none 0
        (v173046.w782227 (Q := fun _ => Q) 0 w119405))) (R / ϖ) (w648824.v670591 sc 5) := by
    have w573381 : ∀ u : ℤ, (none : v617641) = some u → |u| ≤ 2 := fun u h => by cases h
    exact ⟨v173046.w658928.w521067 w890153 none w573381 (w364621 none) 0 (hc none) w119405 (fun _ _ => hQ)
        (fun _ => hq') (fun _ => w119461) hcard,
      w091343.w559572 (v173046.w341179 w890153 none w573381 0 (w364621 none) (hc none) w119405 (fun _ => hq')
        (fun _ => w463900) hcard) w967377⟩
  have w235333 : ∀ u : ℤ, |u| ≤ 2 → v477383.v542217 (w889322.smul (w364621 (some u)) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => q')
        (some u) 0 (v173046.w782227 (Q := fun _ => Q) 0 J₁))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      w790130 (w889322.smul (w364621 (some u)) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') (some u) 0
        (v173046.w782227 (Q := fun _ => Q) 0 J₁))) (R / ϖ) (w648824.v670591 sc 5) := by
    intro u hu
    have w573381 : ∀ u' : ℤ, (some u : v617641) = some u' → |u'| ≤ 2 := fun u' h => by
      cases h
      exact hu
    exact ⟨v173046.w658928.w521067 w890153 (some u) w573381 (w364621 (some u)) 0 (hc (some u)) J₁ (fun _ _ => hQ)
        (fun _ => hq') (fun _ => w119461) hcard,
      w091343.w559572 (v173046.w341179 w890153 (some u) w573381 0 (w364621 (some u)) (hc (some u)) J₁
        (fun _ => hq') (fun _ => w463900) hcard) w967377⟩
  have h2 : |(-2 : ℤ)| ≤ 2 := by norm_num
  have h1 : |(-1 : ℤ)| ≤ 2 := by norm_num
  have w330230 : v974137 (w889322.smul (w364621 none) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') none 0
      (v173046.w782227 (Q := fun _ => Q) 0 w119405))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 :=
    w091343.w943809 none 0 (by simp) _ (w091343.w805722 r Q)
  have w028345 : ∀ u : ℤ, v974137 (w889322.smul (w364621 (some u)) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') (some u) 0
      (v173046.w782227 (Q := fun _ => Q) 0 J₁))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 := fun u =>
    w091343.w943809 (some u) 0 (by simp) _ (w091343.w805722 r Q)
  refine ⟨?_, ?_⟩
  · unfold w703146 w966174
    refine w975957 (w514321.w577562 (o := w648824.v670591 sc 5) w890153 w999859 le_rfl (by push_cast; linarith)
      w091343.w329723 (w091343.w451702 (by linarith)) ϖ w070453 w482701 R w889387 _ ?_ ?_)
      (w091343.w617058 w857782 sc.w935568 4) (w091343.w617058 w857782 sc.w935568 30) (w091343.w364539 hT)
    · intro i
      fin_cases i
      exacts [w964083.2, (w235333 _ h2).2, (w235333 _ h1).2]
    · intro i
      fin_cases i
      exacts [w964083.1, (w235333 _ h2).1, (w235333 _ h1).1]
  · unfold w703146 w966174
    refine w132258 (w091343.w801460 (Λ := 8 * ((r : ℝ) + 0)) w857782 w070453 R ?_) (by linarith) le_rfl
    intro i
    fin_cases i
    exacts [w330230, w028345 _, w028345 _]

end w920300.v359527
