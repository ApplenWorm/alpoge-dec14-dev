module

public import P.M09839
public import P.M03453
public import P.M48431
public import P.M61340
public import P.M22007
public import P.M60441
public import P.M97304
public import P.M07945
public import P.M58997
public import P.M67120
public import P.M88703
public import P.M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w137839.w448325

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

theorem w503970 {Γ : Type} [Fintype Γ] {y y' y'' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e)
    (h' : w623087 y' y'' e') : w623087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem w649958 {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e) (he : e ≤ e') :
    w623087 y y' e' := fun X hX => (h X hX).trans he

theorem w024786 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • w381257 s x = w381257 s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact w903466.v171606 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [w903466.w658576, ih]

theorem w217935 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : v527728 f) (G : ∀ α, w889322 w (Γ α)) :
    w623087 (w889322.smul c (v663963 f hf (w889322.v361912 G))) (v663963 f hf (w889322.v361912 fun α => w889322.smul c (G α))) 0 := by
  intro X _
  show dist (c • w381257 Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (w381257 Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [w024786, dist_self]

theorem w678075 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : v527728 f) (z : Fin k → w889322 w Γ) :
    w623087 (v477383.w482450 hν pt t R fun v => v663963 f hf (z v)) (v663963 f hf (v477383.w482450 hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

end w920300.v468098.w137839.w448325

namespace w920300.v468098.w137839

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w416897 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w272274 Q : ℕ} [NeZero w272274] [NeZero Q] {R₀ : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 → w923560 β r sc w683295 US w272274 Q →
    w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ (J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η))
      (w196975 : ∀ x : w386538 Φ β r, w.w514595 sc w272274 (w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      w623087 (w889322.smul (w288658 β r : ℝ≥0) (w889322.v361912 fun x => (J x).tow223076.tow889322)) (v173046.w782227 (2 * r : ℝ≥0) w196975)
          ((w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r))) →
        w623087 (w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322))
          (v477383.v663963 (w919121 β r Φ Q) (v477383.w546029 _)
            (w889322.v361912 fun α => w683382 h η β r k₀ Q w196975 α)) (w648824.v670591 sc 6) := by
  obtain ⟨w175595, w380577⟩ := w289851
  refine ⟨max w175595 1, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q _ _ R₀ hN hR hS hR₀ w541601 J w196975 w513829
  obtain ⟨-, -, -, w041158⟩ := w380577 hN (hR.mono (le_max_left w175595 1)) hS J
  have w890153 : w648824.w841544 sc := hR.env.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w890153.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w337119 : (2 : ℝ) ≤ (w288658 β r : ℝ) := by
    have : 2 ≤ w288658 β r := by unfold w288658; have := hN.w879364; omega
    exact_mod_cast this
  have w112154 : sc.T ≤ h := by
    have h1 : sc.T ^ (max w175595 1) ≤ h := hR.env.w935568
    have h2 : sc.T ≤ sc.T ^ (max w175595 1) := le_self_pow₀ w857782 (by omega)
    linarith
  have w846707 : 0 ≤ w841399 h * w288658 β r := by unfold w841399; have := hN.h_pos; positivity
  have w592256 : ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ) = w841399 h * w288658 β r := Real.coe_toNNReal _ w846707
  have w421401 : sc.T ≤ ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ) := by
    rw [w592256]; unfold w841399; nlinarith
  have w217079 : (0 : ℝ≥0) < Real.toNNReal (w841399 h * w288658 β r) := by
    have : (0 : ℝ) < ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ) := by linarith
    exact_mod_cast this
  set t : ℝ≥0 := Real.toNNReal (w841399 h * w288658 β r) with w709570
  have w733085 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast w217079
  have hG₀ : sc.G ^ 2 ≤ (R₀ : ℝ) / t := by
    rw [le_div_iff₀ w733085, w592256]; nlinarith [sq_nonneg sc.G]
  have hGK : sc.G ^ 2 ≤ (w119364 h β r sc : ℝ) / t := by
    rw [le_div_iff₀ w733085, w592256]
    have hc := Nat.le_ceil (w841399 h * w288658 β r * sc.G ^ 2)
    have : (w119364 h β r sc : ℝ) = (⌈w841399 h * w288658 β r * sc.G ^ 2⌉₊ : ℝ) + 2 := by
      unfold w119364; push_cast; ring
    rw [this]; nlinarith
  set M : ℕ := Fintype.card (w386538 Φ β r) with w357003
  have w315479 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.w219237
  have hK1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have w332441 : Fintype.card (Φ × Fin (r + 1)) ≤ M :=
    Fintype.card_le_of_surjective Prod.fst fun a => ⟨(a, 0), rfl⟩
  have hz : ∀ (v : Fin 3) (α : Φ × Fin (r + 1)), w790130 (w889322.smul ((w288658 β r : ℝ≥0)⁻¹)
      (v173046.v493246 (fun _ : Unit × Fin (w021946 β r + 1) => Q) (some (w592841 v)) (2 * r : ℝ≥0)
        (v173046.w782227 (Q := fun _ : Unit × Fin (w021946 β r + 1) => w272274) (2 * r : ℝ≥0) fun b => w196975 (α, b.2))))
      ((w119364 h β r sc : ℝ) / t) (w648824.v670591 sc 5) := by
    intro v α
    haveI : Nonempty Φ := ⟨α.1⟩
    have w712323 : w021946 β r + 2 * r + 1 ≤ M := by
      have e : M = Fintype.card Φ * (r + 1) * (w021946 β r + 1) := by
        rw [w357003]; simp only [w386538, Fintype.card_prod, Fintype.card_fin]
      have h1 : 1 ≤ Fintype.card Φ := Fintype.card_pos
      have h2 : 1 ≤ w021946 β r := Nat.ceil_pos.2 (by have := hN.w751549; have := hN.w879364; positivity)
      rw [e]
      calc w021946 β r + 2 * r + 1 ≤ (r + 1) * (w021946 β r + 1) := by
            nlinarith [Nat.le_mul_of_pos_right r h2]
        _ ≤ Fintype.card Φ * (r + 1) * (w021946 β r + 1) := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ h1
    have w559366 : ((w021946 β r : ℝ) + 2 * r + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have : ((w021946 β r : ℝ) + 2 * r + 1) ≤ (M : ℝ) := by exact_mod_cast w712323
      linarith
    have w573381 : ∀ u : ℤ, some (w592841 v) = some u → |u| ≤ 2 := by
      intro u hu
      fin_cases v <;> simp [w592841] at hu <;> subst hu <;> norm_num
    have w368581 : (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      have : (1 : ℝ≥0) ≤ (w288658 β r : ℝ≥0) := by
        have : (2 : ℝ≥0) ≤ (w288658 β r : ℝ≥0) := by exact_mod_cast w337119
        exact le_trans (by norm_num) this
      exact_mod_cast inv_le_one_of_one_le₀ this
    have hρ : (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (w021946 β r : ℕ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      push_cast at w368581 ⊢
      linarith
    have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
      have hs := hS.2.2.2.2
      have w979665 : 0 ≤ sc.τ * Q := mul_nonneg sc.w282656.le (Nat.cast_nonneg _)
      rcases le_or_gt 0 (10 * sc.Y ^ sc.n) with ha | ha
      · nlinarith
      · nlinarith
    have w038899 : (Q : ℝ) ≤ w272274 := by
      have hs := hS.1
      have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ w021946 β r := one_le_pow₀ (by norm_num)
      have h5 : (1 : ℝ) ≤ (w021946 β r + 1 : ℝ) := by linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ _)]
      have w911673 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
      have h7 : (1 : ℝ) ≤ (4 : ℝ) ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h5) w911673
      nlinarith
    have w463900 : Real.log w272274 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have w332728 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
      have := Real.log_le_log w332728 w038899
      linarith [hS.2.2.2.1]
    have hnm : (Fintype.card (Unit × Fin (w021946 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
      have : (0 : ℝ) ≤ 2 * r := by positivity
      linarith
    exact v468098.w963775.w186290
      (v173046.w341179 (Q := fun _ : Unit × Fin (w021946 β r + 1) => w272274)
        (Q' := fun _ : Unit × Fin (w021946 β r + 1) => Q) w890153 (some (w592841 v)) w573381 (2 * r : ℝ≥0)
        ((w288658 β r : ℝ≥0)⁻¹) hρ (fun b => w196975 (α, b.2)) (fun _ => hQ') (fun _ => w463900) hnm) hGK
  have w068746 : ∀ i : Fin 3, w623087 (w803705 (Φ := Φ) (β := β) (r := r) (some (w592841 i)) Q
      (w889322.v361912 fun x => (J x).tow223076.tow889322))
      (v663963 (w919121 β r Φ Q) (v477383.w546029 _) (w889322.v361912 fun α =>
        w889322.smul ((w288658 β r : ℝ≥0)⁻¹)
          (v173046.v493246 (fun _ : Unit × Fin (w021946 β r + 1) => Q) (some (w592841 i)) (2 * r : ℝ≥0)
            (v173046.w782227 (Q := fun _ : Unit × Fin (w021946 β r + 1) => w272274) (2 * r : ℝ≥0) fun b => w196975 (α, b.2)))))
      (w648824.v670591 sc 1 * Real.sqrt M) := by
    intro i
    have e1 := w623087.smul ((w288658 β r : ℝ≥0)⁻¹)
      (v173046.w074270 (q' := fun _ : w386538 Φ β r => Q) (some (w592841 i)) (2 * r : ℝ≥0) w513829)
    have e2 := v173046.w074270 (q' := fun _ : w386538 Φ β r => Q) (some (w592841 i)) (2 * r : ℝ≥0)
      (v359527.w166798.w172387 (q := fun _ : w386538 Φ β r => w272274)
        (fun x => w889322.smul (((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (w196975 x).tow223076.tow889322))
    have w694113 := v173046.w569788 (q := fun _ : w386538 Φ β r => w272274) (q' := fun _ : w386538 Φ β r => Q)
      (some (w592841 i)) (2 * r : ℝ≥0) (fun α => w889322.v361912 fun b : Unit × Fin (w021946 β r + 1) =>
        w889322.smul (((w021946 β r - (b.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (w196975 (α, b.2)).tow223076.tow889322)
    have w033666 := w623087.smul ((w288658 β r : ℝ≥0)⁻¹) (w448325.w503970 e2 w694113)
    have w574061 := w448325.w217935 ((w288658 β r : ℝ≥0)⁻¹) _
      (v477383.w546029 (v173046.w919121 fun _ : w386538 Φ β r => Q))
      (fun α => v173046.v493246 (fun _ : Unit × Fin (w021946 β r + 1) => Q) (some (w592841 i)) (2 * r : ℝ≥0)
        (v173046.w782227 (Q := fun _ : Unit × Fin (w021946 β r + 1) => w272274) (2 * r : ℝ≥0) fun b => w196975 (α, b.2)))
    refine w448325.w649958 (w448325.w503970 (w448325.w503970 e1 w033666) w574061) ?_
    have w401770 : (0 : ℝ) < (w288658 β r : ℝ) := by linarith
    push_cast
    field_simp
    simp
  have c1 := w046047 w073045 w993558 (by norm_num) w217079
    (le_max_left R₀ (Fintype.card (Φ × Fin (r + 1)) * w119364 h β r sc))
    (fun i => w803705 (Φ := Φ) (β := β) (r := r) (some (w592841 i)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322))
    (o := 2 * w648824.v670591 sc 5) fun i => v468098.w963775.w186290 (w041158 i) hG₀
  have c2 := w623087.w482450 w073045 w993558 (by norm_num) w217079
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * w119364 h β r sc)) w068746
  have w915672 := w448325.w678075 w073045 (0, 1) t
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * w119364 h β r sc)) (w919121 β r Φ Q) (v477383.w546029 _)
    fun i => w889322.v361912 fun α => w889322.smul ((w288658 β r : ℝ≥0)⁻¹)
      (v173046.v493246 (fun _ : Unit × Fin (w021946 β r + 1) => Q) (some (w592841 i)) (2 * r : ℝ≥0)
        (v173046.w782227 (Q := fun _ : Unit × Fin (w021946 β r + 1) => w272274) (2 * r : ℝ≥0) fun b => w196975 (α, b.2)))
  have w905775 := w623087.v663963 (v477383.w546029 (w919121 β r Φ Q))
    (w253849 w073045 w993558 (by norm_num) w217079
      (le_max_right R₀ (Fintype.card (Φ × Fin (r + 1)) * w119364 h β r sc)) _ hz)
  refine w448325.w649958
    (w448325.w503970 c1 (w448325.w503970 c2 (w448325.w503970 w915672 w905775))) ?_
  obtain ⟨w623347, w747348, -, -, -, -⟩ := v173046.w658928.w170040 w890153
  have w117542 : w648824.v670591 sc 1 ≤ w648824.v670591 sc 5 := by
    rw [v173046.w658928.w380527, v173046.w658928.w380527]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w190759 : 1 / sc.T ≤ w648824.v670591 sc 5 := by
    rw [v173046.w658928.w380527, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w337467 : 0 ≤ w648824.v670591 sc 5 := by rw [v173046.w658928.w380527]; exact Real.rpow_nonneg (by linarith) _
  have w571671 : 1 / (t : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le w404670 w421401
  set K := sc.T ^ (1 / 1000 : ℝ) with w423438
  have hsq : Real.sqrt M ≤ K := by
    have hs0 := Real.sqrt_nonneg (M : ℝ)
    have w344415 := Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    nlinarith
  have hB : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ K := by
    have : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ M := by exact_mod_cast w332441
    linarith
  have hB0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have w598347 : w648824.v670591 sc 5 ≤ K * w648824.v670591 sc 5 := by
    have := mul_le_mul_of_nonneg_right hK1 w337467
    linarith
  have w456038 : w648824.v670591 sc 1 * Real.sqrt M ≤ w648824.v670591 sc 6 / 200 :=
    calc w648824.v670591 sc 1 * Real.sqrt M ≤ w648824.v670591 sc 5 * K := mul_le_mul w117542 hsq (Real.sqrt_nonneg _) w337467
      _ = K * w648824.v670591 sc 5 := mul_comm _ _
      _ ≤ w648824.v670591 sc 6 / 200 := w623347
  have w475049 : 2 * w648824.v670591 sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ 2 * (w648824.v670591 sc 6 / 200) := by
    have h1 : w648824.v670591 sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ w648824.v670591 sc 5 * K := mul_le_mul_of_nonneg_left hB w337467
    have h2 : w648824.v670591 sc 5 * K = K * w648824.v670591 sc 5 := mul_comm _ _
    have h3 : 2 * w648824.v670591 sc 5 * Fintype.card (Φ × Fin (r + 1)) =
        2 * (w648824.v670591 sc 5 * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have w303567 : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ 22 * (w648824.v670591 sc 6 / 200) := by
    have h1 : 1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ w648824.v670591 sc 5 * K :=
      mul_le_mul (w571671.trans w190759) hB hB0 w337467
    have h2 : w648824.v670591 sc 5 * K = K * w648824.v670591 sc 5 := mul_comm _ _
    have h3 : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) =
        22 * (1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have w824431 : 4 * (2 * w648824.v670591 sc 5) ≤ 8 * (w648824.v670591 sc 6 / 200) := by linarith
  have w353047 : 4 / (t : ℝ) + 2 / (t : ℝ) ≤ 6 * (w648824.v670591 sc 6 / 200) := by
    have h3 : 4 / (t : ℝ) + 2 / (t : ℝ) = 6 * (1 / (t : ℝ)) := by ring
    rw [h3]
    linarith
  have hfin : 4 * (2 * w648824.v670591 sc 5) + (4 / (t : ℝ) + 2 / (t : ℝ)) + w648824.v670591 sc 1 * Real.sqrt M +
      2 * w648824.v670591 sc 5 * Fintype.card (Φ × Fin (r + 1)) + 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤
      w648824.v670591 sc 6 := by
    linarith
  refine le_trans (le_of_eq ?_) hfin
  ring

end w920300.v468098.w137839
