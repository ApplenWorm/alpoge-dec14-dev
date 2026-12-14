module

public import P.M13559
public import P.M89834
public import P.M52545
public import P.M18102
public import P.M87397

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928397
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w165539

theorem w639238 {D : Type} [Fintype D] [DecidableEq D] {P M N : ℕ} [NeZero N] (hN : N = P * M)
    {x y : w778835 D N} (h1 : v349236.w785909.w249855 P x = v349236.w785909.w249855 P y)
    (h2 : v349236.w785909.w967518 P M x = v349236.w785909.w967518 P M y) : x = y := by
  funext c
  have e1 := congrFun h1 c
  have e2 := congrFun h2 c
  simp only [v349236.w785909.w249855, v349236.w785909.w967518] at e1 e2
  rw [ZMod.natCast_eq_natCast_iff'] at e1 e2
  have w595136 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h, zero_mul] at hN; omega
    · exact h
  have hx : (x c).val < M * P := by rw [mul_comm, ← hN]; exact (x c).val_lt
  have hy : (y c).val < M * P := by rw [mul_comm, ← hN]; exact (y c).val_lt
  have qx : (x c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hx
  have w115766 : (y c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hy
  rw [Nat.mod_eq_of_lt qx, Nat.mod_eq_of_lt w115766] at e2
  apply ZMod.val_injective
  rw [← Nat.div_add_mod (x c).val P, ← Nat.div_add_mod (y c).val P, e1, e2]

theorem w262857 (E : w541013 L) {Γ Δ : Type} (Z : w131897 → Γ) (Z' : w131897 → Δ)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : w851296 E.w.W Z = w851296 E.w.W Z' := by
  unfold w851296
  congr 2
  exact Setoid.ext fun ω ω' => h ω ω'

theorem w196889 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w344428 (E : w541013 L) {S : v349236.w785909.w923560}
    (X : v349236.w785909.w673210 S E.w.D) {j : ℕ} (hj : j < S.r) {τ T : ℝ}
    (hτ : 2 * (Fintype.card E.w.D : ℝ) * S.Ω / S.N (j + 1) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log (Fintype.card (w778835 E.w.D S.P × w778835 E.w.D (S.w997774 j))) ≤ T) :
    dist (w851296 E.w.W (X.X' j)) (w851296 E.w.W fun ω => (X.δ j ω, X.H j ω)) ≤ 2 * w883580.w176568 τ T := by
  have hsplit : w851296 E.w.W (X.X' j) =
      w851296 E.w.W fun ω => (X.δ j ω, v349236.w785909.w967518 S.P (S.w997774 j) (X.X' j ω)) := by
    apply w262857 E
    intro ω ω'
    beta_reduce
    rw [← X.w913647 j ω, ← X.w913647 j ω']
    constructor
    · intro e
      rw [e]
    · intro e
      exact w639238 (S.w287948 j) (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have w411462 : Loc (X.X' j) := by
    refine (X.w536483 (j + 1) (by omega)).1.w966344 ?_
    intro ω ω' e
    have h := congrArg (fun t => t.1 ⟨j, by omega⟩) e
    simpa using h
  have w189426 : Loc fun ω => (X.δ j ω, v349236.w785909.w967518 S.P (S.w997774 j) (X.X' j ω)) := by
    refine w411462.w966344 ?_
    intro ω ω' e
    beta_reduce
    rw [← X.w913647 j ω, ← X.w913647 j ω', e]
  have w566196 : Loc fun ω => (X.V ω, X.A ω) := by
    refine X.w405995.1.w966344 ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.2.1, e.2.2.1⟩
  have w226872 : Loc (X.H j) := by
    refine (w566196.w966344 X.w943960).w966344 ?_
    intro ω ω' e
    exact congrFun e ⟨j, hj⟩
  have w520765 : Loc (X.δ j) := by
    refine w411462.w966344 ?_
    intro ω ω' e
    rw [← X.w913647 j ω, ← X.w913647 j ω', e]
  have w685069 : Loc fun ω => (X.δ j ω, X.H j ω) := w520765.v908891 w226872
  have hpr : v780494 (fun ω => (X.δ j ω, v349236.w785909.w967518 S.P (S.w997774 j) (X.X' j ω)) ≠
      (X.δ j ω, X.H j ω)) ≤ τ := by
    have he : (fun ω => (X.δ j ω, v349236.w785909.w967518 S.P (S.w997774 j) (X.X' j ω)) ≠
        (X.δ j ω, X.H j ω)) = fun ω => v349236.w785909.w967518 S.P (S.w997774 j) (X.X' j ω) ≠ X.H j ω := by
      funext ω
      simp only [ne_eq, Prod.mk.injEq, true_and]
    rw [he]
    exact (X.w090796 j hj).trans hτ
  rw [hsplit]
  exact w545772 E.w.W w189426 w685069 hpr hτ2 hT

end w165539

open w165539 in
theorem w176568 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 F.w653813) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 (w321216 F)) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := w595988.w986353.w750220 (L := L)
  refine ⟨0, c₀ + 10 * k + 51, ?_⟩
  intro E hE F _
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.w751549
  have hB : w225675 F.B ≤ E.Z := (hc₀ E (hE.mono (by omega)) F).2.1
  have w879478 : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hcR : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have w813904 : E.sc.T ^ E.w229224 ≤ E.g.β := E.w654594.1.2.2.2.1
  have w099227 : (E.g.β * E.sc.T) ^ E.w229224 ≤ E.sc.lo := E.w654594.1.2.2.2.2.1
  have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) w813904
  have w874779 : E.sc.T ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.lo :=
    calc E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.T := hE.2.1
      _ ≤ E.g.β * E.sc.T := w874779
      _ ≤ (E.g.β * E.sc.T) ^ E.w229224 := le_self_pow₀ (by nlinarith) (by omega)
      _ ≤ E.sc.lo := w099227
  have w053036 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    unfold w541013.Υ w541013.P
    push_cast
    exact E.w512968
  have w907708 : 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ (E.Υ : ℝ) ^ 2 :=
    calc 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ E.Z * E.Z * (E.Z ^ (k + 5)) ^ 40 := by
          gcongr; linarith
      _ = E.Z ^ (40 * k + 202) := by ring
      _ ≤ E.Z ^ (4 * (c₀ + 10 * k + 51)) := pow_le_pow_right₀ w081952 (by omega)
      _ = ((E.Z ^ (c₀ + 10 * k + 51)) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := by gcongr
      _ ≤ (E.Υ : ℝ) ^ 2 := by gcongr
  have w460004 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.w982104
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    exact le_trans (h2.le.trans h3) E.pow_le
  have w758293 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have w985095 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos w019127).trans (by linarith)
  have w569273 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have w789912 : (100 : ℝ) ≤ E.Z ^ (k + 5) := w512847.trans (le_self_pow₀ w081952 (by omega))
  have hτ2 : ((E.Z ^ (k + 5)) ^ 40)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (w789912.trans (le_self_pow₀ (by linarith) (by norm_num))))
  have w472331 : w883580.w176568 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) ≤ 2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ :=
    w883580.Field.v690086.w231883.w445296 w789912 (by positivity) le_rfl
  have hd : ∀ j : Fin F.S.r, dist (w851296 E.w.W (F.X.X' j)) (w851296 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)) ≤
      2 * w883580.w176568 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) := by
    intro j
    have w693883 : (j : ℕ) < F.r := F.r_eq ▸ j.2
    refine w344428 E F.X j.2 ?_ hτ2 ?_
    · have hN : F.S.Ω * E.Υ ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by
        have a3 : F.S.N F.r ≤ F.S.N ((j : ℕ) + 1) := by
          rw [← F.r_eq]
          unfold v349236.w785909.w923560.N
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _))
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
        calc F.S.Ω * E.Υ ^ 2 = E.Υ * (E.Υ * F.S.Ω) := by ring
          _ ≤ E.Υ * F.S.w245590 := Nat.mul_le_mul_left _ F.w851727
          _ ≤ F.S.N F.r := F.w185369
          _ ≤ F.S.N ((j : ℕ) + 1) := a3
      have hN' : (F.S.Ω : ℝ) * (E.Υ : ℝ) ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by exact_mod_cast hN
      have w128625 : (0 : ℝ) < F.S.N ((j : ℕ) + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have w404670 : ((E.Z ^ (k + 5)) ^ 40) ≠ 0 := by positivity
      rw [div_le_iff₀ w128625]
      calc 2 * (Fintype.card E.w.D : ℝ) * F.S.Ω ≤ 2 * E.Z * F.S.Ω := by gcongr
        _ = ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (2 * E.Z * (E.Z ^ (k + 5)) ^ 40)) := by
          field_simp
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (E.Υ : ℝ) ^ 2) := by gcongr
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * F.S.N ((j : ℕ) + 1) := by gcongr
    · have hcard : Fintype.card (w778835 E.w.D F.S.P × w778835 E.w.D (F.S.w997774 j)) =
          F.S.N j ^ Fintype.card E.w.D := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card,
          F.S.w287948 j, mul_pow]
      have w365757 : F.S.N j ≤ E.top := by
        rcases (F.side j w693883.le).2.2 with h | h
        · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
        · exact h.le
      have w128625 : (0 : ℝ) < F.S.N j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have w160814 : Real.log (F.S.N j : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
        calc Real.log (F.S.N j : ℝ) ≤ Real.log (E.top : ℝ) :=
              Real.log_le_log w128625 (by exact_mod_cast w365757)
          _ = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
              unfold w541013.top
              push_cast
              rw [Real.log_pow]
      have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      rw [hcard]
      push_cast
      rw [Real.log_pow]
      calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j : ℝ)
          ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ)) :=
            mul_le_mul_of_nonneg_left w160814 (Nat.cast_nonneg _)
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
        _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
            mul_le_mul hceil w758293 (mul_nonneg (Nat.cast_nonneg _) w569273) (by positivity)
        _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul_of_nonneg_left w985095 (by positivity)
        _ ≤ (E.Z ^ 5 + E.Z ^ 5) * E.Z := by gcongr; exact one_le_pow₀ w081952
        _ = 2 * E.Z ^ 6 := by ring
        _ ≤ E.Z * E.Z ^ 6 := by gcongr; linarith
        _ = E.Z ^ 7 := by ring
        _ ≤ E.Z ^ ((k + 5) * 20) := pow_le_pow_right₀ w081952 (by omega)
        _ = (E.Z ^ (k + 5)) ^ 20 := pow_mul _ _ _
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (F.w364546 j) (mul_pos hβ w019127).le
  have w029106 : 0 ≤ 2 * w883580.w176568 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hD1 : dist F.w653813 (w321216 F) ≤ ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * w883580.w176568 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) := by
    unfold w168529.w653813 w321216
    refine (w196889 _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left (hd j) (NNReal.coe_nonneg _)
  have w750152 : ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * w883580.w176568 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) ≤
      ∑ _j : Fin F.S.r, E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul (hσ j) (by linarith) w029106 (mul_pos hβ w019127).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w750152
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.w713121
  have hx0 : 0 ≤ E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) := by
    have : 0 ≤ ((E.Z ^ (k + 5)) ^ 10)⁻¹ := by positivity
    have := (mul_pos hβ w019127).le
    positivity
  have hD : dist F.w653813 (w321216 F) ≤ E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹))) :=
    hD1.trans (w750152.trans (mul_le_mul_of_nonneg_right hr hx0))
  have w680324 : E.S.b F.B (E.S.v885041 F.w653813) - E.S.b F.B (E.S.v885041 (w321216 F)) ≤
      dist F.B F.B * w225675 F.w653813 + w225675 F.B * dist F.w653813 (w321216 F) :=
    E.S.v485645.w344021 F.B F.B F.w653813 (w321216 F)
  rw [dist_self, zero_mul, zero_add] at w680324
  have w036682 : 4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hpos : (0 : ℝ) < (E.Z ^ (k + 5)) ^ 10 := by positivity
    have w806963 : (0 : ℝ) < E.Z ^ k := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ w806963]
    calc 4 * E.Z ^ 3 * E.Z ^ k ≤ E.Z * E.Z ^ 3 * E.Z ^ k := by gcongr; linarith
      _ = E.Z ^ (k + 4) := by ring
      _ ≤ E.Z ^ ((k + 5) * 10) := pow_le_pow_right₀ w081952 (by omega)
      _ = (E.Z ^ (k + 5)) ^ 10 := pow_mul _ _ _
  have w399197 : w225675 F.B * dist F.w653813 (w321216 F) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    calc w225675 F.B * dist F.w653813 (w321216 F)
        ≤ E.Z * (E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)))) :=
          mul_le_mul hB hD dist_nonneg w019127.le
      _ = E.g.β * (4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left w036682 hβ.le
  linarith

end w920300.w541013.w928397

end
