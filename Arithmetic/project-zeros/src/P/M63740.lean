module

public import P.M49084
public import P.M69489
public import P.M17198
public import P.M24216

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w599604
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w760445 (E : w541013 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (w381257 s u).v463997 = ∑ i ∈ s, (u i).v463997 := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).v463997 = (l.map w560912.v463997).sum := by
    intro l
    induction l with
    | nil => simpa using w560912.w745794
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, w560912.w115079, ih]
  unfold w381257
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem w917885 (E : w541013 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    w225675 (w381257 s u) ≤ ∑ i ∈ s, w225675 (u i) := by
  have w046396 : ∀ x y : E.w.W.M.F, w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
    intro x y
    have h := w909958 x y
    have hi := (abs_le.mp (w248048 x y)).2
    nlinarith [w603083 (x ⊞₂ y), w603083 x, w603083 y]
  have key : ∀ l : List E.w.W.M.F, w225675 (l.foldr (· ⊞₂ ·) 0) ≤ (l.map w225675).sum := by
    intro l
    induction l with
    | nil => simp [w986523]
    | cons x l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (w046396 _ _).trans (by linarith)
  unfold w381257
  refine (key _).trans (le_of_eq ?_)
  rw [List.map_map]
  exact Finset.sum_map_toList s _

theorem w819048 (E : w541013 L) {m q : ℕ} [NeZero q] {a : w354910 L} {X : w131897 → w778835 E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : w354910.w662836 E.g m a) (hq : w668408 E.w E.sc m q) (hX : w369767 X) :
    (E.ℛ.w293067 a q X).v463997 = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem w846125 (E : w541013 L) {m r q : ℕ} (h : E.v886155 m r q) (hq : 1 ≤ q) :
    Real.log q ≤ (E.Z ^ 5 + 1) * E.Z := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w460004 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.w982104
  have w144009 : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.w646443 := by exact_mod_cast E.w940696
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.w484530, E.w749008]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.w890138.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.w419725
  have w367671 : q ≤ E.top := by
    rcases h.2.2 with h' | h'
    · have w524409 : 1 ≤ E.Υ := Nat.one_le_pow _ _ (by have := E.w982104; show 0 < (E.p.1.P : ℕ); omega)
      calc q = q * 1 := (mul_one _).symm
        _ ≤ q * E.Υ := Nat.mul_le_mul_left _ w524409
        _ ≤ E.top := h'
    · exact h'.le
  have w255358 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have h0 : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast w367671
    simpa [w541013.top, w541013.P] using h0
  have h2 := Real.log_le_log w255358 h1
  rw [Real.log_pow] at h2
  have h3 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have w372620 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have w464893 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.Z :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := h2
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h3 w464893 w372620 (by positivity)

theorem v022429 (hH : v690086.w416668 L) : ∃ κ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    F.B.v463997 = 0 ∧ w225675 F.B ≤ E.Z ^ κ ∧ (u₀ F).v463997 = 0 ∧ w225675 (u₀ F) ≤ E.Z ^ κ ∧
      (w539138 F).v463997 = 0 ∧ w225675 (w539138 F) ≤ E.Z ^ κ := by
  obtain ⟨c₁, hc₁⟩ := w776504 (L := L)
  obtain ⟨c₂, hc₂⟩ := w696611 (L := L) 1
  refine ⟨8, c₁ + c₂, fun E hE F => ?_⟩
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have hm1 : 1 ≤ F.m' := F.w562341.trans F.w206267
  have w449104 : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.w713121
  have hfr : w369767 (v908891 (fun ω (i : Fin F.S.r) => F.X.X' i ω)
      (fun ω => ((fun i : Fin (F.S.r + 1 - F.S.r) => F.X.X (F.S.r + i) ω), F.X.U ω))) :=
    v349236.w785909.Frame.w536483 F.X F.S.r le_rfl
  obtain ⟨hXs, -, hi⟩ := w250976.1 hfr
  have hX' : ∀ j : Fin F.S.r, w369767 (F.X.X' j) := fun j => (w834876.1 hXs).1 j
  have w966046 : w369767 (F.X.X 0) := by
    have h0 := v349236.w785909.Frame.w536483 F.X 0 (Nat.zero_le _)
    exact (w834876.1 (w063112.w812984 (w063112.w949131 h0))).1 ⟨0, by omega⟩
  have w675658 : ∀ j : Fin F.S.r, w369767 (w873665 F j) := by
    intro j
    have hij : w357961.w080701.Indep (F.X.X' j) (fun ω => F.X.U ω) :=
      hi.mono (fun x y h => congrFun h j) (fun x y h => congrArg Prod.snd h)
    exact (w357961.w080701.Indep.w381272 (hX' j) hij
      fun u => Equiv.subRight (v349236.w785909.w249855 (F.S.N j) (u j))).1
  have hadm : ∀ j : Fin F.S.r, w668408 E.w E.sc F.m' (F.S.N j) := fun j =>
    F.adm j (by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact w819048 E F.w988617.1 F.w988617.2.1 F.w988617.2.2.2.1 F.w988617.2.2.2.2 w966046
  · have h : w225675 F.B ^ 2 ≤ E.Z ^ 2 :=
      hc₁ E (hE.mono (by omega)) F.m (F.S.N 0) (E.w740982 F.v) (F.X.X 0) F.w988617 w966046
    have hle : w225675 F.B ≤ E.Z := (pow_le_pow_iff_left₀ (w603083 _) (by linarith) (by norm_num)).1 h
    exact hle.trans (le_self_pow₀ w081952 (by norm_num))
  · show (w381257 Finset.univ fun j : Fin F.S.r => E.ℛ.w293067 (F.e j) (F.S.N j) (F.X.X' j)).v463997 = 0
    rw [w760445 E]
    exact Finset.sum_eq_zero fun j _ =>
      w819048 E hm1 F.w881334 (w346616.w205903.w608962 F j) (hadm j) (hX' j)
  · have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ 1 := by
      rw [Fintype.card_fin, pow_one]; exact w449104
    have h := hc₂ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
      (fun j => F.X.X' j) hcard
      (fun j => ⟨hm1, F.w881334, F.w713121, w346616.w205903.w608962 F j, hadm j⟩) hX'
    exact h.trans (pow_le_pow_right₀ w081952 (by norm_num))
  · show ((E.A)⁻¹ • w536291 F).v463997 = 0
    rw [w560912.w064075]
    have h0 : (w536291 F).v463997 = 0 := by
      unfold w536291
      rw [w760445 E]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hm : (w851296 E.w.W (w873665 F j)).v463997 = 0 := (E.w.W.w292090 (w437213 (w675658 j).1)).1
      rw [w560912.w064075, hm, mul_zero]
    rw [h0, mul_zero]
  · show w225675 ((E.A)⁻¹ • w536291 F) ≤ E.Z ^ 8
    rw [w889675]
    have w073504 : 0 < E.g.β * E.Z := mul_pos E.g.w751549 (by linarith)
    have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ w073504.le
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
        one_add_mul_le_pow (by norm_num) _
      have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.w982104
      have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
        pow_le_pow_left₀ (by norm_num) hP _
      have h3 := E.pow_le
      norm_num at h1
      linarith
    have w022138 : E.Z ^ 5 + 1 ≤ E.Z ^ 6 := by
      have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ w081952
      have h7 : 100 * E.Z ^ 5 ≤ E.Z * E.Z ^ 5 := mul_le_mul_of_nonneg_right w512847 (by positivity)
      have e : E.Z ^ 6 = E.Z * E.Z ^ 5 := by ring
      rw [e]; linarith
    have hF : ∀ j : Fin F.S.r, w225675 (w851296 E.w.W (w873665 F j)) ≤ E.Z ^ 4 := by
      intro j
      have h1 := w881223 E (w873665 F j) (w675658 j)
      have hN1 : 1 ≤ F.S.N j := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have hj : (j : ℕ) ≤ F.r := by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega
      have w463900 := w846125 E (F.side j hj) hN1
      have hc : (Fintype.card (w778835 E.w.D (F.S.N j)) : ℝ) = (F.S.N j : ℝ) ^ Fintype.card E.w.D := by
        simp [w778835, Fintype.card_pi, ZMod.card]
      have w308160 : 0 ≤ Real.log (F.S.N j : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      have h2 : w225675 (w851296 E.w.W (w873665 F j)) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
        rw [h1, hc, Real.log_pow]
        calc ((Fintype.card E.w.D : ℕ) : ℝ) * Real.log (F.S.N j) ≤ E.Z * ((E.Z ^ 5 + 1) * E.Z) :=
              mul_le_mul hd w463900 w308160 (by linarith)
          _ ≤ E.Z * (E.Z ^ 6 * E.Z) := by gcongr
          _ = (E.Z ^ 4) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (w603083 _) (by positivity) (by norm_num)).1 h2
    have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := fun j => by
      rw [Real.coe_toNNReal']; exact max_le (F.w364546 j) w073504.le
    have hT : w225675 (w536291 F) ≤ F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by
      unfold w536291
      refine (w917885 E _ _).trans ?_
      calc ∑ j : Fin F.S.r, w225675 ((F.σ j).toNNReal • w851296 E.w.W (w873665 F j)) ≤
            ∑ _j : Fin F.S.r, E.g.β * E.Z * E.Z ^ 4 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [w889675]
            exact mul_le_mul (hσ j) (hF j) (w603083 _) w073504.le
        _ = F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by simp
    rw [NNReal.coe_inv, hA]
    calc (E.g.β * E.Z)⁻¹ * w225675 (w536291 F) ≤ (E.g.β * E.Z)⁻¹ * (F.S.r * (E.g.β * E.Z * E.Z ^ 4)) :=
          mul_le_mul_of_nonneg_left hT (inv_nonneg.2 w073504.le)
      _ = F.S.r * E.Z ^ 4 * ((E.g.β * E.Z)⁻¹ * (E.g.β * E.Z)) := by ring
      _ = F.S.r * E.Z ^ 4 := by rw [inv_mul_cancel₀ w073504.ne', mul_one]
      _ ≤ E.Z * E.Z ^ 4 := mul_le_mul_of_nonneg_right w449104 (by positivity)
      _ = E.Z ^ 5 := by ring
      _ ≤ E.Z ^ 8 := pow_le_pow_right₀ w081952 (by norm_num)

end w920300.w541013.w262893.w599604

end
