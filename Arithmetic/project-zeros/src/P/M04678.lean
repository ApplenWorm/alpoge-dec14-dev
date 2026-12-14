module

public import P.M49084
public import P.M03134
public import P.M69489
public import P.M24216
public import P.M35002

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w599604.w543356
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w618249

theorem w954858 (E : w541013 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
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

theorem w097543 (E : w541013 L) {m r q : ℕ} (h : E.v886155 m r q) (hq : 1 ≤ q) :
    Real.log q ≤ (E.Z ^ 5 + 1) * E.Z := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w460004 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.w982104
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
  have w144009 : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.w646443 := by exact_mod_cast E.w940696
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.w484530, E.w749008]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.w890138.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.w419725
  have w464893 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.Z :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := h2
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h3 w464893 w372620 (by positivity)

theorem w037822 (E : w541013 L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
    one_add_mul_le_pow (by norm_num) _
  have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.w982104
  have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) hP _
  have h3 := E.pow_le
  norm_num at h1
  linarith

end w618249

theorem w575477 : ∃ κ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    E.v970510 (w539138 F) ∧ w225675 (w539138 F) ≤ E.Z ^ κ ∧ v050344 (fun ω (j : Fin F.S.r) => w873665 F j ω) (w539138 F) := by
  obtain ⟨c, hc⟩ := w920300.w192360.w033484 (L := L) 8
  refine ⟨8, c, fun E hE F => ?_⟩
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w449104 : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.w713121
  have hfr : w369767 (v908891 (fun ω (i : Fin F.S.r) => F.X.X' i ω)
      (fun ω => ((fun i : Fin (F.S.r + 1 - F.S.r) => F.X.X (F.S.r + i) ω), F.X.U ω))) :=
    v349236.w785909.Frame.w536483 F.X F.S.r le_rfl
  obtain ⟨hXs, -, hi⟩ := w250976.1 hfr
  have hX' : ∀ j : Fin F.S.r, w369767 (F.X.X' j) := fun j => (w834876.1 hXs).1 j
  have w675658 : ∀ j : Fin F.S.r, w369767 (w873665 F j) := by
    intro j
    have hij : w357961.w080701.Indep (F.X.X' j) (fun ω => F.X.U ω) :=
      hi.mono (fun x y h => congrFun h j) (fun x y h => congrArg Prod.snd h)
    exact (w357961.w080701.Indep.w381272 (hX' j) hij
      fun u => Equiv.subRight (v349236.w785909.w249855 (F.S.N j) (u j))).1
  have w073504 : 0 < E.g.β * E.Z := mul_pos E.g.w751549 (by linarith)
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ w073504.le
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := fun j => by
    rw [Real.coe_toNNReal']; exact max_le (F.w364546 j) w073504.le
  have w038255 : ∀ j : Fin F.S.r, (E.A)⁻¹ * (F.σ j).toNNReal ≤ 1 := by
    intro j
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_inv, hA, NNReal.coe_one,
      inv_mul_le_iff₀ w073504, mul_one]
    exact hσ j
  have hw : w539138 F = w381257 Finset.univ fun j : Fin F.S.r =>
      ((E.A)⁻¹ * (F.σ j).toNNReal) • w851296 E.w.W (w873665 F j) := by
    show (E.A)⁻¹ • w536291 F = _
    unfold w536291
    rw [w080701.w024786]
    congr 1
    funext j
    rw [smul_smul]
  have w463900 : ∀ j : Fin F.S.r, Real.log (Fintype.card (w778835 E.w.D (F.S.N j))) ≤ E.Z ^ 8 := by
    intro j
    have hN1 : 1 ≤ F.S.N j := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have hj : (j : ℕ) ≤ F.r := by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega
    have hl := w618249.w097543 E (F.side j hj) hN1
    have hcd : (Fintype.card (w778835 E.w.D (F.S.N j)) : ℝ) = (F.S.N j : ℝ) ^ Fintype.card E.w.D := by
      simp [w778835, Fintype.card_pi, ZMod.card]
    have w308160 : 0 ≤ Real.log (F.S.N j : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have w022138 : E.Z ^ 5 + 1 ≤ E.Z ^ 6 := by
      have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ w081952
      have h7 : 100 * E.Z ^ 5 ≤ E.Z * E.Z ^ 5 := mul_le_mul_of_nonneg_right w512847 (by positivity)
      have e : E.Z ^ 6 = E.Z * E.Z ^ 5 := by ring
      rw [e]; linarith
    rw [hcd, Real.log_pow]
    calc ((Fintype.card E.w.D : ℕ) : ℝ) * Real.log (F.S.N j) ≤ E.Z * ((E.Z ^ 5 + 1) * E.Z) :=
          mul_le_mul (w618249.w037822 E) hl w308160 (by linarith)
      _ ≤ E.Z * (E.Z ^ 6 * E.Z) := by gcongr
      _ = E.Z ^ 8 := by ring
  have hF : ∀ j : Fin F.S.r, w225675 (w851296 E.w.W (w873665 F j)) ≤ E.Z ^ 4 := by
    intro j
    have h2 : w225675 (w851296 E.w.W (w873665 F j)) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [w881223 E _ (w675658 j), show (E.Z ^ 4) ^ 2 = E.Z ^ 8 by ring]
      exact w463900 j
    exact (pow_le_pow_iff_left₀ (w603083 _) (by positivity) (by norm_num)).1 h2
  refine ⟨?_, ?_, ?_⟩
  · have hT := hc E hE (ν := Empty) (μ := Fin F.S.r) 0 (fun i => i.elim) (fun _ => 1)
      (fun i => i.elim) (fun j => w778835 E.w.D (F.S.N j)) (fun j => w873665 F j) (fun _ => 0)
      (fun j => (E.A)⁻¹ * (F.σ j).toNNReal)
      (by rw [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by rw [Fintype.card_fin]; exact w449104.trans (le_self_pow₀ w081952 (by norm_num)))
      (fun i => i.elim) (fun i => i.elim) w675658 w463900 (fun i => i.elim) w038255
    rw [hw]
    simpa only [Finset.univ_eq_empty, w715694, w305512] using hT
  · rw [hw]
    refine (w618249.w954858 E _ _).trans ?_
    calc ∑ j : Fin F.S.r, w225675 (((E.A)⁻¹ * (F.σ j).toNNReal) • w851296 E.w.W (w873665 F j))
          ≤ ∑ _j : Fin F.S.r, E.Z ^ 4 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [w889675]
          calc _ ≤ 1 * E.Z ^ 4 :=
                mul_le_mul (by exact_mod_cast w038255 j) (hF j) (w603083 _) zero_le_one
            _ = E.Z ^ 4 := one_mul _
      _ = F.S.r * E.Z ^ 4 := by simp
      _ ≤ E.Z * E.Z ^ 4 := mul_le_mul_of_nonneg_right w449104 (by positivity)
      _ = E.Z ^ 5 := by ring
      _ ≤ E.Z ^ 8 := pow_le_pow_right₀ w081952 (by norm_num)
  · rw [hw]
    refine w883580.Field.v690086.w993584.w088508.w185167 E.w Finset.univ fun j _ => ?_
    have h0 : v050344 (fun ω (i : Fin F.S.r) => w873665 F i ω) (w851296 E.w.W (w873665 F j)) :=
      (w866599 (w675658 j).1).mono fun ω ω' h => congrFun h j
    intro g hg
    rw [smul_comm, h0 g hg]

end w920300.w541013.w262893.w599604.w543356

end
