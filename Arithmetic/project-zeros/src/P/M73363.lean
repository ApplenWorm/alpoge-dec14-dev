module

public import P.M20465
public import P.M55734
public import P.M81318
public import P.M17198
public import P.M74183
public import P.M67268
public import P.M30314

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w540824
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section w673210

variable {E : w541013 L}

theorem w536614 (F : E.w168529) (j : Fin F.S.r) (ω : w131897) :
    F.X.X' j ω = w873665 F j ω + v349236.w785909.w249855 (F.S.N j) (F.X.U ω j) := by
  unfold w873665
  exact (sub_add_cancel _ _).symm

theorem w020969 (F : E.w168529) : w369767 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  w369767.v206528 (F.X.w536483 F.S.r le_rfl)

theorem w115818 (F : E.w168529) : w369767 fun ω (j : Fin F.S.r) => (w873665 F j ω, F.X.U ω j) := by
  have h := F.X.w536483 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → w778835 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → w778835 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → w778835 E.w.D F.S.w245590) ≃
      ((j : Fin F.S.r) → w778835 E.w.D (F.S.N j) × w778835 E.w.D F.S.w245590) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → w778835 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - v349236.w785909.w249855 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + v349236.w785909.w249855 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : w369767 (v908891 (fun ω (j : Fin F.S.r) => (w873665 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    w063112.w523873 h e
  exact w369767.v206528 h2

theorem w656546 (F : E.w168529) (j : ℕ) : ∀ k : ℕ, j + k ≤ F.S.r → F.S.N (j + k) ≤ F.S.N j := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := F.S.w747782 (j + k) (by omega)
    have w713276 : F.S.N (j + k) ≠ 0 := NeZero.ne _
    have hP : 0 < F.S.P * F.S.P ^ F.S.υ := by
      rcases Nat.eq_zero_or_pos (F.S.P * F.S.P ^ F.S.υ) with h | h
      · rw [h2, h, zero_mul] at w713276
        exact absurd rfl w713276
      · exact h
    have h3 : F.S.N (j + k + 1) ≤ F.S.N (j + k) := by
      rw [h2]
      exact Nat.le_mul_of_pos_left _ hP
    rw [← add_assoc]
    exact le_trans h3 h1

end w673210

theorem w455153 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ (F : E.w168529) (j : Fin F.S.r),
    dist (E.ℛ.w293067 (F.e j) (F.S.N j) (F.X.X' j) ⊞₂ (F.σ j / E.A).toNNReal • w851296 E.w.W (w873665 F j))
      (E.ℛ.w293067 (F.e j) F.S.w245590 (fun ω => F.X.U ω j) ⊞₂ (F.σ j / E.A).toNNReal • w851296 E.w.W (w873665 F j)) ≤
      3 * (E.sc.e * E.sc.T ^ 2) := by
  obtain ⟨c₁, h₁⟩ := w753741 (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F j
  have w371426 : E.v364617 c₁ := hE.mono (by omega)
  obtain ⟨hcR, -, -⟩ := hE
  have hr := F.r_eq
  have hj := j.isLt
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.w472339
  have w814361 : 0 < E.g.β := E.g.w751549
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [w541013.A, Real.coe_toNNReal _ (mul_nonneg w814361.le w019127.le)]
  have w671926 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.w562341.trans F.w206267
  have w577631 : w733139 E.w E.sc E.w229224 E.B F.m' (F.e j) :=
    ⟨hm1, F.w881334, E.g, E.w654594, E.w989337, w346616.w205903.w608962 F j⟩
  have w223311 : w668408 E.w E.sc F.m' (F.S.N j) := F.adm j (by omega)
  have w969483 : w369767 fun ω => (w873665 F j ω, F.X.U ω j) :=
    (w834876.1 (w115818 F)).1 j
  have w129980 : w369767 (w873665 F j) := w369767.v206528 w969483
  have hXZ : w369767 (v908891 (fun ω => F.X.U ω j) (w873665 F j)) :=
    w063112.w523873 w969483 (Equiv.prodComm _ _)
  have hX' : w369767 (F.X.X' j) := (w834876.1 (w020969 F)).1 j
  have hH : H (w873665 F j) ≤ E.sc.T ^ 2 := by
    rw [w369767.H w129980]
    have hcard : Real.log (Fintype.card (w778835 E.w.D (F.S.N j))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
      have : (Fintype.card (w778835 E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [w778835, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    rw [hcard]
    exact w223311.2.trans (le_self_pow₀ w857782 (by norm_num))
  have w994966 : ∀ τ k μ, F.e j τ k μ ≤ (F.σ j / E.A).toNNReal := by
    intro τ k μ
    simp only [w168529.e, w002086]
    split_ifs
    · have hind : (E.w317654 F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
        unfold Set.indicator
        split_ifs <;> simp
      calc (F.α (k + j) / (E.A : ℝ)).toNNReal * (E.w317654 F.i).indicator 1 μ
          ≤ (F.α (k + j) / (E.A : ℝ)).toNNReal * 1 := mul_le_mul_of_nonneg_left hind (by positivity)
        _ = (F.α (k + j) / (E.A : ℝ)).toNNReal := mul_one _
        _ ≤ (F.σ j / E.A).toNNReal := Real.toNNReal_le_toNNReal
            (div_le_div_of_nonneg_right ((F.w228776 _).trans (F.w208730 (Nat.le_add_left _ _))) w671926.le)
    · positivity
  have hs : (F.σ j / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one, div_le_one w671926, hA]
    exact F.w364546 j
  have w679236 : F.S.w245590 * E.Υ ≤ F.S.N j := by
    have h1 := w656546 F j (F.S.r - j) (by omega)
    rw [show (j : ℕ) + (F.S.r - j) = F.S.r by omega] at h1
    have h2 := F.w185369
    rw [← hr] at h2
    rw [mul_comm]
    exact le_trans h2 h1
  have hw := (h₁ E w371426 0 (F.S.N j) F.S.w245590 (w873665 F j) (fun ω => F.X.U ω j) w969483 w679236).1
  have hc : E.w947723 (w873665 F j) (fun ω => F.X.U ω j) = F.X.X' j := by
    funext ω
    rw [w536614 F j ω]
    rfl
  rw [hc] at hw
  have w000881 : (fun o => E.w.w623945 1 (F.X.X' j) o ≠
        1 * E.w.w623945 1 (fun ω => F.X.U ω j) o + w136914 (E.w.v072991 1) (w873665 F j o)) =
      (fun o => E.w.w623945 1 (F.X.X' j) o ≠ E.w.w623945 1 (w873665 F j) o + E.w.w623945 1 (fun ω => F.X.U ω j) o) := by
    funext o
    rw [one_mul, add_comm]
  have hpr : v780494 (fun o => E.w.w623945 1 (F.X.X' j) o ≠
      1 * E.w.w623945 1 (fun ω => F.X.U ω j) o + w136914 (E.w.v072991 1) (w873665 F j o)) ≤ E.sc.τ / 8 := by
    rw [w000881]
    linarith [E.sc.w282656]
  exact w920300.v476373.w851863 E.ℛ hc1 w577631 F.w243707 w223311 hXZ hX' hH w994966 hs 1 (Or.inl rfl)
    (w136914 (E.w.v072991 1)) hpr

end w920300.w541013.w262893.w540824

end
