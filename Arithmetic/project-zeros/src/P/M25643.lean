module

public import P.M49084
public import P.M20465
public import P.M75290
public import P.M42036
public import P.M28371
public import P.M17198
public import P.M10674
public import P.M74183

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w599604
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w557952 {E : w541013 L} (F : E.w168529) : w369767 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  w369767.v206528 (F.X.w536483 F.S.r le_rfl)

theorem w745494 {E : w541013 L} (F : E.w168529) :
    w369767 fun ω (j : Fin F.S.r) => (w873665 F j ω, F.X.U ω j) := by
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

theorem v585129 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    -(E.Z ^ k)⁻¹ ≤ w530770 (u₀ F) (w539138 F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := w920300.w541013.w200861.w837589.w880173 (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have w636585 : E.v364617 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.w229224 := (le_max_right _ _).trans hE.1
  have hc1 : 1 ≤ E.w229224 := le_trans (by norm_num) hcR
  have hr := F.r_eq
  have w512847 := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) w512847
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.w487912]
  have w814361 : 0 < E.g.β := E.g.w751549
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [w541013.A, Real.coe_toNNReal _ (mul_nonneg w814361.le w019127.le)]
  have w671926 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hm1 : 1 ≤ F.m' := F.w562341.trans F.w206267
  have w577631 : ∀ j, w733139 E.w E.sc E.w229224 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.w881334, E.g, E.w654594, E.w989337, w346616.w205903.w608962 F j⟩
  have w223311 : ∀ i : Fin F.S.r, w668408 E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have hUX' : ∀ i : Fin F.S.r, w369767 (F.X.X' i) := fun i => (w834876.1 (w557952 F)).1 i
  have w129980 : ∀ j : Fin F.S.r, w369767 (w873665 F j) := fun j => w369767.v206528 ((w834876.1 (w745494 F)).1 j)
  have w523757 : ∀ j : Fin F.S.r, H (w873665 F j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(w129980 j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := (w223311 j).2
    have h2 : E.sc.T ≤ E.sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
    linarith
  have he0 : 0 < E.sc.e := E.sc.w126749
  have w190203 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have w286148 : ∀ i j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤
      w530770 (E.ℛ.w293067 (F.e i) (F.S.N i) (F.X.X' i)) (w851296 E.w.W (w873665 F j)) := fun i j =>
    w920300.v476373.w817524 E.ℛ hc1 (w577631 i) (w223311 i) (hUX' i) (w129980 j).1 (w523757 j)
  have w908846 : ∀ j : Fin F.S.r, -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ w530770 (u₀ F) (w851296 E.w.W (w873665 F j)) := by
    intro j
    unfold u₀ w541013.w158919
    rw [w357961.w903466.w044525]
    refine le_trans ?_ (w920300.w541013.v024065.w178441 Finset.univ _ _)
    calc -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) = ∑ _i : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [w357961.w903466.w044525]; exact w286148 i j
  have w094685 : 0 ≤ (F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2) := by positivity
  have w240723 : -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) ≤
      w530770 (u₀ F) (w536291 F) := by
    unfold w536291
    refine le_trans ?_ (w920300.w541013.v024065.w178441 Finset.univ _ _)
    simp only [w357961.w903466.w659468]
    have w220495 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
        ((F.σ j).toNNReal : ℝ) * w530770 (u₀ F) (w851296 E.w.W (w873665 F j)) := by
      intro j
      have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
      have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
        rw [Real.coe_toNNReal']
        exact max_le (F.w364546 j) (by positivity)
      have p1 := mul_le_mul_of_nonneg_left (w908846 j) hs0
      have p2 := mul_le_mul_of_nonneg_right hs1 w094685
      linarith
    calc _ = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => w220495 j
  have w449104 : (F.S.r : ℝ) ≤ E.Z := by
    rw [hr]; exact le_trans (by exact_mod_cast F.r_le) F.w713121
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E w636585
  unfold w539138
  rw [w357961.w903466.w659468, NNReal.coe_inv]
  have h1 := mul_le_mul_of_nonneg_left w240723 (inv_nonneg.mpr w671926.le)
  have w713276 : E.g.β * E.Z ≠ 0 := by positivity
  have e1 : (E.A : ℝ)⁻¹ * -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) =
      -((F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2)) := by
    rw [hA]; field_simp
  have w367731 : (F.S.r : ℝ) ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ (by positivity) w449104 2
  have h2 : (F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ :=
    mul_le_mul w367731 w251178 w190203 (by positivity)
  have e2 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add]; field_simp
  linarith

end w920300.w541013.w262893.w599604

end
