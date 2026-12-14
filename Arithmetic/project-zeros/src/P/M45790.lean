module
public import P.M13559
public import P.M24480
public import P.M42036
public import P.M10674
public import P.M28661
public import P.M67268
public import P.M74183

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928397.w907917
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w780319

theorem w484152 {a s x ε : ℝ} (ha0 : 0 ≤ a) (w994966 : a ≤ s) (hx : -ε ≤ x) (hε : 0 ≤ ε) :
    -(s * ε) ≤ a * x := by
  nlinarith [mul_le_mul_of_nonneg_left hx ha0, mul_le_mul_of_nonneg_right w994966 hε]

theorem w017927 (S : v349236.w785909.w923560) (j : ℕ) : S.N j ≤ S.N 0 := by
  unfold v349236.w785909.w923560.N
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne S.P))
  have := Nat.mul_le_mul_right (S.υ + 1) (Nat.sub_le S.r j)
  simp only [Nat.sub_zero]
  omega

theorem w925745 (E : w541013 L) {q : ℕ} (w190203 : 0 < q) (hq : q ≤ E.top) :
    (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 6 := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.w982104
  have w758293 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have w985095 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos w019127
  have w612988 : 0 ≤ Real.log E.Z := Real.log_nonneg w081952
  have w363424 : (0 : ℝ) < q := by exact_mod_cast w190203
  have hqt : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast hq
  have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
    rw [w541013.top, Nat.cast_pow, Real.log_pow]
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl : Real.log q ≤ Real.log (E.top : ℝ) := Real.log_le_log w363424 hqt
  have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have w464893 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z := mul_le_mul hceil w758293 (mul_nonneg hD0 w464893) (by positivity)
    _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left w985095 (by positivity)
    _ ≤ E.Z ^ 6 := by
        have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ w081952 (by norm_num)
        have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
        rw [e]; linarith

theorem w319290 {r β Z T e : ℝ} (k : ℕ) (hβ : 0 < β) (w512847 : 1 ≤ Z) (hr : r ≤ Z) (hT : 100 ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ (k + 8) ≤ 1) (hZT : Z ^ (k + 8) ≤ T) :
    (r + 1) * (β * Z * (e * T ^ 2)) ≤ β * (Z ^ k)⁻¹ := by
  have w019127 : 0 < Z := by linarith
  have w404670 : 0 < T := by linarith
  have w806963 : 0 < Z ^ k := pow_pos w019127 k
  have hZ2 : Z ^ (k + 2) ≤ T := le_trans (pow_le_pow_right₀ w512847 (by omega)) hZT
  have w213196 : e * T ^ 3 * 100 ≤ 1 := by
    have h1 : T ^ 3 * 100 ≤ T ^ (k + 8) := by
      calc T ^ 3 * 100 ≤ T ^ 3 * T := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = T ^ 4 := by ring
        _ ≤ T ^ (k + 8) := pow_le_pow_right₀ (by linarith) (by omega)
    calc e * T ^ 3 * 100 = e * (T ^ 3 * 100) := by ring
      _ ≤ e * T ^ (k + 8) := mul_le_mul_of_nonneg_left h1 he0
      _ ≤ 1 := he
  have w137697 : (r + 1) * (Z * (e * T ^ 2)) * Z ^ k ≤ 1 := by
    have hr1 : r + 1 ≤ 2 * Z := by linarith
    have hA : 0 ≤ Z * (e * T ^ 2) * Z ^ k := by positivity
    calc (r + 1) * (Z * (e * T ^ 2)) * Z ^ k = (r + 1) * (Z * (e * T ^ 2) * Z ^ k) := by ring
      _ ≤ 2 * Z * (Z * (e * T ^ 2) * Z ^ k) := mul_le_mul_of_nonneg_right hr1 hA
      _ = 2 * Z ^ (k + 2) * (e * T ^ 2) := by ring
      _ ≤ 2 * T * (e * T ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = 2 * (e * T ^ 3) := by ring
      _ ≤ 1 := by linarith
  have e1 : (r + 1) * (β * Z * (e * T ^ 2)) = β * ((r + 1) * (Z * (e * T ^ 2))) := by ring
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  have e2 : (r + 1) * (Z * (e * T ^ 2)) = (r + 1) * (Z * (e * T ^ 2)) * Z ^ k * (Z ^ k)⁻¹ := by
    rw [mul_assoc _ (Z ^ k), mul_inv_cancel₀ w806963.ne', mul_one]
  rw [e2]
  exact mul_le_of_le_one_left (inv_nonneg.2 w806963.le) w137697

end w780319

theorem w964603 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      ∀ {m : ℕ} (C : w131897 → Fin m), w369767 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      w704569 C (fun ω => (F.X.V ω, F.X.A ω)) →
      w704569 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ w530770 F.B (w883766 F C) := by
  intro k
  refine ⟨0, k + 8, ?_⟩
  intro E hE F _ m C hU hC _
  have w512847 := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have hcR : k + 8 ≤ E.w229224 := hE.1
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have w879478 : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith
  have w404670 : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ E.sc.e := E.sc.w126749.le
  have w814361 : 0 < E.g.β := E.g.w751549
  have w251178 : E.sc.e * E.sc.T ^ (k + 8) ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
      E.w654594.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hcR))
    calc E.sc.e * E.sc.T ^ (k + 8) ≤ (E.sc.T ^ (k + 8))⁻¹ * E.sc.T ^ (k + 8) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have w105354 : E.Z ^ 4 ≤ E.sc.T := le_trans (pow_le_pow_right₀ w081952 (by omega)) hZT
  have w596267 : E.Z ^ 8 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 8 = (E.Z ^ 4) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) w105354 2
  have w493296 : E.Z ^ 6 ≤ E.Z ^ 8 := pow_le_pow_right₀ w081952 (by norm_num)
  have w449104 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.w713121
  have w008460 : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
  have w838458 : F.S.N 0 ≤ E.top :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
  have w966046 : w369767 (F.X.X 0) := by
    have h := F.X.w536483 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → w778835 E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → w778835 E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → w778835 E.w.D F.S.w245590) →+
        w778835 E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => w778835 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => w778835 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => w778835 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact w369767.comp h (w904530 g hg)
  obtain ⟨w878389, w792005, -⟩ := w250976.mp hU
  have w683326 : ∀ j : Fin F.S.r, w369767 (F.X.H j) := fun j => (w834876.mp w878389).1 j
  have w566250 : ∀ j : Fin F.S.r, H (F.X.H j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(w683326 j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have w055025 : F.S.w997774 j ≤ E.top := by
      have h1 : F.S.w997774 j ≤ F.S.N j := by
        rw [v349236.w785909.w923560.w287948]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans ((w780319.w017927 F.S j).trans w838458)
    have := w780319.w925745 E (Nat.pos_of_ne_zero (NeZero.ne _)) w055025
    linarith
  have w320070 : w369767 (fun ω => (F.X.V ω, F.X.A ω)) := by
    let f : w778835 E.w.D F.S.Ω × w778835 E.w.D F.S.w211167 × ((j : Fin F.S.r) → w778835 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → w778835 E.w.D F.S.w245590) →+ w778835 E.w.D F.S.w211167 × ((j : Fin F.S.r) → w778835 E.w.D (F.S.N (j + 1))) :=
      ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)).comp (AddMonoidHom.snd _ _)
    have hf : Function.Surjective f := by
      rintro ⟨v, a⟩
      exact ⟨(0, v, a, 0), rfl⟩
    exact w369767.comp F.X.w405995 (w904530 f hf)
  have w718842 : H (fun ω => (F.X.V ω, F.X.A ω)) ≤ E.sc.T ^ 2 := by
    have w788802 : F.S.w211167 ≤ E.top := by
      have h1 : F.S.w211167 ≤ F.S.N 0 := by
        rw [v349236.w785909.w923560.w410180]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans w838458
    have hcard : Fintype.card (w778835 E.w.D F.S.w211167 × ((j : Fin F.S.r) → w778835 E.w.D (F.S.N (j + 1)))) ≤
        E.top ^ Fintype.card E.w.D * (E.top ^ Fintype.card E.w.D) ^ F.S.r := by
      simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
      refine Nat.mul_le_mul (Nat.pow_le_pow_left w788802 _) ((Finset.prod_le_prod' fun j _ =>
        Nat.pow_le_pow_left ((w780319.w017927 F.S _).trans w838458) _).trans (le_of_eq ?_))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [w320070.H]
    have hpos : (0 : ℝ) < Fintype.card (w778835 E.w.D F.S.w211167 × ((j : Fin F.S.r) → w778835 E.w.D (F.S.N (j + 1)))) := by
      exact_mod_cast Fintype.card_pos
    have w326185 := w780319.w925745 E w008460 le_rfl
    have w341318 : (1 : ℝ) ≤ E.top := by exact_mod_cast w008460
    have hlt : 0 ≤ Real.log (E.top : ℝ) := Real.log_nonneg w341318
    refine (Real.log_le_log hpos (Nat.cast_le.mpr hcard)).trans ?_
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have h1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ)) ≤ E.Z * E.Z ^ 6 :=
      mul_le_mul w449104 w326185 (mul_nonneg (Nat.cast_nonneg _) hlt) (by linarith)
    have h7 : E.Z ^ 7 * 2 ≤ E.Z ^ 8 := by
      have w734877 : E.Z ^ 8 = E.Z ^ 7 * E.Z := by ring
      rw [w734877]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have w710631 : E.Z ^ 6 ≤ E.Z ^ 7 := pow_le_pow_right₀ w081952 (by norm_num)
    have w586233 : E.Z * E.Z ^ 6 = E.Z ^ 7 := by ring
    nlinarith [w326185, h1, h7, w710631, w596267]
  have w928473 : H C ≤ E.sc.T ^ 2 := (w899499 w320070.1 hC).trans w718842
  have hc1 : 1 ≤ E.w229224 := by omega
  have w577631 : w920300.w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨F.w988617.1, F.w988617.2.1, E.g, E.w654594, E.w989337, F.w988617.2.2.2.1⟩
  have w253321 : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ w530770 F.B (w851296 E.w.W (F.X.H j)) := fun j =>
    w920300.v476373.w817524 E.ℛ hc1 w577631 F.w988617.2.2.2.2 w966046 (w683326 j).1 (w566250 j)
  have w328233 : -(E.sc.e * E.sc.T ^ 2) ≤ w530770 F.B (w851296 E.w.W C) :=
    w920300.v476373.w817524 E.ℛ hc1 w577631 F.w988617.2.2.2.2 w966046 w792005.1 w928473
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have w928440 : F.σ F.r = 0 := F.w871329 F.r le_rfl
  have w732630 : 0 ≤ F.σ 0 := w928440 ▸ F.w208730 (Nat.zero_le F.r)
  have w319248 : F.σ 0 ≤ E.g.β * E.Z := F.w364546 0
  have w220495 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤
      w530770 F.B ((F.σ 0 - F.σ j).toNNReal • w851296 E.w.W (F.X.H j)) := by
    intro j
    have hj : (j : ℕ) ≤ F.r := by have := j.2; have h2 := F.r_eq; omega
    have w115057 : 0 ≤ F.σ j := w928440 ▸ F.w208730 hj
    rw [w357961.w903466.w659468, Real.coe_toNNReal _ (sub_nonneg.mpr (F.w208730 (Nat.zero_le _)))]
    exact w780319.w484152 (sub_nonneg.mpr (F.w208730 (Nat.zero_le _))) (by linarith) (w253321 j) hε0
  have w430839 : -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ w530770 F.B ((F.σ 0).toNNReal • w851296 E.w.W C) := by
    rw [w357961.w903466.w659468, Real.coe_toNNReal _ w732630]
    exact w780319.w484152 w732630 w319248 w328233 hε0
  have hsum : -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤
      w530770 F.B (w381257 Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • w851296 E.w.W (F.X.H j)) := by
    refine le_trans ?_ (w357961.w080701.w667358 F.B Finset.univ _)
    calc -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)))
        = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => w220495 j
  have w046396 := w357961.w903466.w828581 F.B
    (w381257 Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • w851296 E.w.W (F.X.H j))
    ((F.σ 0).toNNReal • w851296 E.w.W C)
  have w482615 := w780319.w319290 k w814361 w081952 w449104 w879478 he0 w251178 hZT
  have w081924 : -(((F.S.r : ℝ) + 1) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤ w530770 F.B (w883766 F C) :=
    le_trans (by linarith) w046396
  linarith

end w920300.w541013.w928397.w907917

end
