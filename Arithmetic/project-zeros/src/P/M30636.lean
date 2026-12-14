module

public import P.M83083
public import P.M55734
public import P.M33990
public import P.M63940
public import P.M38292
public import P.M88122
public import P.M18843
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w595988
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w166756 (E : w541013 L) (F : E.w168529) (o : w131897) :
    E.w.w623945 1 (F.X.X 0) o = 1 * E.w.w623945 1 F.X.w110366 o + (F.S.Ω : 𝓞 L) * w136914 (E.w.v072991 1) (F.X.V o) := by
  have w107972 : ∀ c, (((F.X.X 0 o c).val : ℕ) : ℤ) =
      (F.S.Ω : ℤ) * ((F.X.V o c).val : ℤ) + ((F.X.w110366 o c).val : ℤ) := by
    intro c
    have w911548 : (F.X.w110366 o c).val < F.S.Ω := ZMod.val_lt _
    have hV : (F.X.V o c).val < F.S.w211167 := ZMod.val_lt _
    have hlt : F.S.Ω * (F.X.V o c).val + (F.X.w110366 o c).val < F.S.N 0 := by
      rw [v349236.w785909.w923560.w410180]
      nlinarith
    have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.w110366 o c).val : ℕ) : ZMod (F.S.N 0)) := by
      simp [v349236.w785909.w673210.X, v349236.w785909.w673210.w627666, v349236.w785909.w673210.T,
        v349236.w785909.w524161]
    rw [hX, ZMod.val_natCast_of_lt hlt]
    push_cast
    ring
  show (∑ c, (((F.X.X 0 o c).val : ℕ) : ℤ) • E.w.v072991 1 c) =
    1 * (∑ c, (((F.X.w110366 o c).val : ℕ) : ℤ) • E.w.v072991 1 c) +
      (F.S.Ω : 𝓞 L) * ∑ c, (((F.X.V o c).val : ℕ) : ℤ) • E.w.v072991 1 c
  rw [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [w107972 c]
  simp only [add_smul, mul_smul, zsmul_eq_mul, Int.cast_natCast]
  ring

theorem w172843 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b (F.B ⊞₂ w851296 E.w.W F.X.V) (E.S.v885041 F.w391006) ≤
        E.S.b (F.w017481 ⊞₂ w851296 E.w.W F.X.V) (E.S.v885041 F.w391006) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, k + 5, fun E hE F _ => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos w857782
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have w814361 : 0 < E.g.β := E.g.w751549
  have w023235 : w369767 (v908891 F.X.w110366 F.X.V) := by
    let f : w778835 E.w.D F.S.Ω × w778835 E.w.D F.S.w211167 × ((j : Fin F.S.r) → w778835 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → w778835 E.w.D F.S.w245590) →+ w778835 E.w.D F.S.Ω × w778835 E.w.D F.S.w211167 :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact w369767.comp F.X.w405995 (w904530 f hf)
  have w911548 : w369767 F.X.w110366 := (w250976.mp w023235).1
  have hV : w369767 F.X.V := (w250976.mp w023235).2.1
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
  have w530570 := F.w988617.2.2.2.2
  have w857558 := F.w687428.2.2.2.2
  have w591990 : (Fintype.card E.w.D : ℝ) * Real.log F.S.w211167 ≤ E.sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) w530570.2
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
    rw [v349236.w785909.w923560.w410180]
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have w760078 : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    nlinarith
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hcR
  have w577631 : w920300.w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨F.w988617.1, F.w988617.2.1, E.g, E.w654594, E.w989337, F.w988617.2.2.2.1⟩
  have hpr : v780494 (fun o => E.w.w623945 1 (F.X.X 0) o ≠
      1 * E.w.w623945 1 F.X.w110366 o + (F.S.Ω : 𝓞 L) * w136914 (E.w.v072991 1) (F.X.V o)) ≤ E.sc.τ / 8 := by
    have h0 : (fun o => E.w.w623945 1 (F.X.X 0) o ≠
        1 * E.w.w623945 1 F.X.w110366 o + (F.S.Ω : 𝓞 L) * w136914 (E.w.v072991 1) (F.X.V o)) = fun _ => False :=
      funext fun o => by rw [w166756 E F o]; simp
    rw [h0]
    have hp0 : v780494 (fun _ : w131897 => False) = 0 := by simp [v780494]
    rw [hp0]
    exact div_nonneg E.sc.w282656.le (by norm_num)
  have hd : dist (F.B ⊞₂ w851296 E.w.W F.X.V) (F.w017481 ⊞₂ w851296 E.w.W F.X.V) ≤ E.sc.e * E.sc.T ^ 2 :=
    w920300.v476373.w511651 E.ℛ hc1 w577631 w857558 w530570 w023235 w966046 w760078 1 (Or.inl rfl)
      (fun v => (F.S.Ω : 𝓞 L) * w136914 (E.w.v072991 1) v) hpr
  have hvol : E.S.v485645.w907786 (E.S.v485645.v885041 F.w391006) = 0 := (E.S.v485645.w453492 F.w391006 F.w391006).2.1
  have hlip := (E.S.v485645.w453492 (F.B ⊞₂ w851296 E.w.W F.X.V) (F.w017481 ⊞₂ w851296 E.w.W F.X.V)).2.2.2.2
    (E.S.v485645.v885041 F.w391006) v887503.o hvol E.S.v485645.w464316
  rw [E.S.v485645.w206923, E.S.v485645.w206923, sub_self, sub_zero] at hlip
  have hno : dist (E.S.v485645.v885041 F.w391006) v887503.o ≤ w225675 F.w391006 := by
    have h1 := (E.S.v485645.w453492 F.w391006 0).1
    rw [E.S.v485645.w016002] at h1
    exact h1.trans (w560912.w473092 E.S.v485645.w136977 _ _)
  have w829029 := w560912.w473092 E.S.v485645.w136977 (F.B ⊞₂ w851296 E.w.W F.X.V) (F.w017481 ⊞₂ w851296 E.w.W F.X.V)
  have key : E.S.v485645.b (F.B ⊞₂ w851296 E.w.W F.X.V) (E.S.v485645.v885041 F.w391006) -
      E.S.v485645.b (F.w017481 ⊞₂ w851296 E.w.W F.X.V) (E.S.v485645.v885041 F.w391006) ≤
      dist (F.B ⊞₂ w851296 E.w.W F.X.V) (F.w017481 ⊞₂ w851296 E.w.W F.X.V) * w225675 F.w391006 :=
    (le_abs_self _).trans (hlip.trans (mul_le_mul w829029 hno dist_nonneg (dist_nonneg.trans w829029)))
  have w732630 : 0 ≤ F.σ 0 := by
    have h := F.w208730 (Nat.zero_le F.r)
    rw [F.w871329 F.r le_rfl] at h
    exact h
  have w707145 : ∀ j, w225675 (w851296 E.w.W (E.v163401 (j + 1) F.X.w110366)) ≤ √E.sc.T := fun j =>
    w883580.Field.v690086.w527593.w612433 E.w w911548
      (fun x => w909024 (E.w.v072991 1) (E.P ^ (j + 1)) (w136914 (E.w.v072991 1) x)) w857558.2
  have hPi : w225675 (E.v911147 F.σ F.r F.X.w110366) ≤ F.σ 0 * √E.sc.T := by
    unfold w541013.v911147
    refine (w883580.Field.v690086.w993584.w961043.w870740 _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.w871329 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, w225675 ((F.σ j - F.σ (j + 1)).toNNReal • w851296 E.w.W (E.v163401 (j + 1) F.X.w110366))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * √E.sc.T := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.w208730 (Nat.le_succ j))
          rw [w903466.w889675, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (w707145 j) hdj
      _ = F.σ 0 * √E.sc.T := by rw [← Finset.sum_mul, hsum]
  have hsq : √E.sc.T ≤ E.sc.T := by
    calc √E.sc.T ≤ √(E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq w404670.le
  have w584364 : w225675 F.w391006 ≤ 2 * (E.g.β * E.Z) * E.sc.T := by
    have hVn : w225675 (w851296 E.w.W F.X.V) ≤ √E.sc.T := w883580.Field.v690086.w527593.w612433 E.w hV id w591990
    have h1 : w225675 F.w391006 ≤ w225675 (E.v911147 F.σ F.r F.X.w110366) + w225675 ((F.σ 0).toNNReal • w851296 E.w.W F.X.V) :=
      w357961.w080701.w565168.w342624 (E.v911147 F.σ F.r F.X.w110366) ((F.σ 0).toNNReal • w851296 E.w.W F.X.V)
    rw [w903466.w889675, Real.coe_toNNReal _ w732630] at h1
    have w319248 := F.w364546 0
    have w941848 := Real.sqrt_nonneg E.sc.T
    nlinarith [mul_le_mul_of_nonneg_left hVn w732630, mul_le_mul_of_nonneg_right w319248 w941848,
      mul_le_mul_of_nonneg_left hsq (mul_nonneg w814361.le w019127.le)]
  have he : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
    le_trans E.w654594.1.1.1 (inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 hcR))
  have w251178 : E.sc.e * E.sc.T ^ (k + 5) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_nonneg w404670.le (k + 5))
    rwa [inv_mul_cancel₀ (pow_pos w404670 _).ne'] at h
  have he0 : 0 ≤ E.sc.e := E.sc.w126749.le
  have w361900 : 0 < E.Z ^ k := pow_pos w019127 k
  have w730784 : E.Z ^ k * E.Z ≤ E.sc.T := by
    calc E.Z ^ k * E.Z = E.Z ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ E.Z ^ (k + 5) := pow_le_pow_right₀ w081952 (by omega)
      _ ≤ E.sc.T := hZT
  have w798747 : 2 * E.sc.T ^ 4 ≤ E.sc.T ^ (k + 5) := by
    calc 2 * E.sc.T ^ 4 ≤ E.sc.T * E.sc.T ^ 4 := by nlinarith [pow_pos w404670 4, E.sc.w487912]
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ (k + 5) := pow_le_pow_right₀ w857782 (by omega)
  have w728137 : dist (F.B ⊞₂ w851296 E.w.W F.X.V) (F.w017481 ⊞₂ w851296 E.w.W F.X.V) * w225675 F.w391006 ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    have h1 : dist (F.B ⊞₂ w851296 E.w.W F.X.V) (F.w017481 ⊞₂ w851296 E.w.W F.X.V) * w225675 F.w391006 ≤
        (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) :=
      mul_le_mul hd w584364 (w603083 _) (mul_nonneg he0 (sq_nonneg _))
    have h3 : 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 1 := by
      calc 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 2 * E.sc.T ^ 3 * E.sc.e * E.sc.T :=
            mul_le_mul_of_nonneg_left w730784 (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg w404670.le 3)) he0)
        _ = E.sc.e * (2 * E.sc.T ^ 4) := by ring
        _ ≤ E.sc.e * E.sc.T ^ (k + 5) := mul_le_mul_of_nonneg_left w798747 he0
        _ ≤ 1 := w251178
    have h2 : (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k ≤ E.g.β := by
      calc (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k
          = E.g.β * (2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z)) := by ring
        _ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left h3 w814361.le
        _ = E.g.β := mul_one _
    rw [← div_eq_mul_inv, le_div_iff₀ w361900]
    exact (mul_le_mul_of_nonneg_right h1 w361900.le).trans h2
  show E.S.v485645.b (F.B ⊞₂ w851296 E.w.W F.X.V) (E.S.v485645.v885041 F.w391006) ≤
    E.S.v485645.b (F.w017481 ⊞₂ w851296 E.w.W F.X.V) (E.S.v485645.v885041 F.w391006) + E.g.β * (E.Z ^ k)⁻¹
  linarith [key, w728137]

end w920300.w541013.w595988

end
