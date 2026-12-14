module

public import P.M83083
public import P.M69489
public import P.M42036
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
namespace w920300.w541013.w595988.w986353
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w750220 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    F.B.v463997 = 0 ∧ w225675 F.B ≤ E.Z ∧ (w851296 E.w.W F.X.V).v463997 = 0 ∧ w225675 (w851296 E.w.W F.X.V) ≤ E.Z ^ 3 ∧
      dist (E.S.v885041 F.w391006) v887503.o ≤ E.g.β * E.Z ^ 6 ∧ -(E.sc.e * E.sc.T ^ 2) ≤ w530770 F.B (w851296 E.w.W F.X.V) := by
  obtain ⟨c₀, hc₀⟩ := w776504 (L := L)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have w636585 : E.v364617 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.w229224 := (le_max_right _ _).trans hE.1
  have w512847 := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) w512847
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ w081952 (le_max_right c₀ 3)).trans hE.2.1
  have w814361 : 0 < E.g.β := E.g.w751549
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have w977415 : ∀ n : ℕ, √(E.Z ^ (2 * n)) = E.Z ^ n := fun n => by
    rw [pow_mul', Real.sqrt_sq (pow_nonneg w019127.le n)]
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
  have hmem : (F.B, F.B) ∈ w156205 E.ℛ E.g :=
    ⟨F.m, F.S.N 0, inferInstance, _, _, F.X.X 0, F.w988617.1, F.w988617.2.1, F.w988617.2.2.2.1,
      F.w988617.2.2.2.1, F.w988617.2.2.2.2, w966046, rfl⟩
  have w536209 : F.B.v463997 = 0 := (E.indep.size _ _ hmem).1.1
  have w109975 : w225675 F.B ≤ E.Z :=
    sq_le (w603083 _) w019127.le (hc₀ E w636585 F.m (F.S.N 0) (E.w740982 F.v) (F.X.X 0) F.w988617 w966046)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.w982104
  have w758293 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have w985095 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos w019127
  have w612988 : 0 ≤ Real.log E.Z := Real.log_nonneg w081952
  have w788802 : (F.S.w211167 : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.w211167 ≤ F.S.N 0 := by
      rw [v349236.w785909.w923560.w410180]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
    have h2 : F.S.N 0 ≤ E.top :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
    exact_mod_cast h1.trans h2
  have w591990 : (Fintype.card E.w.D : ℝ) * Real.log F.S.w211167 ≤ E.Z ^ 6 := by
    have w160186 : (0 : ℝ) < F.S.w211167 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [w541013.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.w211167 ≤ Real.log (E.top : ℝ) := Real.log_le_log w160186 w788802
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have w464893 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.w211167
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil w758293 (mul_nonneg hD0 w464893) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left w985095 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ w081952 (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have w108657 : (w851296 E.w.W F.X.V).v463997 = 0 := (E.w.W.w292090 (w437213 hV.1)).1
  have hVn : w225675 (w851296 E.w.W F.X.V) ≤ E.Z ^ 3 := by
    have h : w225675 (w851296 E.w.W F.X.V) ≤ √(E.Z ^ (2 * 3)) := w883580.Field.v690086.w527593.w612433 E.w hV id w591990
    rwa [w977415] at h
  have w733793 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 2 ^ Fintype.card E.w.D := Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast le_trans (by norm_num) E.w982104) _
    have h3 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h3.trans (h2.trans E.pow_le)
  have w976304 : (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z ^ (2 * 2) := by
    have w225238 : (1 : ℝ) ≤ F.S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have w747623 : (1 : ℝ) ≤ (E.Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have w576908 : (F.S.Ω : ℝ) ≤ 2 * Real.exp (E.Z ^ 2) := le_trans (le_mul_of_one_le_right (by linarith) w747623) F.w535265
    have w463900 : Real.log F.S.Ω ≤ E.Z ^ 2 + 1 := by
      have h := Real.log_le_log (by linarith) w576908
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have w308160 : 0 ≤ Real.log F.S.Ω := Real.log_nonneg w225238
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z * (E.Z ^ 2 + 1) :=
          mul_le_mul w733793 w463900 w308160 w019127.le
      _ ≤ E.Z ^ (2 * 2) := by
          have h3 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ w081952 (by norm_num)
          have e : E.Z ^ (2 * 2) = E.Z * E.Z ^ 3 := by ring
          have e2 : E.Z * (E.Z ^ 2 + 1) = E.Z ^ 3 + E.Z := by ring
          rw [e, e2]
          nlinarith [mul_le_mul_of_nonneg_right w512847 (pow_nonneg w019127.le 3)]
  have w707145 : ∀ j, w225675 (w851296 E.w.W (E.v163401 (j + 1) F.X.w110366)) ≤ E.Z ^ 2 := fun j => by
    have h : w225675 (w851296 E.w.W (E.v163401 (j + 1) F.X.w110366)) ≤ √(E.Z ^ (2 * 2)) :=
      w883580.Field.v690086.w527593.w612433 E.w w911548
        (fun x => w909024 (E.w.v072991 1) (E.P ^ (j + 1)) (w136914 (E.w.v072991 1) x)) w976304
    rwa [w977415] at h
  have w732630 : 0 ≤ F.σ 0 := by
    have h := F.w208730 (Nat.zero_le F.r)
    rw [F.w871329 F.r le_rfl] at h
    exact h
  have hPi : w225675 (E.v911147 F.σ F.r F.X.w110366) ≤ F.σ 0 * E.Z ^ 2 := by
    unfold w541013.v911147
    refine (w883580.Field.v690086.w993584.w961043.w870740 _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.w871329 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, w225675 ((F.σ j - F.σ (j + 1)).toNNReal • w851296 E.w.W (E.v163401 (j + 1) F.X.w110366))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * E.Z ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.w208730 (Nat.le_succ j))
          rw [w903466.w889675, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (w707145 j) hdj
      _ = F.σ 0 * E.Z ^ 2 := by rw [← Finset.sum_mul, hsum]
  have w584364 : w225675 F.w391006 ≤ E.g.β * E.Z ^ 6 := by
    have h1 : w225675 F.w391006 ≤ w225675 (E.v911147 F.σ F.r F.X.w110366) + w225675 ((F.σ 0).toNNReal • w851296 E.w.W F.X.V) :=
      w357961.w080701.w565168.w342624 (E.v911147 F.σ F.r F.X.w110366) ((F.σ 0).toNNReal • w851296 E.w.W F.X.V)
    rw [w903466.w889675, Real.coe_toNNReal _ w732630] at h1
    have w319248 := F.w364546 0
    have w344251 : E.Z ^ 2 ≤ E.Z ^ 3 := pow_le_pow_right₀ w081952 (by norm_num)
    have h2 : F.σ 0 * E.Z ^ 2 + F.σ 0 * E.Z ^ 3 ≤ 2 * (E.g.β * E.Z) * E.Z ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left w344251 w732630, mul_le_mul_of_nonneg_right w319248 (pow_nonneg w019127.le 3)]
    have h3 : 2 * (E.g.β * E.Z) * E.Z ^ 3 ≤ E.g.β * E.Z ^ 6 := by
      have e : 2 * (E.g.β * E.Z) * E.Z ^ 3 = E.g.β * (2 * E.Z ^ 4) := by ring
      have w727708 : E.Z ^ 6 = E.Z ^ 4 * E.Z ^ 2 := by ring
      rw [e, w727708]
      apply mul_le_mul_of_nonneg_left _ w814361.le
      nlinarith [pow_pos w019127 4]
    linarith [mul_le_mul_of_nonneg_left hVn w732630]
  have hno : dist (E.S.v485645.v885041 F.w391006) v887503.o ≤ w225675 F.w391006 := by
    have h1 := (E.S.v485645.w453492 F.w391006 0).1
    rw [E.S.v485645.w016002] at h1
    exact h1.trans (w560912.w473092 E.S.v485645.w136977 _ _)
  have w836239 : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg w019127.le 3) hZT 2
  have w760078 : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    linarith
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hcR
  have w577631 : w920300.w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨F.w988617.1, F.w988617.2.1, E.g, E.w654594, E.w989337, F.w988617.2.2.2.1⟩
  have hip : -(E.sc.e * E.sc.T ^ 2) ≤ w530770 F.B (w851296 E.w.W F.X.V) :=
    w920300.v476373.w817524 E.ℛ hc1 w577631 F.w988617.2.2.2.2 w966046 hV.1 w760078
  exact ⟨w536209, w109975, w108657, hVn, hno.trans w584364, hip⟩

end w920300.w541013.w595988.w986353

end
