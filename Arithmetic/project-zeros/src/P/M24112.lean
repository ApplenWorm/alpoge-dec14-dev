module

public import P.M20465
public import P.M75290
public import P.M42036
public import P.M28371
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w863731
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w797547 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ w530770 F.B (w262893.w311291 F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := w920300.w541013.w200861.w837589.w880173 (L := L) (k + 2)
  refine ⟨0, max c₀ 3, fun E hE F _ => ?_⟩
  have w636585 : E.v364617 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.w229224 := (le_max_right _ _).trans hE.1
  have w512847 := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) w512847
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ w081952 (le_max_right c₀ 3)).trans hE.2.1
  have w814361 : 0 < E.g.β := E.g.w751549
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
  have hU : ∀ j : Fin F.S.r, w369767 (fun ω => F.X.U ω j) := by
    intro j
    let f : w778835 E.w.D F.S.Ω × w778835 E.w.D F.S.w211167 × ((j : Fin F.S.r) → w778835 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → w778835 E.w.D F.S.w245590) →+ w778835 E.w.D F.S.w245590 :=
      (Pi.evalAddMonoidHom (fun _ : Fin F.S.r => w778835 E.w.D F.S.w245590) j).comp
        ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
    have hf : Function.Surjective f := fun y => ⟨(0, 0, 0, fun _ => y), rfl⟩
    exact w369767.comp F.X.w405995 (w904530 f hf)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.w982104
  have w758293 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have w985095 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos w019127
  have w679236 : (F.S.w245590 : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.w245590 ≤ F.S.N F.r :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.w185369
    have h2 : F.S.N F.r ≤ E.top := by
      rcases (F.side F.r le_rfl).2.2 with h | h
      · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
      · exact h.le
    exact_mod_cast h1.trans h2
  have w430742 : (Fintype.card E.w.D : ℝ) * Real.log F.S.w245590 ≤ E.Z ^ 6 := by
    have w531680 : (0 : ℝ) < F.S.w245590 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [w541013.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.w245590 ≤ Real.log (E.top : ℝ) := Real.log_le_log w531680 w679236
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have w464893 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.w245590
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil w758293 (mul_nonneg hD0 w464893) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left w985095 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ w081952 (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have w836239 : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg w019127.le 3) hZT 2
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hcR
  have w577631 : w920300.w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨F.w988617.1, F.w988617.2.1, E.g, E.w654594, E.w989337, F.w988617.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ w530770 F.B (w851296 E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have w107961 : H (fun ω => F.X.U ω j) ≤ E.sc.T ^ 2 := by
      rw [(hU j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      linarith
    exact w920300.v476373.w817524 E.ℛ hc1 w577631 F.w988617.2.2.2.2 w966046 (hU j).1 w107961
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E w636585
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have w220495 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * w530770 F.B (w851296 E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.w364546 j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ w530770 F.B (w851296 E.w.W (fun ω => F.X.U ω j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have w042049 := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  unfold w920300.w541013.w262893.w311291
  refine le_trans ?_ (w920300.w541013.v024065.w178441 Finset.univ _ F.B)
  simp only [w357961.w903466.w659468]
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.w713121
  have hq : 0 ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ := by positivity
  have e1 : E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z = E.g.β * (E.Z ^ k)⁻¹ := by
    rw [pow_add]
    field_simp
    try ring
  have hqr := mul_le_mul_of_nonneg_left hr hq
  calc -(E.g.β * (E.Z ^ k)⁻¹) ≤ ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
        calc (F.S.r : ℝ) * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹)
            = E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * F.S.r := mul_comm _ _
          _ ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z := hqr
          _ = E.g.β * (E.Z ^ k)⁻¹ := e1
    _ ≤ _ := Finset.sum_le_sum fun j _ => w220495 j

end w920300.w541013.w262893.w863731

end
