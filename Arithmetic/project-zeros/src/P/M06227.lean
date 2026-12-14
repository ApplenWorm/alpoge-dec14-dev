module

public import P.M49084
public import P.M75290
public import P.M42036
public import P.M28371
public import P.M10674
public import P.M74183
public import P.M67268

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w096571
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : w541013 L}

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

theorem w460097 (F : E.w168529) (j : Fin F.S.r) : w369767 (w873665 F j) ∧ H (w873665 F j) ≤ E.sc.T ^ 2 := by
  have w129980 : w369767 (w873665 F j) := by
    let g : ((i : Fin F.S.r) → w778835 E.w.D (F.S.N i) × w778835 E.w.D F.S.w245590) →+ w778835 E.w.D (F.S.N j) :=
      (AddMonoidHom.fst _ _).comp
        (Pi.evalAddMonoidHom (fun i : Fin F.S.r => w778835 E.w.D (F.S.N i) × w778835 E.w.D F.S.w245590) j)
    have hg : Function.Surjective g := fun y =>
      ⟨Pi.single (M := fun i : Fin F.S.r => w778835 E.w.D (F.S.N i) × w778835 E.w.D F.S.w245590) j (y, 0), by
        show (Pi.single (M := fun i : Fin F.S.r => w778835 E.w.D (F.S.N i) × w778835 E.w.D F.S.w245590) j (y, 0) j).1 = y
        rw [Pi.single_eq_same]⟩
    exact w369767.comp (w115818 F) (w904530 g hg)
  refine ⟨w129980, ?_⟩
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w223311 : w668408 E.w E.sc F.m' (F.S.N j) := F.adm j (by have h1 := j.isLt; have h2 := F.r_eq; omega)
  rw [w369767.H w129980]
  have hcard : Real.log (Fintype.card (w778835 E.w.D (F.S.N j))) =
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
    have : (Fintype.card (w778835 E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      simp [w778835, Fintype.card_pi, ZMod.card]
    rw [this, Real.log_pow]
  rw [hcard]
  exact w223311.2.trans (le_self_pow₀ w857782 (by norm_num))

end w920300.w541013.w262893.w096571

namespace w920300.w541013.w262893.w599604
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v739766 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    -(E.g.β * (E.Z ^ k)⁻¹) ≤ (E.A : ℝ) * w530770 F.B (w539138 F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := w920300.w541013.w200861.w837589.w880173 (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have w636585 : E.v364617 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.w229224 := (le_max_right _ _).trans hE.1
  have w512847 := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) w512847
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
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
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hcR
  have w577631 : w920300.w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨F.w988617.1, F.w988617.2.1, E.g, E.w654594, E.w989337, F.w988617.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ w530770 F.B (w851296 E.w.W (w262893.w873665 F j)) := fun j =>
    w920300.v476373.w817524 E.ℛ hc1 w577631 F.w988617.2.2.2.2 w966046 (w096571.w460097 F j).1.1
      (w096571.w460097 F j).2
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E w636585
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have w220495 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * w530770 F.B (w851296 E.w.W (w262893.w873665 F j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.w364546 j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0
      (by linarith : (0 : ℝ) ≤ w530770 F.B (w851296 E.w.W (w262893.w873665 F j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have w042049 := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  have hsum : -(E.g.β * (E.Z ^ k)⁻¹) ≤ w530770 F.B (w262893.w536291 F) := by
    unfold w920300.w541013.w262893.w536291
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
  have w671926 : (E.A : ℝ) ≠ 0 := by exact_mod_cast w099925 E
  rw [w539138]
  simp only [w357961.w903466.w659468, NNReal.coe_inv]
  rw [← mul_assoc, mul_inv_cancel₀ w671926, one_mul]
  exact hsum

end w920300.w541013.w262893.w599604

end
