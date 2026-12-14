module

public import P.M37836
public import P.M27115
public import P.M17198
public import P.M91504
public import P.M81169

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w202097.w567058
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w456043 {E : w541013 L} (F : E.w168529) : ∀ k ≤ F.S.r, F.S.N k ≤ F.S.N 0 := by
  have hP0 : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    refine le_trans ?_ (ih (by omega))
    rw [v349236.w785909.w923560.w747782 F.S k (by omega)]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hP0 (Nat.pow_pos hP0))

theorem w571668 (E : w541013 L) (F : E.w168529) (k : ℕ) (hk : k ≤ F.S.r) :
    Real.log (Fintype.card (w778835 E.w.D (F.S.N k))) ≤ E.Z ^ 8 := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have w513159 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have w053036 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have w365757 : F.S.N k ≤ E.top :=
    (w456043 F k hk).trans ((Nat.le_mul_of_pos_right _ w053036).trans F.top_le)
  have w595136 : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (F.S.N k))
  have hcard : (Fintype.card (w778835 E.w.D (F.S.N k)) : ℝ) = (F.S.N k : ℝ) ^ Fintype.card E.w.D := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  rw [hcard, Real.log_pow]
  have w587115 : Real.log (F.S.N k) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
    rw [← Real.log_pow]
    apply Real.log_le_log w595136
    calc (F.S.N k : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast w365757
      _ = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [w541013.top]
  have w164131 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) w513159).trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have w569273 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have w810743 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ w081952 (by norm_num)
  have w596267 : 2 * E.Z ^ 6 ≤ E.Z ^ 8 := by
    have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.w472339]
    have w911673 : 0 ≤ E.Z ^ 6 := by positivity
    have : E.Z ^ 8 = E.Z ^ 6 * E.Z ^ 2 := by ring
    rw [this]
    nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k)
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P) := by gcongr
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by gcongr
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 8 := by linarith

theorem w008119 (hH : v690086.w416668 L) : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    ∀ j < F.S.r, v721114 E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := w202097.flat (L := L) hH
  obtain ⟨c₂, h₂⟩ := w541013.w033484 (L := L) 8
  refine ⟨max c₁ c₂, fun E hE F j hj => ?_⟩
  obtain ⟨𝒦, w209780, hR, -⟩ := h₁ E (hE.mono (le_max_left _ _)) F
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w449104 : (F.S.r : ℝ) ≤ E.Z ^ 8 := by
    have : (F.S.r : ℝ) ≤ E.Z := by
      rw [F.r_eq]
      exact le_trans (by exact_mod_cast F.r_le) F.w713121
    exact this.trans (le_self_pow₀ w081952 (by norm_num))
  have hu := F.X.w536483 F.S.r le_rfl
  have w763245 : w369767 fun ω (i : Fin F.S.r) => F.X.X' i ω := w063112.w812984 hu
  have hUV := w063112.w949131 hu
  have hU : w369767 fun ω => F.X.U ω := w063112.w949131 hUV
  have hidx : ∀ i : Fin (F.S.r - (j + 1)), (i : ℕ) + (j + 1) < F.S.r := fun i => by
    have := i.isLt
    omega
  have w038255 : ∀ k : Fin F.S.r, (E.A)⁻¹ * (F.σ k).toNNReal ≤ 1 := by
    intro k
    have hσ : (F.σ k).toNNReal ≤ E.A := Real.toNNReal_le_toNNReal (F.w364546 k)
    rcases eq_or_ne E.A 0 with h0 | h0
    · simp [h0]
    · calc (E.A)⁻¹ * (F.σ k).toNNReal ≤ (E.A)⁻¹ * E.A := by gcongr
        _ = 1 := inv_mul_cancel₀ h0
  have ht := h₂ E (hE.mono (le_max_right _ _)) (ν := Fin (F.S.r - (j + 1))) (μ := Fin F.S.r) F.m'
    (fun i => F.e ((i : ℕ) + (j + 1))) (fun _ => F.S.w245590)
    (fun i ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)
    (fun k => w778835 E.w.D (F.S.N k)) (fun k ω => F.X.X' k ω)
    (fun _ => 1) (fun k => (E.A)⁻¹ * (F.σ k).toNNReal)
    (by rw [Fintype.card_fin]; exact le_trans (by exact_mod_cast Nat.sub_le _ _) w449104)
    (by rw [Fintype.card_fin]; exact w449104)
    (fun i => ⟨le_trans F.w562341 F.w206267, F.w881334, F.w713121, w346616.w205903.w608962 F _, F.w243707⟩)
    (fun i => ((w834876 (E := fun (i : Fin F.S.r) ω => F.X.U ω i)).1 hU).1 ⟨_, hidx i⟩)
    (fun k => ((w834876 (E := fun (i : Fin F.S.r) ω => F.X.X' i ω)).1 w763245).1 k)
    (fun k => w571668 E F k k.isLt.le) (fun _ => le_rfl) w038255
  have heq : wt F j = (w381257 Finset.univ fun i : Fin (F.S.r - (j + 1)) =>
        (1 : ℝ≥0) • E.ℛ.w293067 (F.e ((i : ℕ) + (j + 1))) F.S.w245590 (fun ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)) ⊞₂
      w381257 Finset.univ fun k : Fin F.S.r => ((E.A)⁻¹ * (F.σ k).toNNReal) • w851296 E.w.W (F.X.X' k) := by
    unfold wt w344057
    congr 1
    · rw [w368836.w593050 w209780 (fun i hi => hR _ (by omega))]
      refine w368836.w660159 (fun i _ => ?_)
      rw [one_smul, w603824, dif_pos (hidx i)]
    · rw [w168529.w653813, w368836.w024786]
      refine w368836.w660159 (fun k _ => ?_)
      rw [smul_smul]
  rw [heq]
  exact ht.1

end w920300.w541013.w262893.w202097.w567058

end
