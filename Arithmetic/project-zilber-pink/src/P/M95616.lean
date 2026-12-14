module
public import P.M97227
public import P.M30483
public import P.M19182
public import P.M90820
public import P.M89008
public import P.M60858

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w131175
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w006116 {d : ℕ} {P n c cF : ℕ} {Y β T τ w465045 Q : ℝ} (hP2 : 2 ≤ P) (w768970 : (P : ℝ) ≤ Y)
    (hc : 1 ≤ c) (hcF : 1 ≤ cF) (w533739 : 100 ≤ w465045) (hT : T = w465045 ^ 30) (hβ : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ)
    (hQ : Y ^ n * (β * T) ^ (cF : ℝ) ≤ Q) (w463900 : (d : ℝ) * Real.log Q ≤ w465045) :
    (d : ℝ) * ((P : ℝ) ^ n) / Q ≤ τ / 4 ∧ (P : ℝ) ^ n ≤ Q := by
  have w879478 : 100 * w465045 ≤ T := by
    rw [hT]
    have h1 : (1 : ℝ) ≤ w465045 := by linarith
    have : w465045 ^ 2 ≤ w465045 ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have w857782 : (1 : ℝ) ≤ T := by nlinarith
  have w874779 : T ≤ β := by
    have : T ^ 1 ≤ T ^ c := pow_le_pow_right₀ w857782 hc
    simpa using this.trans hβ
  have w814361 : 0 < β := by linarith
  have w813904 : 1 ≤ β * T := by nlinarith
  have hrp : β * T ≤ (β * T) ^ (cF : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le w813904 (show (1 : ℝ) ≤ cF by exact_mod_cast hcF)
    simpa using this
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have w195795 : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ P))
  have w515559 : (P : ℝ) ^ n ≤ Y ^ n := pow_le_pow_left₀ hP0 w768970 n
  have w146387 : (P : ℝ) ^ n * (β * T) ≤ Q := by
    have h0 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
    calc (P : ℝ) ^ n * (β * T) ≤ Y ^ n * (β * T) ^ (cF : ℝ) :=
          mul_le_mul w515559 hrp (by linarith) (by linarith)
      _ ≤ Q := hQ
  have w869645 : β * T ≤ Q := by nlinarith
  have w332728 : 0 < Q := by linarith
  have w119461 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le w332728]
    have := Real.exp_one_lt_d9
    nlinarith
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd : (d : ℝ) ≤ w465045 := by nlinarith
  refine ⟨?_, by nlinarith⟩
  rw [div_le_iff₀ w332728]
  have w607208 : 1 ≤ τ * β := by
    have := mul_le_mul_of_nonneg_right hτ w814361.le
    rwa [inv_mul_cancel₀ w814361.ne'] at this
  have w551961 : 0 < τ := by
    by_contra h
    push_neg at h
    nlinarith
  have w912229 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
  calc (d : ℝ) * (P : ℝ) ^ n ≤ w465045 * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right hd w912229
    _ ≤ (T / 4) * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right (by linarith) w912229
    _ ≤ (τ * β) * ((T / 4) * (P : ℝ) ^ n) := le_mul_of_one_le_left (mul_nonneg (by linarith) w912229) w607208
    _ = τ / 4 * ((P : ℝ) ^ n * (β * T)) := by ring
    _ ≤ τ / 4 * Q := mul_le_mul_of_nonneg_left w146387 (by linarith)

theorem w832928 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478)
      (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → w131897 → w778835 w.D ω),
      w896872 K w340002 a Λ X pos ω W →
    ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w356504 P sc.n (sc.τ / 4) E (fun γ => w.w623945 1 (X γ)) ∧ Indep (fun t i => E i t) (fun o α => W α o) := by
  refine ⟨1, fun c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X pos ω _ W hG P hP => ?_⟩
  classical
  have hSp : P ∈ w.w467740 := K.w654594.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  obtain ⟨w597482, w143865, w107729, w517172, -⟩ := K.w953151
  have hb : ∀ γ, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / w340002 γ ≤ sc.τ / 4 ∧
      (P : ℕ) ^ sc.n ≤ w340002 γ := by
    intro γ
    obtain ⟨-, hS, w463900⟩ := hG.w033691.2 γ
    rw [w143865, w107729, w517172] at hS
    have w080981 := w006116 (d := Fintype.card w.D) (P := (P : ℕ)) (n := sc.n) (c := c) (cF := cF)
      (Y := sc.Y) (β := g.β) (T := sc.T) (τ := sc.τ) (w465045 := w465045) (Q := (w340002 γ : ℝ)) P.prop.two_le
      (sc.w694196 P hP).2 hc (hc.trans hcF) K.w509209 K.T_eq K.w654594.1.2.2.2.1 K.w654594.1.1.2 hS w463900
    refine ⟨by push_cast; exact w080981.1, ?_⟩
    exact_mod_cast w080981.2
  haveI hm0 : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n with hm
  have w300802 : Indep (fun o γ => X γ o) (fun o α => W α o) := w115140.w882778 hG.w650407
  have w791558 : Loc (fun o α => W α o) := hG.w650407.1.comp Prod.snd
  obtain ⟨F, w398590, w133356, w418712, hpr⟩ := w689256 (σ := ν) (m := m) (fun _ => w.v072991 1)
    (q := w340002) (X := X) hG.w297900 w791558 w300802 (fun γ => (hb γ).2)
  let e2 : ((γ : ν) → w778835 w.D m × (w.D → Fin (w340002 γ / m))) ≃
      (ν → w778835 w.D m) × ((γ : ν) → (w.D → Fin (w340002 γ / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w392273 := w357961.w080701.w063112.w523873 w133356 e2
  have hF : w369767 fun o (u : ν) => F u o :=
    w357961.w080701.w063112.w812984 (E' := fun o (u : ν) => w398590 u o) w392273
  let w528699 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.w834790 P hSp sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hbij : Function.Bijective (w099053 (w.v072991 1) w528699) := w.w448164 hSp sc.n
  refine ⟨fun i o => w099053 (w.v072991 1) w528699 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert w323099 (w.v072991 1) w528699 hbij hF
  · have hrd : ∀ a, w.w293067 P sc.n a = w.w834790 P hSp sc.n a := fun a => by rw [w178017.w293067, dif_pos hSp]; rfl
    have hg : ∀ a : 𝓞 L, w.w293067 P sc.n (τ' • a) = w528699 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, w136914 (w.v072991 1) (X α o) =
        w136914 (w.v072991 1) (F α o) + (m : ℤ) • ∑ j, ((w398590 α o j : ℕ) : ℤ) • w.v072991 1 j →
        w099053 (w.v072991 1) w528699 (F α o) τ' = w.w293067 P sc.n (τ' • w.w623945 1 (X α) o) := by
      intro o ho
      rw [hg, w178017.w623945, ho, map_add, map_zsmul, w108667]
      simp only [w099053, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc v780494 (fun o => w099053 (w.v072991 1) w528699 (F α o) τ' ≠ w.w293067 P sc.n (τ' • w.w623945 1 (X α) o))
        ≤ v780494 (fun o => w136914 (w.v072991 1) (X α o) ≠
            w136914 (w.v072991 1) (F α o) + (m : ℤ) • ∑ j, ((w398590 α o j : ℕ) : ℤ) • w.v072991 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / w340002 α := hpr α
      _ ≤ sc.τ / 4 := (hb α).1
  · refine Indep.mono w418712 (fun o o' h => ?_) (w357961.w080701.w063112.w656511 _)
    have hF' : (fun α => F α o) = fun α => F α o' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end w883580.Field.v690086.w993584.w198344.w131175
