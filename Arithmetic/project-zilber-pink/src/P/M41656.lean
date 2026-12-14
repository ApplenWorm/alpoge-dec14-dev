module
public import P.M30483
public import P.M44901
public import P.M71572
public import P.M74610
public import P.M42796
public import P.M25131
public import P.M70171

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w178017

theorem w368128 (w : w178017 L) (sc : w816080) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, w849085 sc.n (a i)) {V : ν → w131897 → 𝓞 L} {x : w.W.M.F}
    (hx : w.w937997 sc a V x) {w056814 : ℝ} (w106705 : 0 ≤ w056814) :
    (w056814.toNNReal • x).v463997 = 0 ∧ w.v090508 (w056814.toNNReal • x) (w056814 * sc.G) (w056814 * sc.G) (w056814 * sc.e) ∧
      sc.ω.w953472 (1 / 10) fun P =>
        ∀ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n), w.w356504 P sc.n sc.τ E V →
          dist (w.v040221 P (w056814.toNNReal • x))
            (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n ((w056814.toNNReal • a) i) (E i)) ≤ w056814 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨w850081, ⟨y, hy, hdy⟩, w892596⟩ := hx
  have hc : ((w056814.toNNReal : ℝ)) = w056814 := Real.coe_toNNReal _ w106705
  refine ⟨?_, ⟨w056814.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [w560912.w064075, w850081, mul_zero]
  · have h := hy.smul w056814.toNNReal
    rwa [hc] at h
  · rw [w903466.v039638, hc]
    exact mul_le_mul_of_nonneg_left hdy w106705
  · unfold v052466.w953472 at w892596 ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) w892596
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP.1
    have hU : w369767 fun o i => E i o := by convert hE.1
    have hm := w883580.w178017.w273869 w.v886128 P h7 ha w056814.toNNReal hU
    have key : dist (w.v040221 P (w056814.toNNReal • x)) (w883580.w178017.v896483 w.v886128 P sc.n (w056814.toNNReal • a) E) ≤ w056814 * sc.e := by
      rw [hm, w178017.w048352]
      refine (w903466.v039638 _ _ _).le.trans ?_
      rw [hc]
      exact mul_le_mul_of_nonneg_left (hQ E hE) w106705
    exact key

theorem w056529 {w : w178017 L} {c : ℕ} (hc : 2 ≤ c) {sc : w816080} {g : w566519} (w080981 : w.w451918 c sc g)
    (hω : w.w231743 sc.ω) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
    {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w356504 P sc.n (sc.τ / 4) E w696289.V := by
  classical
  rcases w696289 with ⟨j, τS, hcard, a, hst, hon, hle, w056814, w285211, w670115, hint, w328243, w514194, X, T₀, T₁, hc₀, hc₁,
    w029736, U, w079495, hU₀, hU₁, hQb, w290250, hN⟩
  have w347197 := hN.1
  intro P hP
  have w572634 : P ∈ w.w467740 := hω hP
  obtain ⟨E, w904687, w748464⟩ := w290250 P hP
  have w309190 : w369767 (v908891 X (v908891 T₀ T₁)) := w029736
  have w512847 : Loc (v908891 T₀ T₁) := (w369767.snd w309190).1
  have hX : w369767 X := w369767.v206528 w309190
  have hXZ : Indep X (v908891 T₀ T₁) := w369767.v255836 w309190
  have hV : ∀ i : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L),
      w704569 (fun o => w.w293067 P sc.n (i.2 • w.w623945 1 (U i.1) o)) (v908891 T₀ T₁) := by
    rintro ⟨γ, τ'⟩ o o' h
    obtain ⟨h0, h1⟩ : T₀ o = T₀ o' ∧ T₁ o = T₁ o' := Prod.ext_iff.mp h
    rcases γ with a | b
    · show w.w293067 P sc.n (τ' • w136914 (w.v072991 1) (U (.inl a) o)) = w.w293067 P sc.n (τ' • w136914 (w.v072991 1) (U (.inl a) o'))
      rw [hU₀ a o o' h0]
    · show w.w293067 P sc.n (τ' • w136914 (w.v072991 1) (U (.inr b) o)) = w.w293067 P sc.n (τ' • w136914 (w.v072991 1) (U (.inr b) o'))
      rw [hU₁ b o o' h1]
  have w715251 := w080981.1
  obtain ⟨⟨-, w665466⟩, -, -, w874779, -⟩ := w715251
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w236722 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
  have w273143 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
  have w195375 : (1 : ℝ) ≤ g.β := by linarith
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have w829595 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ w813904 (by omega)
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 w768970 _
  have w195795 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (P.2.one_lt).le
    exact one_le_pow₀ this
  obtain ⟨hQ, w757490⟩ := hQb (.inr j)
  have w307765 : (0 : ℝ) ≤ (w340002 (.inr j) : ℝ) := by positivity
  have w314142 : (w340002 (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right w307765 w236722) w347197
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ w340002 (.inr j) := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ w340002 (.inr j) := hQ
  have w650299 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ w813904
        _ ≤ w340002 (.inr j) := hPQ
        _ ≤ N := w314142
    exact_mod_cast this
  obtain ⟨E', w783851, w182623, w423923⟩ := w452541 w512847 hm (w.v072991 1)
    (fun τ' : L ≃ₐ[ℚ] L => (w.w834790 P w572634 sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
    (w.w448164 w572634 sc.n) hX hXZ hV (by convert w904687)
  have hQe : Real.exp 1 ≤ (w340002 (.inr j) : ℝ) := by
    have w166399 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc Real.exp 1 ≤ 3 := w166399
      _ ≤ sc.T := by linarith
      _ ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) w195375
      _ ≤ (g.β * sc.T) ^ c := w829595
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := le_mul_of_one_le_left w650299 w195795
      _ ≤ w340002 (.inr j) := hPQ
  have w502370 : (1 : ℝ) ≤ Real.log (w340002 (.inr j)) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
    exact hQe
  have w579870 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have w958299 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    calc (Fintype.card w.D : ℝ) = (Fintype.card w.D : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Fintype.card w.D : ℝ) * Real.log (w340002 (.inr j)) := mul_le_mul_of_nonneg_left w502370 w579870
      _ ≤ sc.T := w757490
  have w128625 : (0 : ℝ) < N := by
    have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    exact this
  have w869705 : (0 : ℝ) < g.β := g.w751549
  have w912229 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have h4 : 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n) ≤ N := by
    have hk : 4 * g.β * sc.T ≤ (g.β * sc.T) ^ c * sc.T ^ c := by
      calc 4 * g.β * sc.T = (g.β * sc.T) * 4 := by ring
        _ ≤ (g.β * sc.T) ^ c * sc.T ^ c := mul_le_mul w829595 (by linarith) (by norm_num) w650299
    calc 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)
        ≤ 4 * g.β * (sc.T * ((P : ℕ) : ℝ) ^ sc.n) := by gcongr
      _ = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β * sc.T) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * ((g.β * sc.T) ^ c * sc.T ^ c) := by gcongr
      _ = (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) * sc.T ^ c := by ring
      _ ≤ (w340002 (.inr j) : ℝ) * sc.T ^ c := by gcongr
      _ ≤ N := w347197
  have w032394 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / N ≤ sc.τ / 4 := by
    push_cast
    rw [div_le_iff₀ w128625]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) =
        (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n
        = g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by positivity) (mul_nonneg w579870 w912229))
          (by linarith [sc.w282656])
  let idx : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) :=
    fun i => i.1.elim (Sum.inr i.2) fun γ => Sum.inl (γ, i.2)
  have hidx : Function.Bijective idx := by
    refine ⟨?_, ?_⟩
    · let inv : ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) :=
        fun k => k.elim (fun i => (some i.1, i.2)) fun τ => (none, τ)
      have hinv : Function.LeftInverse inv idx := by
        rintro ⟨_ | γ, τ⟩ <;> rfl
      exact hinv.injective
    · rintro (⟨γ, τ⟩ | τ)
      · exact ⟨(some γ, τ), rfl⟩
      · exact ⟨(none, τ), rfl⟩
  have hrd : ∀ z : 𝓞 L, w.w293067 P sc.n z = w.w834790 P w572634 sc.n z := by
    intro z
    unfold w178017.w293067
    rw [dif_pos w572634]
    rfl
  refine ⟨fun i => E' (idx i), ?_, ?_⟩
  · have := w357961.w080701.w063112.w523873 w783851
      (Equiv.arrowCongr (Equiv.ofBijective idx hidx).symm (Equiv.refl _))
    convert this using 1
    all_goals first
      | (funext o; funext i; rfl)
      | rfl
      | exact Subsingleton.elim _ _
      | (funext o; rfl)
  · rintro (_ | γ) τ'
    · refine le_trans (w357961.w080701.v724198.w344807 fun o ho => ⟨τ', ?_⟩) (w423923.trans w032394)
      intro hc'
      apply ho
      show E' (Sum.inr τ') o = w.w293067 P sc.n (τ' • w136914 (w.v072991 1) (X o))
      rw [hc', hrd]
      rfl
    · exact (w182623 (γ, τ')).trans (w748464 γ τ')

end w178017

end w883580.Field.v690086
