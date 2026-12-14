module

public import P.M53389
public import P.M21077
public import P.M00286

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

theorem w613205 {g : w566519} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α))
    (w408410 : ∀ α, g.w616240 (a α)) (w350689 : ∀ α m μ, a α m μ ≤ 1) {w056814 w838590 : ℝ} (w106705 : 0 ≤ w056814)
    (w195375 : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < w838590) :
    (∀ α, w849085 n ((w056814.toNNReal • a) α)) ∧ (∀ α m μ, ((w056814.toNNReal • a) α m μ : ℝ) ≤ w056814) ∧
      ∀ α m μ, (w056814.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < w838590 := by
  have hc : ((w056814.toNNReal : ℝ)) = w056814 := Real.coe_toNNReal _ w106705
  refine ⟨fun α => ?_, fun α m μ => ?_, fun α m μ w713276 => ?_⟩
  · obtain ⟨hmeas, ⟨B, hB⟩, hanti, w579418⟩ := ha α
    refine ⟨fun m => ?_, ⟨w056814.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · exact (hmeas m).const_mul _
    · exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · exact mul_le_mul_of_nonneg_left (hanti m μ) zero_le
    · funext μ
      show w056814.toNNReal * a α m μ = 0
      rw [w579418 m hm]
      simp
  · show ((w056814.toNNReal * a α m μ : ℝ≥0) : ℝ) ≤ w056814
    have h1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast w350689 α m μ
    rw [NNReal.coe_mul, hc]
    calc w056814 * (a α m μ : ℝ) ≤ w056814 * 1 := mul_le_mul_of_nonneg_left h1 w106705
      _ = w056814 := mul_one w056814
  · have hne' : a α m μ ≠ 0 := fun h => w713276 (by
      show w056814.toNNReal * a α m μ = 0
      rw [h, mul_zero])
    have hex : ∃ i < g.K, μ ∈ g.w158275 i := by
      by_contra h
      push Not at h
      exact hne' ((w408410 α).2 m μ h)
    obtain ⟨i, hi, hμ⟩ := hex
    obtain ⟨hμ1, w989617⟩ := hμ
    have hη := g.w890138
    have hβ := g.w751549
    have w802658 : (0 : ℝ) ≤ (i : ℝ) * g.η := by positivity
    have w603626 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp w802658
    have w838541 : ((i : ℝ) + 1) * g.η ≤ (g.K : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this hη.le
    have w611488 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((g.K : ℝ) * g.η) := Real.exp_le_exp.mpr w838541
    constructor
    · calc (1 : ℝ) ≤ g.β := w195375
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right hβ.le w603626
        _ < μ := hμ1
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := w989617
        _ ≤ g.β * Real.exp ((g.K : ℝ) * g.η) := mul_le_mul_of_nonneg_left w611488 hβ.le
        _ < w838590 := hK

theorem w712132 {n : ℕ} {σ : Type} {i j : σ} {a : σ → ℕ → ℝ → ℝ≥0} {β T w056814 lo hi w139207 : ℝ} {k : ℕ}
    (w106705 : 0 < w056814) (w886651 : hi ≤ w139207) (hk : 0 < k) (w053627 : 2 * hi / k ≤ β / T ^ 2)
    (hint : ∀ m μ, a j m μ ≤ a i m μ ∧ a i (m + 1) μ ≤ a j m μ)
    (w328243 : ∀ m μ, (a i m μ : ℝ) - a j m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ β / T ^ 2 ≤ w056814 * ((a i m μ : ℝ) - a j m μ) ∧
      w056814 * ((a i m μ : ℝ) - a j m μ) ≤ μ) :
    (∀ m μ, (w056814.toNNReal • a) j m μ ≤ (w056814.toNNReal • a) i m μ ∧
      (w056814.toNNReal • a) i (m + 1) μ ≤ (w056814.toNNReal • a) j m μ) ∧
    (∀ m μ, ((w056814.toNNReal • a) i m μ : ℝ) - (w056814.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((w056814.toNNReal • a) i m μ : ℝ) - (w056814.toNNReal • a) j m μ ∧
        ((w056814.toNNReal • a) i m μ : ℝ) - (w056814.toNNReal • a) j m μ ≤ μ) ∧
    (∀ m μ, ((w056814.toNNReal • a) i m μ : ℝ) - (w056814.toNNReal • a) j m μ ≠ 0 →
      μ ≤ w139207 ∧ 2 * μ / k ≤ ((w056814.toNNReal • a) i m μ : ℝ) - (w056814.toNNReal • a) j m μ ∧
        ((w056814.toNNReal • a) i m μ : ℝ) - (w056814.toNNReal • a) j m μ ≤ μ) := by
  have hc : ((w056814.toNNReal : ℝ)) = w056814 := Real.coe_toNNReal _ w106705.le
  have hdiff : ∀ m μ, ((w056814.toNNReal • a) i m μ : ℝ) - (w056814.toNNReal • a) j m μ =
      w056814 * ((a i m μ : ℝ) - a j m μ) := by
    intro m μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hc]
    ring
  have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
  have w036682 : ∀ m μ, ((w056814.toNNReal • a) i m μ : ℝ) - (w056814.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((w056814.toNNReal • a) i m μ : ℝ) - (w056814.toNNReal • a) j m μ ∧
        ((w056814.toNNReal • a) i m μ : ℝ) - (w056814.toNNReal • a) j m μ ≤ μ := by
    intro m μ w713276
    rw [hdiff] at w713276 ⊢
    have hne' : (a i m μ : ℝ) - a j m μ ≠ 0 := fun h => w713276 (by rw [h, mul_zero])
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := w328243 m μ hne'
    refine ⟨⟨hlo, hhi⟩, ?_, h2⟩
    calc 2 * μ / k ≤ 2 * hi / k := by gcongr
      _ ≤ β / T ^ 2 := w053627
      _ ≤ _ := h1
  refine ⟨fun m μ => ⟨?_, ?_⟩, w036682, fun m μ w713276 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hint m μ).1 zero_le
  · exact mul_le_mul_of_nonneg_left (hint m μ).2 zero_le
  · obtain ⟨⟨-, hhi⟩, h1, h2⟩ := w036682 m μ w713276
    exact ⟨hhi.trans w886651, h1, h2⟩

theorem w054970 (w : w178017) (sc : w816080) {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, w849085 sc.n (a α)) {V : σ → w131897 → ℤ} {x : w.A.M.F} (hx : w.w937997 sc a V x) {w056814 : ℝ}
    (w106705 : 0 ≤ w056814) :
    (w056814.toNNReal • x).v463997 = 0 ∧ w.v090508 (w056814.toNNReal • x) (w056814 * sc.G) (w056814 * sc.G) (w056814 * sc.e) ∧
      sc.ω.w953472 (1 / 10) fun P => ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w098394 sc.τ E V →
        dist (w.A.w420401 P (w056814.toNNReal • x)) (w.v896483 P sc.n (w056814.toNNReal • a) E) ≤ w056814 * sc.e := by
  obtain ⟨w850081, ⟨y, hy, hdy⟩, w892596⟩ := hx
  have hc : ((w056814.toNNReal : ℝ)) = w056814 := Real.coe_toNNReal _ w106705
  refine ⟨?_, ⟨w056814.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [w560912.w064075, w850081, mul_zero]
  · have h := IsRat.smul w.w727006 hy w056814.toNNReal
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
    rw [w178017.w273869 w P h7 ha w056814.toNNReal hE.1, v746865.w817772, w903466.v039638, hc]
    exact mul_le_mul_of_nonneg_left (hQ E hE.1 hE.2) w106705

theorem w728491 {c : ℕ} (hc : 2 ≤ c) {sc : w816080} {g : w566519} (w080981 : w111917 c sc g) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {N : ℕ} [NeZero N] {w743383 w700772 : Type} [Fintype w743383]
    [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {X : w131897 → ZMod N} {T₀ : w131897 → w743383} {T₁ : w131897 → w700772}
    (w029736 : w369767 fun ω => (X ω, T₀ ω, T₁ ω)) {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (w340002 β)] {U : ∀ β, w131897 → ZMod (w340002 β)}
    (hU₀ : ∀ a, w704569 (U (.inl a)) T₀) (hU₁ : ∀ b, w704569 (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ w340002 β ∧ (w340002 β : ℝ) ≤ Real.exp sc.T)
    (w036420 : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω β => E β ω) ∧
      ∀ β, v780494 (fun ω => E β ω ≠ w398963 _ (w136914 (U β)) ω) ≤ sc.τ / 4)
    (w347197 : (w340002 (.inr j) : ℝ) * sc.T ^ c ≤ N) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w098394 (sc.τ / 4) E (fun α => α.elim (w136914 X) fun β => w136914 (U β)) := by
  intro P hP
  obtain ⟨E, w904687, w748464⟩ := w036420 P hP
  have w309190 : w369767 (v908891 X (v908891 T₀ T₁)) := w029736
  have w512847 : Loc (v908891 T₀ T₁) := (w369767.snd w309190).1
  have hX : w369767 X := w369767.v206528 w309190
  have hXZ : Indep X (v908891 T₀ T₁) := w369767.v255836 w309190
  have hV : ∀ β, w704569 (w136914 (U β)) (v908891 T₀ T₁) := by
    intro β ω ω' h
    obtain ⟨h0, h1⟩ : T₀ ω = T₀ ω' ∧ T₁ ω = T₁ ω' := Prod.ext_iff.mp h
    rcases β with a | b
    · show ((U (.inl a) ω).val : ℤ) = ((U (.inl a) ω').val : ℤ)
      rw [hU₀ a ω ω' h0]
    · show ((U (.inr b) ω).val : ℤ) = ((U (.inr b) ω').val : ℤ)
      rw [hU₁ b ω ω' h1]
  obtain ⟨⟨-, w665466⟩, -, -, w874779, -⟩ := w080981
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c := by omega
  have w236722 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
  have w273143 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
  have w195375 : (1 : ℝ) ≤ g.β := by linarith
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have w048730 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ w813904 hc
  have w564350 : 4 * g.β ≤ (g.β * sc.T) ^ c := by nlinarith
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 w768970 _
  have w912229 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  obtain ⟨hQ, -⟩ := hQb (.inr j)
  have w307765 : (0 : ℝ) ≤ (w340002 (.inr j) : ℝ) := by positivity
  have w314142 : (w340002 (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right w307765 w236722) w347197
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ N := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ w340002 (.inr j) := hQ
      _ ≤ N := w314142
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ w813904
        _ ≤ N := hPQ
    exact_mod_cast this
  obtain ⟨E', w783851, w182623, w423923⟩ := w191990 w512847 hm hX hXZ hV w904687
  refine ⟨E', w783851, ?_⟩
  rintro (_ | β)
  · refine w423923.trans ?_
    have w128625 : (0 : ℝ) < N := by
      have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      exact this
    have w869705 : (0 : ℝ) < g.β := g.w751549
    have h4 : 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr
        _ ≤ N := hPQ
    push_cast
    rw [div_le_iff₀ w128625]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) = ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc ((P : ℕ) : ℝ) ^ sc.n = g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by linarith) w912229) (by linarith [sc.w282656])
  · exact (w182623 β).trans (w748464 β)

end w883580
