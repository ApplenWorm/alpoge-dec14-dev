module
public import P.M26065
public import P.M82320
public import P.M47090
public import P.M95471
public import P.M05742
public import P.M22007
public import P.M73284

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.w322900

theorem w104795 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q q' : ℕ) [NeZero Q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q →
      Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.w514595 sc Q (w557181 g f r k α)) (w119405 : ∀ α, w.w514595 sc Q (w929982 g f r m α)),
      v922859 sc (sc.τ / sc.T) (w703146 r k m J₁ w119405 q' ϖ R)
        (fun P E => w967363 sc.n ϖ m k g f P (w751062 k m E)) (20 * w648824.v670591 sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g w080981 w465659 w890153 w528228 Θ r m k hr w062960 hrn w156941 hΘ w671688 w981415 w630171 hη ϖ i₀ hi₀ hϖ f w044520 hft R hR1 w043364
    Q q' _ _ hQ w119461 hq' J₁ w119405
  let J : ∀ i α, w.w514595 sc Q (w791366 g f r m k i α) :=
    @Fin.cons 2 (fun i => ∀ α, w.w514595 sc Q (w791366 g f r m k i α)) w119405 (fun _ => J₁)
  have w459568 : w703146 r k m J₁ w119405 q' ϖ R = w889322.smul 3 (v477383.w482450 w999859 (1, 0) ϖ R fun i =>
      w889322.smul (w364621 (w071925 i)) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') (w071925 i) 0
        (v173046.w782227 (Q := fun _ => Q) 0 (J i)))) := by
    unfold w703146 w966174
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [w459568]
  classical
  have w167635 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by norm_num, fun v => ?_⟩
    fin_cases v <;> simp
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w602379 : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := w636535 hΘ w671688
    norm_num
    linarith
  have w240261 : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := w636535 hΘ w671688
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp; linarith
    · simp; linarith
  have htT : sc.T ≤ ϖ := by
    obtain ⟨-, -, hβ, -⟩ := w080981.2
    have w944431 : sc.T ^ 2 ≤ sc.T ^ 3000 := pow_le_pow_right₀ w857782 (by norm_num)
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.w890138; positivity)
    have w814361 : 0 < g.β := g.w751549
    have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right w814361.le he
    have w715732 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.w487912]
    rw [hϖ]
    linarith [sc.w487912]
  have w449538 : (ϖ : ℝ) ≤ sc.G := by
    obtain ⟨-, w354342, hβ, -⟩ := w080981.2
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.w890138.le)).trans w354342
    have w814361 : 0 < g.β := g.w751549
    have w320978 : 1 ≤ g.β * sc.T := by
      have : (1 : ℝ) ≤ sc.T ^ 3000 := one_le_pow₀ w857782
      nlinarith
    have w462571 : g.β * sc.T ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ w320978 (by norm_num)
    rw [hϖ]
    nlinarith
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := by
    have w417284 : 1 ≤ sc.G := w857782.trans sc.w935568
    exact (pow_le_pow_right₀ w417284 (by norm_num)).trans w528228
  have hnd : ∀ i (u : ℤ), w071925 i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [w071925] at h <;> subst h <;> norm_num
  have hc : ∀ i, ((w364621 (w071925 i) : ℝ≥0) : ℝ) + r + ((0 : Fin 3 → ℝ≥0) i : ℝ≥0) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := w636535 hΘ w671688
    intro i
    have w351557 : ((w364621 (w071925 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [w364621, w071925] <;> norm_num
    simp only [Pi.zero_apply, NNReal.coe_zero, add_zero]
    linarith
  have hst : ∀ i α, w849085 sc.n (w791366 g f r m k i α) := by
    intro i α
    rcases w454974 g f r m k i α with h | h <;> rw [h]
    · exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
    · exact w035634 g f w044520
  have hg : ∀ i α j μ, w791366 g f r m k i α j μ ≤ 1 := by
    intro i α j μ
    rcases w454974 g f r m k i α with h | h <;> rw [h]
    · simp
    · rw [w845175]
      unfold v795985.v777704
      split_ifs <;> simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := w636535 hΘ w671688
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have w463900 : ∀ (i : Fin 3) (α : Unit × Fin (r + 1)), Real.log (((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    intro i α
    have : 0 ≤ Real.log (q' : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    simp only
    linarith
  have w853793 : ∀ (i : Fin 3) (α β : Unit × Fin (r + 1)), 3 ^ r * (r + 1) * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) β : ℝ) *
      sc.T ^ 10 ≤ ((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α := by
    intro i α β
    simp only
    calc (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (Q : ℝ) := hQ
  have hQ' : ∀ α : Unit × Fin (r + 1), 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) α) :=
    fun _ => hq'
  have ho : ∀ i, v477383.w790130 (w889322.smul (w364621 (w071925 i)) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') (w071925 i)
      ((0 : Fin 3 → ℝ≥0) i) (v173046.w782227 (Q := fun _ => Q) ((0 : Fin 3 → ℝ≥0) i) (J i)))) (R / ϖ) (w648824.v670591 sc 5) := by
    intro i
    have w845218 : (0 : ℝ) < ϖ := by linarith [sc.w487912]
    refine w920300.v468098.w963775.w186290 (v173046.w341179 w890153 (w071925 i) (hnd i) _ _ (hc i) (J i)
      hQ' (fun _ => w119461) hnm) ?_
    rw [le_div_iff₀ w845218]
    linarith [hR1]
  have S0 := v173046.w834328 (Φ := Unit) w890153 w999859 (by norm_num) w602379 w167635 w240261 ϖ htT w449538 R w043364 hΛ w071925
    hnd (fun i => w364621 (w071925 i)) 0 hc hst hg hnm w463900 J w853793 hQ' ho
  have w783453 : 1 < 3 * (ϖ : ℝ) := by linarith [sc.w487912]
  have w611096 : ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) := by
    obtain ⟨-, w354342, hβ, hlo, -, w292846, w223238, -⟩ := w080981.2
    intro P hP
    have w191897 : sc.lo + 1 ≤ ((P : ℕ) : ℝ) := by
      have h := (w223238 P hP).1
      rw [w292846]
      exact_mod_cast h
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.w890138.le)).trans w354342
    have w814361 : 0 < g.β := g.w751549
    have w828013 : sc.T ≤ sc.T ^ 3000 := le_self_pow₀ w857782 (by norm_num)
    have w137334 : 100 ≤ g.β := by linarith [sc.w487912]
    have w813904 : 100 * 100 ≤ g.β * sc.T := mul_le_mul w137334 sc.w487912 (by norm_num) w814361.le
    have w874779 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) (by linarith)
    have w886000 : 2 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsq : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ 3000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have w650868 : (1 : ℝ) ≤ Θ := by linarith
    have w183414 : (r : ℝ) ≤ sc.T := by
      have : Θ ≤ Θ ^ 3000 := le_self_pow₀ w650868 (by norm_num)
      linarith
    have h4 : 4 * (ϖ : ℝ) ≤ 8 / 5 * (g.β * sc.T) := by
      rw [hϖ]
      have := mul_le_mul_of_nonneg_left he w814361.le
      linarith
    refine ⟨?_, ?_⟩
    · have : (r : ℝ) < ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    · linarith
  have w532384 : ∀ j μ, w501028 g f j μ = v795985.v777704 (w710799 g f) j μ := w845175 g f
  have w789783 : ∀ P ∈ sc.ω.S, v795985.w533285 (P : ℕ) sc.n ϖ (w710799 g f) := by
    intro P hP
    have w743437 : w357961.w560388.v383305 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.w012600.1 P
    refine ⟨?_, w615136 g f w044520, fun μ hμ => ?_, ?_⟩
    · classical
      unfold w710799
      refine Finset.measurable_sum _ fun i _ => ?_
      exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
    · by_cases h : ∃ i₀ < g.K, μ ∈ g.w158275 i₀
      · obtain ⟨i₀, hi₀, hμ'⟩ := h
        rw [w601533 g f hi₀ hμ']
        by_contra w713276
        exact hμ ((hft i₀ w713276).2 hμ')
      · simp only [not_exists, not_and] at h
        exact w673392 g f h
    · rw [w743437]
      intro μ hμ
      exact ⟨by linarith [hμ.1], by linarith [hμ.2, (w611096 P hP).2]⟩
  have w036682 : ∀ P ∈ sc.ω.S, ∀ E : w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 E →
      w967363 sc.n ϖ m k g f P (w751062 k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
        v812354 (P : ℕ) (Finset.univ.image fun i => v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
          (v173046.w726541 (w := w) P sc.n ![0, 1, 2] w071925 ϖ (fun i => w364621 (w071925 i)) 0 (w791366 g f r m k) E)
          (v173046.w917994 (P : ℕ) (1, 0))) :=
    fun P hP E hE => w410292 w062960 sc.w098468 (by
      intro h0; rw [h0] at w783453; norm_num at w783453) P (sc.ω.w899016 P hP) (w611096 P hP).1 (w789783 P hP) w532384 hst E hE
  have w032394 : w648824.v670591 sc 6 + 10 * w648824.v670591 sc 5 ≤ 20 * w648824.v670591 sc 6 ∧
      3 * (w648824.v670591 sc 6 + 10 * w648824.v670591 sc 5) ≤ 20 * w648824.v670591 sc 6 := by
    have h3 := w636535 hΘ w671688
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have h5 := w702392 sc h2
    have w911673 : 0 ≤ w648824.v670591 sc 6 := by unfold w648824.v670591; positivity
    constructor <;> linarith
  intro X hX
  have hM := S0 X hX
  unfold v052466.w953472 at hM ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans w032394.1)
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun w536946 => hP.2 ?_⟩
    intro E hE w441161
    have h1 := w536946 E hE w441161
    rw [w036682 P hP.1 E hE]
    show dist (w.A.w420401 P ((3 : ℝ≥0) • _)) _ ≤ _
    rw [v746865.w817772, (w.core P).w460046, w903466.v039638]
    have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
    rw [h3]
    calc (3 : ℝ) * dist _ _ ≤ 3 * (w648824.v670591 sc 6 + 10 * w648824.v670591 sc 5) := by
          gcongr
          exact h1
      _ ≤ 20 * w648824.v670591 sc 6 := w032394.2
  · intro P _ _
    exact sc.ω.nonneg P

end w920300.v359527
