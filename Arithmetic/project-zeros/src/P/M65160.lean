module
public import P.M93675
public import P.M04735
public import P.M51577
public import P.M00286
public import P.M24116
public import P.M90789
public import P.M50049

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w141530

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

theorem w827942 {n r : ℕ} (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb : w883580.w849085 n b) (hc : w883580.w849085 n c) :
    w192414 n (a • w631223 r b c) := by
  intro i
  obtain ⟨w367314, ⟨B₁, hB₁⟩, hba, hbz⟩ := hb
  obtain ⟨w672386, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨a * (r * B₁ + B₂), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have h1 := w367314 m
    have h2 := w672386 m
    show Measurable fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, w631223]
    have hr : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
    gcongr
    · exact hB₁ m μ
    · exact hB₂ m μ
  · simp only [Pi.smul_apply, smul_eq_mul, w631223]
    gcongr
    · exact hba m μ
    · exact hca m μ
  · funext μ
    simp [w631223, hbz m hm, hcz m hm]

theorem w763489 {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : w883580.w849085 n b)
    (hc : w883580.w849085 n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    w192414 n ((3 * a) • w604572 r a b c) := by
  intro i
  obtain ⟨w367314, -, hba, hbz⟩ := hb
  obtain ⟨w672386, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨3 * a * (B₂ + ((r : ℝ) / 2 + |w687699 r i|).toNNReal), fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · have h1 := w367314 m
    have h2 := w672386 m
    show Measurable fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * (a : ℝ))) * w687699 r i).toNNReal * b m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, w604572]
    gcongr
    · exact hB₂ m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · rw [h1, mul_one]
        obtain ⟨hl, hu⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        apply Real.toNNReal_le_toNNReal
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        have hx0 : 0 ≤ 1 - 2 * μ / (3 * a) := by
          rw [sub_nonneg, div_le_one (by positivity)]
          linarith
        have hx1 : 1 - 2 * μ / (3 * a) ≤ 1 := by
          have : 0 ≤ 2 * μ / (3 * a) := by
            apply div_nonneg <;> linarith
          linarith
        have : (1 - 2 * μ / (3 * a)) * w687699 r i ≤ |w687699 r i| := by
          calc (1 - 2 * μ / (3 * a)) * w687699 r i ≤ |(1 - 2 * μ / (3 * a)) * w687699 r i| := le_abs_self _
            _ = |1 - 2 * μ / (3 * a)| * |w687699 r i| := abs_mul _ _
            _ ≤ 1 * |w687699 r i| := by
              gcongr
              rw [abs_of_nonneg hx0]
              exact hx1
            _ = |w687699 r i| := one_mul _
        linarith
  · simp only [Pi.smul_apply, smul_eq_mul, w604572]
    gcongr
    · exact hca m μ
    · exact hba m μ
  · funext μ
    simp [w604572, hbz m hm, hcz m hm]

theorem w738122 (w : w883580.w178017) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : w131897 → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (w512847 : w369767 Z)
    (T : 𝔅 → w228079 r) (hT : ∀ β, w192414 n (T β)) (t : ℤ) :
    w.v896483 P n (fun x : 𝔅 × Fin (r + 1) => T x.1 x.2)
        (fun x ω => w786356 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) =
      (w.core P).v133105 (w381257 Finset.univ fun β => w085783 (w.sys P h7) n (T β) (fun ω => Z ω β) t) := by
  classical
  rw [w883580.w178017.w220655 w P h7]
  congr 1
  set F : w131897 → 𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n) :=
    fun ω x => w786356 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 with hF
  have w594631 : w369767 F := by
    let f : (𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+ (𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun g x => w786356 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (g x.1) x.2
        map_zero' := by
          funext x
          simp [w786356]
        map_add' := fun g g' => by
          funext x
          simp [w786356, Matrix.mulVec_add] }
    have hf : Function.Surjective f := fun g =>
      ⟨fun β => w786356 (-((t : ℤ) : ZMod ((P : ℕ) ^ n))) (fun i => g (β, i)), by
        funext x
        show w786356 _ (w786356 _ _) x.2 = g x
        rw [w786356, w786356, Matrix.mulVec_mulVec, w700195, add_neg_cancel, w582252, Matrix.one_mulVec]⟩
    exact w512847.comp (w080701.w904530 f hf)
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.sys P h7).w500293 (n := n) (E := fun x ω => F ω x) w594631
  unfold w883580.Cone.v896483 w085783 w883580.Cone.v896483
  rw [← Finset.univ_product_univ, w883580.Cone.w231364.w886462 hfl]
  intro x
  exact hmem x _ (w883580.Cone.w616143 _ (hT x.1 x.2))

end w920300.v493898.w141530
