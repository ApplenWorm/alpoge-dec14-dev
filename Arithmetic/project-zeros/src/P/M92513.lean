module

public import P.M51188
public import P.M26220
public import P.M33863

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

theorem w068157 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono fun o ho => h o ho

theorem w891172 (A B : w131897 → Prop) : v780494 (fun o => A o ∨ B o) ≤ v780494 A + v780494 B := by
  unfold v780494
  exact measureReal_union_le (μ := w682678) {o | A o} {o | B o}

theorem w949131 {M N : ℕ} [NeZero M] [NeZero N] {E₁ : w131897 → ZMod M} {E₂ : w131897 → ZMod N}
    (hE : w369767 (v908891 E₁ E₂)) : w369767 E₂ :=
  w357961.w080701.w063112.w949131 hE

theorem w374796 {M : ℕ} [NeZero M] {E₁ E₂ : w131897 → ZMod M} (hE : w369767 (v908891 E₁ E₂)) {c₁ : ZMod M} (c₂ : ZMod M)
    (hc : IsUnit c₁) : w369767 fun o => c₁ * E₁ o + c₂ * E₂ o := by
  let f : ZMod M × ZMod M →+ ZMod M :=
    { toFun := fun p => c₁ * p.1 + c₂ * p.2
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨u, hu⟩ := hc
    refine ⟨(↑u⁻¹ * y, 0), ?_⟩
    show c₁ * (↑u⁻¹ * y) + c₂ * 0 = y
    rw [mul_zero, add_zero, ← hu, Units.mul_inv_cancel_left]
  exact hE.comp (w904530 f hf)

theorem w580511 {M : ℕ} [NeZero M] {E₁ E₂ : w131897 → ZMod M} {V₁ V₂ W : w131897 → ℤ} (c₁ c₂ : ℤ) :
    v780494 (fun o => (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ w398963 M W o) ≤
      v780494 (fun o => E₁ o ≠ w398963 M V₁ o) + v780494 (fun o => E₂ o ≠ w398963 M V₂ o) +
        v780494 (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) := by
  have h1 : ∀ o, (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ w398963 M W o →
      (E₁ o ≠ w398963 M V₁ o ∨ E₂ o ≠ w398963 M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o := by
    intro o h
    by_contra hc
    push_neg at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    apply h
    rw [h₁, h₂]
    simp only [w398963, h₃]
    push_cast
    ring
  calc _ ≤ v780494 (fun o => (E₁ o ≠ w398963 M V₁ o ∨ E₂ o ≠ w398963 M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        w068157 h1
    _ ≤ v780494 (fun o => E₁ o ≠ w398963 M V₁ o ∨ E₂ o ≠ w398963 M V₂ o) + v780494 (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        w891172 _ _
    _ ≤ _ := by linarith [w891172 (fun o => E₁ o ≠ w398963 M V₁ o) (fun o => E₂ o ≠ w398963 M V₂ o)]

theorem w029133 (ω : v052466) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (w119855 : 1 ≤ Hn)
    (w198784 : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) {a : ℕ} (w350689 : 1 ≤ a) (w158765 : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hoff : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) :
    ω.w953472 (((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / ω.Λ) fun P =>
      (Function.Injective fun v => ((ν v : ℤ) : w637941 P)) ∧ ((a : ℕ) : w637941 P) ≠ 0 ∧
        ∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : w637941 P) ≠ 0 := by
  classical
  set N : Finset ℤ := Finset.univ.image fun v => (a : ℤ) * ν v with hN
  have ha0 : (0 : ℤ) < a := by exact_mod_cast w350689
  have hinj : Function.Injective fun v => (a : ℤ) * ν v := fun v v' h => hν (mul_left_cancel₀ ha0.ne' h)
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have w350021 : (a : ℝ) ≤ 2 := by exact_mod_cast w158765
  have w236818 : (1 : ℝ) ≤ a := by exact_mod_cast w350689
  have w364588 : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have w285842 : ∀ x ∈ N, |(x : ℝ)| ≤ 3 * Hn := by
    intro x hx
    rw [hN, Finset.mem_image] at hx
    obtain ⟨v, -, rfl⟩ := hx
    have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (w198784 v).1
    have h2 := (w198784 v).2
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsN : (a : ℤ) * wi + 1 ∉ N := by
    intro hs
    rw [hN, Finset.mem_image] at hs
    obtain ⟨v, -, w573381⟩ := hs
    apply hoff v
    linear_combination -w573381
  have w718680 : |(((a : ℤ) * wi + 1 : ℤ) : ℝ)| ≤ 3 * Hn := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hM := w301520 ω (N := N) (s := (a : ℤ) * wi + 1) (Hn := 3 * Hn) (by linarith) w285842 hsN w718680
  rw [hcard] at hM
  refine v052466.w953472.mono ω hM (by rw [show (2 : ℝ) * (3 * Hn) = 6 * Hn by ring]) ?_
  intro P hP hI
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 := ω.w899016 P hP
  have hc : ∀ x y : ℤ, ((x : w637941 P) = (y : w637941 P)) ↔ ((x : ZMod (P : ℕ)) = (y : ZMod (P : ℕ))) := by
    intro x y
    rw [← map_intCast (algebraMap (ZMod (P : ℕ)) (w637941 P)) x,
      ← map_intCast (algebraMap (ZMod (P : ℕ)) (w637941 P)) y]
    exact (algebraMap (ZMod (P : ℕ)) (w637941 P)).injective.eq_iff
  have hmem : ∀ v, (a : ℤ) * ν v ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    intro v
    rw [Finset.coe_insert]
    exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)))
  have w866345 : (a : ℤ) * wi + 1 ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    rw [Finset.coe_insert]
    exact Set.mem_insert _ _
  refine ⟨fun v v' h => ?_, fun h0 => ?_, fun v h0 => ?_⟩
  · have h1 := (hc _ _).1 h
    apply hinj
    apply hI (hmem v) (hmem v')
    show (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v' : ℤ) : ZMod (P : ℕ))
    push_cast
    rw [h1]
  · have h1 : ((a : ℕ) : ZMod (P : ℕ)) = 0 := by
      apply (algebraMap (ZMod (P : ℕ)) (w637941 P)).injective
      rw [map_natCast, h0, map_zero]
    have h2 := (CharP.cast_eq_zero_iff (ZMod (P : ℕ)) (P : ℕ) a).1 h1
    have := Nat.le_of_dvd (by omega) h2
    omega
  · have h1 := (hc _ 0).1 (by rw [h0]; simp)
    apply hsN
    have h2 := hI w866345 (hmem v) (by
      show (((a : ℤ) * wi + 1 : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ))
      push_cast at h1 ⊢
      linear_combination h1)
    rw [h2]
    exact Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)

end w920300.w502244.w658928
