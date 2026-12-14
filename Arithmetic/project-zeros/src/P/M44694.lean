module
public import P.M93821
public import P.M83637
public import P.M38826
public import P.M30674
public import P.M01722
public import P.M81766

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w462147

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w438752 {Pl w776805 σ : Type} [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
    {N Q Q₂ : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] (u : ℤ) {t : ℝ}
    (ht : 0 ≤ t) (hN : ∀ α, (N α : ℝ) ≤ t * Q α) (hQ : ∀ α, (Q α : ℝ) ≤ t * Q₂ α)
    (w328243 : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π))
    {B' : w131897 → Box Q} {Z : w131897 → Box N} {D : w131897 → Box Q₂} (hU : w369767 fun o => (B' o, Z o, D o)) (α : σ) :
    v780494 (fun o => w136914 (v156606 (fun o => e.w381272 u (D o) α) (w136914 fun o => e.w381272 u (w961946 (B' o) (Z o)) α)) o ≠
      w136914 (fun o => e.w381272 u (w961946 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α) o) ≤ 4 * t := by
  classical
  have w278843 : ∀ π, ¬ e.w907039 (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  by_cases hα : e.w907039 α
  · obtain ⟨π, rfl⟩ := hα
    have hab : e.up π ≠ e.lo π := by
      intro h
      have := e.injective h
      simp at this
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q₂ (e.lo π)) × ZMod (Q (e.up π)) × ZMod (Q (e.lo π)) ×
        ZMod (N (e.lo π)) × ZMod (N (e.up π)) :=
      { toFun := fun p => (p.2.2 (e.lo π), p.1 (e.up π), p.1 (e.lo π), p.2.1 (e.lo π), p.2.1 (e.up π))
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨d, a, b, y, z⟩
      refine ⟨(Pi.single (e.up π) a + Pi.single (e.lo π) b, Pi.single (e.lo π) y + Pi.single (e.up π) z,
        Pi.single (e.lo π) d), ?_⟩
      simp [g, hab, hab.symm]
    have w492985 : w369767 (v908891 (fun o => D o (e.lo π)) (v908891 (fun o => B' o (e.up π))
        (v908891 (fun o => B' o (e.lo π)) (v908891 (fun o => Z o (e.lo π)) (fun o => Z o (e.up π)))))) :=
      hU.comp (w904530 g hg)
    obtain ⟨hd, h1, w084702⟩ := w250976.1 w492985
    obtain ⟨ha, h2, haI⟩ := w250976.1 h1
    obtain ⟨hb, h3, w577920⟩ := w250976.1 h2
    set w110288 : w131897 → ZMod (Q (e.lo π)) := fun o =>
      B' o (e.lo π) + (((Z o (e.lo π)).val : ℕ) : ZMod (Q (e.lo π))) with w209457
    set V : w131897 → ℤ := fun o => ((Z o (e.up π)).val : ℤ) + u * ((w110288 o).val : ℤ) with hV
    have w884515 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w328297 : (0 : ℝ) < Q (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w900818 : (0 : ℝ) < Q₂ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : v780494 (fun o => (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ≤ t := by
      refine (v724198.w401992 hb (w577920.mono (fun _ _ h => h) ?_) (b := N (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [v908891, Prod.mk.injEq] at h
        simp [h.1]
      · intro o
        have := ZMod.val_lt (Z o (e.lo π))
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ w328297]; linarith [hN (e.lo π)]
    have pa : v780494 (fun o => (((D o (e.lo π) + ((((w110288 o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((w110288 o).val : ℤ))) ≤ t := by
      refine (v724198.w401992 hd (w084702.mono (fun _ _ h => h) ?_) (b := Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [v908891, Prod.mk.injEq] at h
        simp [w209457, h.2.1, h.2.2.1]
      · intro o
        have := ZMod.val_lt (w110288 o)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ w900818]; linarith [hQ (e.lo π)]
    have pc : v780494 (fun o => (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠
        ((B' o (e.up π)).val : ℤ) + V o)) ≤ 2 * t := by
      refine (v724198.w401992 ha (haI.mono (fun _ _ h => h) ?_) (b := N (e.up π) + |(u : ℝ)| * Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [v908891, Prod.mk.injEq] at h
        simp [hV, w209457, h.1, h.2.1, h.2.2]
      · intro o
        have hz := ZMod.val_lt (Z o (e.up π))
        have hx := ZMod.val_lt (w110288 o)
        have hz' : ((Z o (e.up π)).val : ℝ) ≤ N (e.up π) := by exact_mod_cast hz.le
        have hx' : ((w110288 o).val : ℝ) ≤ Q (e.lo π) := by exact_mod_cast hx.le
        simp only [hV]
        push_cast
        calc |((Z o (e.up π)).val : ℝ) + (u : ℝ) * ((w110288 o).val : ℝ)|
            ≤ |((Z o (e.up π)).val : ℝ)| + |(u : ℝ) * ((w110288 o).val : ℝ)| := abs_add_le _ _
          _ ≤ N (e.up π) + |(u : ℝ)| * Q (e.lo π) := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Z o (e.up π)).val : ℝ)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((w110288 o).val : ℝ))]
            exact add_le_add hz' (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
      · rw [div_le_iff₀ w884515]; linarith [hN (e.up π), w328243 π]
    refine le_trans (v724198.w344807 (B := fun o =>
      ((((D o (e.lo π) + ((((w110288 o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((w110288 o).val : ℤ)) ∨
      (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ∨
      (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠ ((B' o (e.up π)).val : ℤ) + V o)) ?_) ?_
    · intro o w713276
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨⟨w986238, w779527⟩, w382967⟩ := hcon
      apply w713276
      have hX1 : e.w381272 u (w961946 (B' o) (Z o)) (e.up π) =
          B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π))) := by
        rw [w561867.w449472]
        simp only [w961946, hV, w209457]
        push_cast
        ring
      have w792610 : (((e.w381272 u (w961946 (B' o) (Z o)) (e.up π)).val : ℤ)) = ((B' o (e.up π)).val : ℤ) + V o := by
        rw [hX1]; exact w382967
      have w584352 : ((w110288 o).val : ℤ) = ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ) := by
        have := w779527
        simp only [Int.cast_natCast] at this
        exact this
      have w384177 : (w961946 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.lo π) =
          D o (e.lo π) + ((((w110288 o).val : ℤ)) : ZMod (Q₂ (e.lo π))) := by
        simp only [w961946, Pi.add_apply]
        rw [w584352]
        push_cast
        ring
      have hR : e.w381272 u (w961946 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.up π) =
          e.w381272 u (D o) (e.up π) + ((((B' o (e.up π)).val : ℤ) + V o : ℤ) : ZMod (Q₂ (e.up π))) := by
        rw [w561867.w449472, w561867.w449472, w384177, w986238]
        simp only [w961946, Pi.add_apply, hV]
        push_cast
        ring
      simp only [w136914, v156606]
      rw [w792610, hR]
    · refine (w883580.w196986.w278166 _ _).trans ?_
      refine (add_le_add (w883580.w196986.w278166 _ _) pc).trans ?_
      linarith
  · have hX1 : ∀ o, e.w381272 u (w961946 (B' o) (Z o)) α =
        B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α)) := by
      intro o
      rw [e.w034583 u _ α hα]
      simp [w961946]
    have hDs : ∀ o, e.w381272 u (D o) α = D o α := fun o => e.w034583 u _ α hα
    have hX2 : ∀ o, e.w381272 u (w961946 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α =
        D o α + ((B' o α).val : ZMod (Q₂ α)) + ((Z o α).val : ZMod (Q₂ α)) := by
      intro o
      rw [e.w034583 u _ α hα]
      rfl
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p => (p.1 α, p.2.1 α)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨a, z⟩
      exact ⟨(Pi.single α a, Pi.single α z, 0), by simp [g]⟩
    have w492985 : w369767 (v908891 (fun o => B' o α) (fun o => Z o α)) := hU.comp (w904530 g hg)
    obtain ⟨hb, -, w577920⟩ := w250976.1 w492985
    have w312784 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : v780494 (fun o => (((B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α))).val : ℤ) ≠
        ((B' o α).val : ℤ) + ((Z o α).val : ℤ))) ≤ t := by
      refine (v724198.w401992 hb (w577920.mono (fun _ _ h => h) (fun o o' h => by simp [h])) (b := N α) ?_).trans ?_
      · intro o
        have := ZMod.val_lt (Z o α)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ w312784]; linarith [hN α]
    refine le_trans (v724198.w344807 ?_) (pb.trans (by linarith))
    intro o w713276
    by_contra hcon
    apply w713276
    have w573381 := hcon
    simp only [w136914, v156606]
    rw [hX1, w573381, hDs, hX2]
    congr 1
    push_cast
    ring_nf


theorem w417004 {T T₃ M e₂ τ : ℝ} (c c₂ c' : ℕ) (hc : 8 * c₂ + 40 ≤ c) (hc' : 8 * c₂ + 40 ≤ c')
    (hT : 100 ≤ T) (w464334 : 0 ≤ T₃) (hT₃ : T₃ ≤ 2 * T) (hM : M ≤ T) (he0 : 0 ≤ e₂)
    (he : e₂ ≤ (T ^ c')⁻¹) (w551961 : 0 ≤ τ) (hτ : τ ≤ (T ^ c)⁻¹) :
    √M * (50 * e₂ + 4 * w176568 ((T ^ c)⁻¹ + τ) T₃) +
      M * (20 * e₂ + 20 * w176568 (2 * (4 * (T ^ c)⁻¹) + 2 * τ) T₃) ≤ (T ^ c₂)⁻¹ := by
  have w857782 : (1:ℝ) ≤ T := by linarith
  have w404670 : (0:ℝ) < T := by linarith
  have w044520 : ∀ a b : ℝ, 0 ≤ w176568 a b := fun a b => Real.sqrt_nonneg _
  set P : ℝ := T ^ (c₂ + 3) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ w857782
  have hP0 : 0 < P := by linarith
  set s : ℝ := P⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hP0
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hP1
  set y : ℝ := (T ^ c)⁻¹ with hy
  have hy0 : 0 ≤ y := by positivity
  have w236722 : P ^ 4 * T ^ 28 ≤ T ^ c := by
    rw [hP, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ w857782 (by omega)
  have w850943 : (405:ℝ) ≤ T ^ 28 := by
    calc (405:ℝ) ≤ 100 ^ 28 := by norm_num
      _ ≤ T ^ 28 := pow_le_pow_left₀ (by norm_num) hT 28
  have w807425 : 40 * T ^ 2 ≤ T ^ c := by
    have h3 : 40 * T ^ 2 ≤ T ^ 3 := by nlinarith [pow_pos w404670 2]
    exact h3.trans (pow_le_pow_right₀ w857782 (by omega))
  have w883883 : 10 * y ≤ 2 * (s / 3) ^ 4 := by
    have h1 : y ≤ (P ^ 4 * T ^ 28)⁻¹ := inv_anti₀ (by positivity) w236722
    have h2 : 10 * (P ^ 4 * T ^ 28)⁻¹ ≤ 2 * (s / 3) ^ 4 := by
      have ha : 0 < (P ^ 4)⁻¹ := by positivity
      have hb : (T ^ 28)⁻¹ ≤ 1 / 405 := by rw [one_div]; exact inv_anti₀ (by norm_num) w850943
      have e1 : (P ^ 4 * T ^ 28)⁻¹ = (P ^ 4)⁻¹ * (T ^ 28)⁻¹ := mul_inv _ _
      have e2 : (s / 3) ^ 4 = (P ^ 4)⁻¹ / 81 := by rw [hs, div_pow, inv_pow]; norm_num
      rw [e1, e2]
      nlinarith
    linarith
  have hyT : 10 * y * T₃ ^ 2 ≤ 1 := by
    have h1 : y ≤ (40 * T ^ 2)⁻¹ := inv_anti₀ (by positivity) w807425
    have h2 : T₃ ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have h3 : y * (40 * T ^ 2) ≤ 1 := by
      calc y * (40 * T ^ 2) ≤ (40 * T ^ 2)⁻¹ * (40 * T ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 10 * y → w176568 x T₃ ≤ s := by
    intro x hx0 hx
    have h4 : x ≤ 2 * (s / 3) ^ 4 := hx.trans w883883
    have hxh : x ≤ 1 / 2 := by
      have : (s / 3) ^ 4 ≤ (1 / 3) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      norm_num at this
      linarith
    have w254762 : x * T₃ ≤ √x := by
      have hx2 : x * T₃ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hx (sq_nonneg T₃)).trans hyT
      have hsq : √x * T₃ ≤ 1 := by
        have e : √x * T₃ = √(x * T₃ ^ 2) := by rw [Real.sqrt_mul hx0, Real.sqrt_sq w464334]
        rw [e]
        calc √(x * T₃ ^ 2) ≤ √1 := Real.sqrt_le_sqrt hx2
          _ = 1 := Real.sqrt_one
      calc x * T₃ = √x * (√x * T₃) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √x * 1 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
        _ = √x := mul_one _
    have := w883580.w101608 hx0 (by positivity : 0 ≤ s / 3) hxh h4 w254762
    linarith
  have hf1 := key (y + τ) (by positivity) (by linarith)
  have hf2 := key (2 * (4 * y) + 2 * τ) (by positivity) (by linarith)
  have w162504 : e₂ ≤ s := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  have w630804 : √M ≤ T := by
    calc √M ≤ √T := Real.sqrt_le_sqrt hM
      _ ≤ √(T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq w404670.le
  have hA : 0 ≤ 50 * e₂ + 4 * w176568 (y + τ) T₃ := by have := w044520 (y + τ) T₃; positivity
  have hB : 0 ≤ 20 * e₂ + 20 * w176568 (2 * (4 * y) + 2 * τ) T₃ := by
    have := w044520 (2 * (4 * y) + 2 * τ) T₃; positivity
  have hP' : P = T ^ c₂ * T ^ 3 := by rw [hP, pow_add]
  have w828013 : 94 * T ≤ T ^ 3 := by nlinarith [pow_pos w404670 2]
  have hc0 : 0 < (T ^ c₂)⁻¹ := by positivity
  have hfin : 94 * (T * s) ≤ (T ^ c₂)⁻¹ := by
    rw [hs, hP', mul_inv]
    have h1 : 94 * (T * (T ^ 3)⁻¹) ≤ 1 := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)]; exact w828013
    calc 94 * (T * ((T ^ c₂)⁻¹ * (T ^ 3)⁻¹)) = (T ^ c₂)⁻¹ * (94 * (T * (T ^ 3)⁻¹)) := by ring
      _ ≤ (T ^ c₂)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = (T ^ c₂)⁻¹ := mul_one _
  calc √M * (50 * e₂ + 4 * w176568 (y + τ) T₃) + M * (20 * e₂ + 20 * w176568 (2 * (4 * y) + 2 * τ) T₃)
      ≤ T * (50 * s + 4 * s) + T * (20 * s + 20 * s) :=
        add_le_add (mul_le_mul w630804 (by linarith) hA w404670.le) (mul_le_mul hM (by linarith) hB w404670.le)
    _ = 94 * (T * s) := by ring
    _ ≤ (T ^ c₂)⁻¹ := hfin


end w920300.w462147
