module

public import P.M88703
public import P.M67785
public import P.M91647

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ}

namespace w866328

theorem w795291 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) :
    v527728 fun p : Γ × Δ => act p.1 p.2 := by
  classical
  intro c
  have e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hb d).2 c).choose, d), ((hb d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        have : ((hb d).2 c).choose = a := (hb d).1 (((hb d).2 c).choose_spec.trans h.symm)
        simp [this]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

theorem w688170 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : w131897 → Γ}
    {X : w131897 → Δ} (w611673 : w369767 fun o => (A o, X o)) : w369767 fun o => (act (A o) (X o), X o) := by
  have hbij : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine ⟨fun p p' hpp => ?_, fun q => ?_⟩
    · simp only [Prod.mk.injEq] at hpp
      obtain ⟨h1, h2⟩ := hpp
      obtain ⟨a, d⟩ := p
      obtain ⟨a', d'⟩ := p'
      simp only at h1 h2
      subst h2
      rw [(hb d).1 h1]
    · obtain ⟨a, ha⟩ := (hb q.2).2 q.1
      exact ⟨(a, q.2), by simp [ha]⟩
  exact w723595 (w546029 (Equiv.ofBijective _ hbij)) _ w611673

end w866328

theorem w322387 {act : Γ → Δ → Γ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (w167635 : w318935 ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} {ξ : Fin k → w889322 w Γ} {y : Fin k → w889322 w Δ}
    {δ o : ℝ} (h : ∀ v, Le act (ξ v) (y v) δ) (hξ : ∀ v, w790130 (ξ v) (R / t) o) (hy : ∀ v, w790130 (y v) (R' / t) o) :
    Le act (w482450 hν pt t R ξ) (w482450 hν pt t R' y) (δ + 20 * o + 100 / t) := by
  classical
  refine ⟨(h ⟨0, hk⟩).1, ?_⟩
  intro A X w611673
  have hb := (h ⟨0, hk⟩).1
  have w741467 := w866328.w795291 hb
  have w792169 := w866328.w688170 hb w611673
  have hA : w369767 A := w723595 w668252 _ w611673
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := hξ ⟨0, hk⟩ A hA
    exact dist_nonneg.trans hu
  set w846178 : Fin k → w889322 w (Γ × Δ) := fun v =>
    add (v663963 Prod.fst w668252 (ξ v)) (v663963 Prod.snd w650351 (y v)) with hzs
  set zs' : Fin k → w889322 w (Γ × Δ) := fun v =>
    add (v663963 (fun p : Γ × Δ => act p.1 p.2) w741467 (ξ v)) (v663963 Prod.snd w650351 (y v)) with w033272
  have hN : ∀ v, w623087 (w846178 v) (zs' v) δ := fun v W hW => (h v).2 _ _ hW
  have hC := w623087.w482450 hν w167635 hk ht (R + R') hN (v908891 A X) w611673
  have heq : (w482450 hν pt t (R + R') zs').Y (v908891 A X) =
      (w482450 hν pt t (R + R') w846178).Y (v908891 (fun o => act (A o) (X o)) X) := rfl
  have h1 := w966623.w083113 hν w167635 hk ht hξ hy (B := A) (X := X) w611673
  have h2 := w966623.w083113 hν w167635 hk ht hξ hy (B := fun o => act (A o) (X o)) (X := X) w792169
  rw [heq] at hC
  have w846707 : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
  calc _ ≤ dist ((w482450 hν pt t R ξ).Y A ⊞₂ (w482450 hν pt t R' y).Y X)
          ((w482450 hν pt t (R + R') w846178).Y (v908891 A X)) +
        dist ((w482450 hν pt t (R + R') w846178).Y (v908891 A X))
          ((w482450 hν pt t (R + R') w846178).Y (v908891 (fun o => act (A o) (X o)) X)) +
        dist ((w482450 hν pt t (R + R') w846178).Y (v908891 (fun o => act (A o) (X o)) X))
          ((w482450 hν pt t R ξ).Y (fun o => act (A o) (X o)) ⊞₂ (w482450 hν pt t R' y).Y X) :=
        dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 44 / t) + (δ + 2 / t) + (4 * o + 44 / t) := by
        rw [dist_comm] at h2
        gcongr
    _ ≤ δ + 20 * o + 100 / t := by
        have e1 : (44 : ℝ) / t = 44 * (1 / t) := by ring
        have e2 : (2 : ℝ) / t = 2 * (1 / t) := by ring
        have w694113 : (100 : ℝ) / t = 100 * (1 / t) := by ring
        rw [e1, e2, w694113]
        nlinarith

end v477383

end w920300
