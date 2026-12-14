module

public import P.M45816
public import P.M40256

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v155653
open w903466 w936444

section Field
variable {K : Type} [Field K] {M : w322504.{0} K} {k m : ℕ}

def w100524 (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem w801456 (i : Fin (m + 1)) : w904492.w004295 (w748927 K i : OnePoint K) = w837720 K (w100524 i) := by
  rw [w555958]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [w100524, w748927]

theorem w510526 (i : Fin (m + 1)) : v232916 (w100524 i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.2
  fin_cases a <;> fin_cases b <;> simp [w100524]
  omega

theorem w517388 {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (w609962 c h U).w932892 (x, 1) :=
  ⟨w420380 x, fun v => by simpa [w904492.v999155.v957874, w609962, w555958, ← sub_eq_add_neg, sub_eq_zero] using hx v⟩

theorem w277907 [Infinite K] (hM : M.v296260 = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {z : ι → M.F}
    {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K} (hx : ∀ v, x ≠ ν (σ v)) :
    w784210 hM ν ϑ r z σ x = (ϑ • (w609962 _ h (w501155 ϑ r z σ)).v892529 (x, 1)).v933416 (-(r * ϑ)) := by
  rw [w619757 hM h, ← w904492.v999155.w775319 _ (w517388 h _ hx)]

theorem w814567 {W : w058570 K} (g : w328301) (z : W.M.F) (a : ℝ) :
    w560912.v777704 ((g • z).step a) = g • (w560912.v777704 (z.step a) : W.M.F) :=
  (w560912.w051598 _ (W.w610832 g Unit) ((W.act.hom g).app Unit).map_top' _).symm
end Field

variable {A : v746865} {d : v622112 A} {C : ℝ} {k m : ℕ}

theorem w049009 {σ : Fin k → Fin (m + 1)} (h : Function.Injective (w748927 ℚ ∘ σ)) {U : Fin k → A.M.Sub Unit}
    (hU : ∀ v, A.w152852 (w560912.v777704 (U v))) :
    ∃ E : v746865.w494126 A k, E.tov999155 = w609962 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.w858857 v = w100524 (σ v) :=
  ⟨{ tov999155 := w609962 _ h U
     w858857 := fun v => w100524 (σ v)
     cast := fun v => w801456 (σ v)
     one := fun v => by simp [w100524]
     fin := hU
     H := m + 1
     bound := fun v => w510526 (σ v) }, rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → w328301) {σ : Fin (2 * r) → Fin (m + 1)}

theorem w321064 (hA : w339979 d C) (w370961 : 0 < ϑ) (fin : A.w152852 z₀) (w484530 : w322661 z₀ ϑ (r * ϑ)) :
    (∀ v, A.w152852 (w560912.v777704 (w501155 ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (w560912.v777704 (w501155 ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨h₁, h₂⟩ := w952344 hA fin (show (0 : ℝ) < ϑ from w370961) w484530
  simp only [w501155, w582719, w814567]
  exact ⟨fun v => (h₁ _).v481252 _, by rw [← h₂]; congr 1; exact Finset.sum_congr rfl fun v _ => d.w316874 _ (h₁ _)⟩

theorem w321313 (hA : w339979 d C) (w370961 : 0 < ϑ) (fin : A.w152852 z₀) (w484530 : w322661 z₀ ϑ (r * ϑ))
    (h : Function.Injective (w748927 ℚ ∘ σ)) :
    A.w152852 (w784210 A.mass (w748927 ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (w784210 A.mass (w748927 ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  obtain ⟨h₁, h₂⟩ := w321064 g (σ := σ) hA w370961 fin w484530
  obtain ⟨E, hE, hH, -⟩ := w049009 h h₁
  have off : ∀ v, (0 : ℚ) ≠ w748927 ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have point : v385319 (0, 1) = (0, 1) := by simp [v385319]
  have w492462 : E.w492462 = 2 * r := by simp [hE, w904492.v999155.w492462, w609962]
  have w085608 := hA.w688688 E (0, 1) isCoprime_one_right (by rw [point, hE]; exact w517388 h _ off)
  rw [w277907 A.mass h off, d.w179796]
  refine ⟨((v746865.w893040 _ h₁ _).smul _).v933416 _, ?_⟩
  rw [point, w492462, hH, hE] at w085608
  rw [← h₂, ← mul_add]
  refine mul_le_mul_of_nonneg_left (w085608.trans_eq ?_) ϑ.2
  simp [ht, w609962]

theorem w940015 (P : Nat.Primes) (h : Function.Injective (w748927 ℚ ∘ σ))
    (h' : Function.Injective (w748927 (w637941 P) ∘ σ)) {E : v746865.w494126 A (2 * r)}
    (hE : E.tov999155 = w609962 _ h (w501155 ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.w858857 v = w100524 (σ v)) {δ : ℝ}
    (hδ : ∀ E' : w904492.v999155 (A.res P).M (2 * r), E.w540751 P E' → ∀ x : ℤ × ℤ, E'.w932892 (x.1, x.2) →
      dist (A.w420401 P (E.v892529 (v385319 x))) (E'.v892529 (x.1, x.2)) ≤ δ) (x : ℕ) (hx : ∀ v, (x : w637941 P) ≠ w748927 _ (σ v)) :
    dist (A.w420401 P (w784210 A.mass (w748927 ℚ) ϑ r (fun i => g i • z₀) σ x))
      (w784210 (A.res P).mass (w748927 _) ϑ r (fun i => g i • A.w420401 P z₀) σ x) ≤ ϑ * δ := by
  have off : ∀ v, (x : ℚ) ≠ w748927 ℚ (σ v) := fun v e => hx v (congrArg _ (Nat.cast_injective e))
  have red : E.w540751 P (w609962 _ h' (w501155 ϑ r (fun i => g i • A.w420401 P z₀) σ)) := by
    refine ⟨fun v => (hg v).symm ▸ w801456 (σ v), fun v => ?_, by rw [hE]; rfl⟩
    rw [hE]
    simp only [w609962, w501155, w582719, v746865.w006805, ← w484024, v746865.w345391]
  have key := hδ _ red (x, 1) (by simpa using w517388 h' _ hx)
  rw [w277907 _ h off, w277907 _ h' hx, v746865.w997375, v746865.w817772, w560912.w600814,
    w903466.v039638]
  refine mul_le_mul_of_nonneg_left ?_ ϑ.2
  simpa [v385319, hE] using key

end w357961.w080701.v155653
