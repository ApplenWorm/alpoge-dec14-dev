import P.M14996
import P.M65297
import P.M21381
import P.M39741
import P.M69435

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w089526
open w357961 w439130 w439130.E w357961.w560388.w846893 MvPolynomial

private theorem w826001 {ι κ φ : Type} {n p : ℕ} [Fact p.Prime] {K : Type} [Field K] {k : ℕ}
    {r : w300491 p κ (v129527 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → v129527 K fun _ : ι => n} :
    Monotone (null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem w618697 {α : Type} {q p n : ℕ} (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q)
    (y : α → ℤ) (e : α → ℕ) : ∃ w : α → ℤ, w093809 q ((p : ℤ) ^ n) y e w := by
  have hc : IsCoprime (q : ℤ) p := (Nat.isCoprime_iff_coprime.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpq (by exact_mod_cast h))).symm
  choose a b hab using fun l => (hc.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem w695963 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {w993658 : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (w513829 : 0 < J) (hC : w949381.w776062 s k w993658 J z ρ u g τ γ)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (w225853 : ∀ z', w093809 q ((p : ℤ) ^ n) (w797591 n k q J z u)
        (w706992 n k q J τ z u) z' →
      w949381.w071004 n s (w871630 k) p z' (w290052 n k τ ρ u)
        (fun j f => X (w495231 s j f)) g (w468229 n k τ u) (w172225 k γ)) :
    w949381.w071004 n s k p z ρ u g τ γ := by
  obtain ⟨z', hz'⟩ := w618697 (n := n) Fact.out hpq (w797591 n k q J z u)
    (w706992 n k q J τ z u)
  suffices ∀ j ≤ s, ∀ P ∈ null p (w080701.w702044 p) n k (w630725 p n ρ) τ γ
      (w848890 p n u g) j, ev (w080701.w702044 p) (fun _ : ι => n) (w664217 p (w080701.w702044 p) z) P = 0
    from this s le_rfl
  intro j
  induction j with
  | zero => rintro - P hP; rw [(Submodule.mem_bot _).1 hP, map_zero]
  | succ j ih =>
    intro hj P hP
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hP
    rw [map_add, ih (by omega) a ha, zero_add]
    obtain ⟨hle, w532567⟩ := w310326 hn hι hκ hφ hnk hs w513829 hC p
      (by omega) hb
    exact w729798 k hn J z u τ hpq _ hle hz'
      (w225853 z' hz' _ (w826001 (by omega : j + 1 ≤ s) w532567))

end w403962.w089526
