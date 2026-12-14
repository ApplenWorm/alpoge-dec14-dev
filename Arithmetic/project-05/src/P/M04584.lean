module
public import P.M67870
public import P.M70835
public import P.M38879

@[expose] public section

noncomputable section
namespace w439130.w056610.w659653

open w351061 MvPolynomial w439130.V w439130.V.w618655

theorem w262855 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ}
    (f : Fin N → P.K) (g₀ g₁ : ℕ) (hb : w906782 g₁ P T m k f) (hfr : w461013 g₁ P m k f) :
    ∃ (g : ℕ) (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ),
      g₀ ≤ g ∧ w906782 g P T m k f ∧ w461013 g P m k f ∧ (∀ i, v992012 g (p i)) ∧
        aeval P.x q ≠ 0 ∧ ∀ i, aeval P.x q * f i = aeval P.x (p i) := by
  obtain ⟨q, p, hq, hp⟩ := w205536 P f
  choose s hs using fun i => w387994 (p i)
  have hle : ∀ i, s i ≤ ∑ j, s j := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  refine ⟨g₀ + g₁ + ∑ j, s j, q, p, by omega, w795045 (by omega) hb,
    w501049 (by omega) hfr, fun i => w586498 ((hle i).trans (Nat.le_add_left _ _)) (hs i),
    hq, hp⟩

end w439130.w056610.w659653
