module
public import P.M84485
public import P.M24525
public import P.M54223
public import P.M67234
public import P.M56287
public import P.M88496
public import P.M63309

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {G : ℕ → ℕ} {s : w119141} {d b : ℕ} {Ω : Type}

theorem w936449.w841495.w413399 (hG : w767388 G) (hT : w177396) (hs : s.w841495 b) (hd : d ≤ b)
    {V : w936449 s d Ω} (hV : V.w841495 b) :
    ∃ W : w084521 hT s d Ω, W.tow936449 = V ∧ W.w841495 (w126701^[6] G b) := by
  have w917417 : b ≤ w126701^[5] G b := hG.w150563 5 le_rfl
  have key : ∀ (k : v413650 s.σ.g) (o : Ω), ∃ (f : Fin (w406514 s.σ.g k.1) → (V.X o).K)
      (lam : Fin (w406514 s.σ.g k.1) → ℝ),
      w707386 ((V.X o).w404988 k.1) (((V.C o).w215121 hT).v922057 ((V.X o).w404988 k.1) k.1)
        (((V.C o).w215121 hT).norm s.w387067 k.1)
        ((w126701^[5] G (w126701^[5] G b) : ℕ) * ((discr (V.X o).F).natAbs : ℝ) ^ w126701^[5] G (w126701^[5] G b)) f lam ∧
      ∀ a, (V.X o).w854440 (V.J o) (V.e o) (V.w623496 s.σ.w827718) k.1 (w126701^[5] G (w126701^[5] G b)) (f a) ∧
        0 < lam a ∧ |Real.log (lam a)| ≤ (w126701^[5] G (w126701^[5] G b) : ℕ) * V.J o := fun k o =>
    (hV.v607845 hG hs hd o).w417423 hG (hs.mono w917417) hT (hd.trans w917417) (V.v634792 o)
      (V.size_le o) k
  choose f lam hf using key
  have hL : w126701^[5] G (w126701^[5] G b) ≤ w126701^[6] G b := by
    have h1 := hG.w970934 (i := 1) (k := 5) (l := 5) (b := b)
      (x := w126701^[5] G ((w126701^[5] G)^[1] b)) le_rfl le_rfl
    rw [Function.iterate_one] at h1
    exact hG.w219179 (k := 5) (n := 1 + 1) (by norm_num) h1
  generalize w126701^[5] G (w126701^[5] G b) = L at hf hL
  refine ⟨{ tow936449 := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            w630835 := L
            w946033 := (L : ℝ)
            reduced := fun o k => (hf k o).1
            bounded := fun i => w545802 fun o => ((hf i.1 o).2 i.2).1
            w885716 := fun o i => ((hf i.1 o).2 i.2).2.1
            w205103 := fun o i => ((hf i.1 o).2 i.2).2.2 }, rfl, ?_⟩
  exact ⟨hV.mono (hG.w150563 6 le_rfl), fun o i => ((hf i.1 o).2 i.2).1.mono hL, hL, Nat.cast_le.2 hL⟩

end w439130.w250134
