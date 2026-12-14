module

public import P.M08298
public import P.M88122
public import P.M74262
public import P.M07097
public import P.M89781

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w605890

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w544095 {k : ℕ} {ν : Fin k → ℤ} {q : ℤ × ℤ} (hq : w318935 ν q) :
    (((q.1 : ℚ), (q.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
  intro h
  have h1 : (q.1 : ℚ) = 0 := congrArg Prod.fst h
  have h2 : (q.2 : ℚ) = 0 := congrArg Prod.snd h
  have e1 : q.1 = 0 := by exact_mod_cast h1
  have e2 : q.2 = 0 := by exact_mod_cast h2
  have := hq.1
  rw [e1, e2] at this
  simp at this

theorem w584371 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt w189535 : ℤ × ℤ} (w167635 : w318935 ν pt) (w575759 : w318935 ν w189535)
    (t : ℝ≥0) (R : ℕ) (z : Fin k → w889322 w Γ) (X : w131897 → Γ) :
    w225675 ((w143472 hν t R z X).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048 =
      w225675 ((w143472 hν t R z X).v565840.v892529 ((w189535.1 : ℚ), (w189535.2 : ℚ))).w219048 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  set D := w143472 hν t R z X
  have s1 := w560912.w643623 hm (D.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have s2 := w560912.w643623 hm (D.v565840.v892529 ((w189535.1 : ℚ), (w189535.2 : ℚ)))
  rw [← w904492.w569116.w439138 _ (w544095 w167635), w904492.v999155.w818702 D (w544095 w167635)] at s1
  rw [← w904492.w569116.w439138 _ (w544095 w575759), w904492.v999155.w818702 D (w544095 w575759)] at s2
  have hsq : w225675 (D.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048 ^ 2 =
      w225675 (D.v565840.v892529 ((w189535.1 : ℚ), (w189535.2 : ℚ))).w219048 ^ 2 := by rw [s1, s2]
  exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 hsq

end w920300.w502244.w605890
