import P.M92971
import P.M89610
import P.M09050
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField w955610 E291425 w930540 w077334.w618655
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace w756626

variable {σ κ K K' K'' : Type} [Field K] [Algebra w687479 K] [Field K'] [Algebra w687479 K'] [Field K''] [Algebra w687479 K''] {g g' : ℕ}
theorem v071449.mono {P : MvPolynomial σ w687479} (h : v071449 g P) (e : g ≤ g') : v071449 g' P := ⟨h.1.trans e, fun m => (h.2 m).mono e⟩
theorem w020736.v376620 {I : Ideal (MvPolynomial σ w687479)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, v071449 g P) : w020736 g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem w020736.mono {I : Ideal (MvPolynomial σ w687479)} (h : w020736 g I) (e : g ≤ g') : w020736 g' I := .v376620 h fun _ p => p.2.mono e
theorem w020736.le {I J : Ideal (MvPolynomial σ w687479)} (h : w020736 g I) (e : ∀ P ∈ I, v071449 g P → P ∈ J) : I ≤ J :=
  (le_of_eq h).trans (Ideal.span_le.2 fun P p => e P p.1 p.2)
theorem w009786.v376620 {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, totalDegree P ≤ g) : w009786 g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem w009786.mono {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} (h : w009786 g I) (e : g ≤ g') : w009786 g' I := .v376620 h fun _ p => p.2.trans e
theorem w020736.w146317 {I : Ideal (MvPolynomial σ w687479)} (h : w020736 g I) : w009786 g I := .v376620 h fun _ p => p.2.1
theorem v593690.mono {y : κ → K} {a : K} (h : v593690 y g a) (e : g ≤ g') : v593690 y g' a := h.imp fun _ p => ⟨p.1, p.2.1.trans e, p.2.2⟩
theorem w179820.mono [Fintype σ] {a : σ → K} (h : w179820 g a) (e : g ≤ g') : w179820 g' a := ⟨h.1.trans e, h.2.mono e⟩
theorem v005914.mono {w : σ → K} {a : K} (h : v005914 g w a) (e : g ≤ g') : v005914 g' w a := let ⟨p, q, a, b, c⟩ := h; ⟨p, q, a.mono e, b.mono e, c⟩
theorem w943200.v034485 {z : σ → K} {z' : σ → K'} (h : w943200 g' z z') (e : g ≤ g') : w943200 g z z' := fun P p => h P (p.mono e)
theorem w943200.symm {z : σ → K} {z' : σ → K'} (h : w943200 g z z') : w943200 g z' z := fun P p => (h P p).symm
theorem w943200.trans {z : σ → K} {z' : σ → K'} {w855427 : σ → K''} (h : w943200 g z z') (h' : w943200 g z' w855427) : w943200 g z w855427 := fun P p => (h P p).trans (h' P p)
theorem w943200.map (f : K →ₐ[w687479] K') (z : σ → K) : w943200 g z (f ∘ z) := fun P _ => by
  rw [show aeval (f ∘ z) P = f (aeval z P) from (comp_aeval_apply z f P).symm]
  exact (map_eq_zero_iff f f.injective).symm
theorem w673381.mono {S : Set (σ → K)} (h : w673381 g S) (e : g ≤ g') : w673381 g' S := fun z z' p => h z z' (p.v034485 e)
theorem w997872.v034485 {p} {z : σ → K} (h : w997872 g' p z) (e : g ≤ g') : w997872 g p z := ⟨h.1, fun P q => h.2 P (q.mono e)⟩
theorem w997872.w942729 {p} {z : σ → K} {z' : σ → K'} (h : w997872 g p z) (h' : w997872 g p z') : w943200 g z z' :=
  fun P q => ⟨fun e => h'.1 (h.2 P q e), fun e => h.1 (h'.2 P q e)⟩
theorem w997872.self (z : σ → K) : w997872 g (w001567 w687479 z) z := ⟨le_rfl, fun _ _ e => e⟩
theorem w020736.w309973 {I : Ideal (MvPolynomial σ w687479)} (h : w020736 g I) : w673381 g {z : σ → K | I ≤ w001567 w687479 z} :=
  fun _ _ s e => h.le fun P p q => (s P q).1 (e p)
theorem w734571.v034485 {O : ValuationSubring K} {O' : ValuationSubring K'} {z : σ → K} {z'} (h : w734571 g' O z O' z') (e : g ≤ g') : w734571 g O z O' z' :=
  fun P Q p q => h P Q (p.mono e) (q.mono e)
theorem w431187 {q : ℤ} (h : q.natAbs < g) : w536022 g (q : w687479) := ((w930540.v952775 _).2.2.2.2.1 q le_rfl).mono h
theorem w845910 (h : 1 ≤ g) : w536022 g (0 : w687479) := by simpa using w431187 (q := 0) h
theorem w649945 (h : 2 ≤ g) : w536022 g (1 : w687479) := by simpa using w431187 (q := 1) h
theorem w229669 {c : w687479} {m : σ →₀ ℕ} (h : 1 ≤ g) (a : w536022 g c) (b : m.degree ≤ g) : v071449 g (monomial m c) :=
  ⟨(totalDegree_monomial_le _ _).trans b, fun n => by rw [coeff_monomial]; split_ifs; exacts [a, w845910 h]⟩
theorem w907492 {c : w687479} (h : 1 ≤ g) (a : w536022 g c) : v071449 g (C c : MvPolynomial σ w687479) := w229669 h a (by simp)
theorem w542446 (h : 1 ≤ g) : v071449 g (0 : MvPolynomial σ w687479) := by simpa using w907492 (σ := σ) h (w845910 h)
theorem w959146 (h : 2 ≤ g) : v071449 g (1 : MvPolynomial σ w687479) := w907492 (by omega) (w649945 h)
theorem w913296 (h : 2 ≤ g) (i : σ) : v071449 g (X i : MvPolynomial σ w687479) := w229669 (by omega) (w649945 h) (by simp; omega)
theorem v071449.w876644 {P : MvPolynomial σ w687479} (h : v071449 g P) (o : 1 ≤ g) {f : σ → κ} (i : f.Injective) : v071449 g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases e : ∃ u : σ →₀ ℕ, u.mapDomain f = m
    · obtain ⟨u, rfl⟩ := e; rw [coeff_rename_mapDomain _ i]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u p => (e ⟨u, p⟩).elim]; exact w845910 o⟩
theorem w858610 {w : σ → K} {P} (h : v071449 g P) (o : 2 ≤ g) : v005914 g w (aeval w P) := ⟨P, 1, h, w959146 o, by simp, by simp⟩
theorem w677186 (w : σ → K) (o : 2 ≤ g) (i) : v005914 g w (w i) := by simpa using w858610 (w := w) (w913296 o i) o
end w756626
