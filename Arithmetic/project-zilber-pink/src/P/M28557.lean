import P.M36306

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w399838.w293061
open MvPolynomial w810138.w250134.w036596 w581521.H w581521.H.w933133
open w299695 hiding w172116
open w810138.w250134 hiding w497977 w482091 w311250 w013606
attribute [local irreducible] w299695.E
variable {κ L : Type} [Fintype κ] [Field L] [CharZero L] [IsAlgClosed L] {r m X Z N : ℕ} {T : Fin r → L} {ξ : Fin m → L}
  {ev : w377109 T →+* ℂ} {S : Fin m → ℂ}

theorem w466488 {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this
theorem w378180 (hX : w299695.w524132 X) : (X + 1) * X ≤ E 1 X := v357555 hX
theorem w007248 (hT : IsTranscendenceBasis ℚ T) (i : Fin m) :
    v957260 T (N * ξ i) ≤ Module.finrank (v436134 T) (IntermediateField.adjoin (v436134 T) (Set.range ξ)) := by
  have := hT.isAlgebraic_field
  have := w115248 (K := v436134 T) ξ
  have q := IntermediateField.subset_adjoin (v436134 T) _ (Set.mem_range_self (f := ξ) i)
  generalize IntermediateField.adjoin (v436134 T) (Set.range ξ) = F at *
  exact w466488 (K := v436134 T) (E := F) (F.mul_mem (F.natCast_mem N) q)
theorem w349034 (hX : w299695.w524132 X) (M : v827334 S X Z T ξ ev N) (i : Fin m) : w943200 T (N * ξ i) (E 1 X) :=
  w943200.mono (w145191 (T := T) (a := N * ξ i) (Y := X) M.basis (M.hs i) (le_trans (w007248 M.basis i) M.rank)) (w378180 hX)
theorem w176911 (M : v827334 S X Z T ξ ev N) (e : κ ≃ Fin m) (i : Fin r) : ∃ f : MvPolynomial κ ℤ, w036596.v071449 f X ∧ aeval (fun i => ξ (e i)) f = T i :=
  let ⟨f, a, b⟩ := M.poly i
  ⟨rename e.symm f, w807417 _ a, by
    rw [aeval_rename, show (fun i => ξ (e i)) ∘ e.symm = ξ from _root_.funext fun i => congrArg ξ (e.apply_symm_apply i), b]⟩
theorem w715631 {k c R : ℕ} (l : c ≤ R) (h : X ≤ E ((k + 7 + c + 2) * c) R) : E 1 X ≤ E ((k + R + 9) * (R + 1)) R := by
  have := Nat.mul_le_mul (show k + 7 + c + 2 ≤ k + R + 9 by omega) l
  refine (w689939 1 h).trans ((w579519 _ _ _).trans_le (w848451 ?_ _))
  rw [mul_add_one]; omega
theorem w234838 {k : ℕ} (hX : w299695.w524132 X) (M : v827334 S X (E (k + 7) X) T ξ ev N) {i : ℕ} (l : i ≤ k + 5) (a : L)
    (h : w943200 T a (E i (E 1 X))) : val ev a = 0 → a = 0 :=
  w658563 ((hX.E 1).E i) (w858339 M.indep (by rw [w579519, w579519]; exact w848451 (by omega) _)) a h
theorem w263466 {s : κ → ℂ} {ξ : κ → L} (hX : w299695.w524132 X) (hT : IsTranscendenceBasis ℚ T) (w314287 : 0 < N) (w966260 : N ≤ X) (r1 : r ≤ X)
    (c : Fintype.card κ ≤ X) (int : ∀ i, w943200 T (N * ξ i) X) (w455305 : ∀ i, ∃ f : MvPolynomial κ ℤ, w036596.v071449 f X ∧ aeval ξ f = T i)
    (v : (fun i => val ev (ξ i)) = s) (g : ∀ a, w943200 T a Z → val ev a = 0 → a = 0)
    (g' : ∀ a, w943200 T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) : ∃ G pt, G.n = r ∧ w551207 s G pt X Z := by
  obtain ⟨j, hj⟩ := w576080 hT ev
  subst v
  have p1 : ∀ i, (N : L) * T i ∈ (w059768 ξ).range := fun i => let ⟨f, _, b⟩ := w455305 i; mul_mem (natCast_mem _ _) ⟨f, b⟩
  have p2 : ∀ i, w943200 ξ (T i) X := fun i => by
    obtain ⟨f, a, b⟩ := w455305 i
    rw [← b]; exact w919289 hX a
  have rel : ∀ f : MvPolynomial κ ℤ, w036596.v071449 f X → aeval (fun i => val ev (ξ i)) f = 0 → aeval ξ f = 0 := fun f =>
    v233583 hX (fun a h => g' a (((h.up 1).up 1).up 1)) c w314287 w966260 int
  have alg : ∀ P : MvPolynomial κ ℂ, v071449 X P → eval (fun i => val ev (ξ i)) P = 0 → eval (fun i => j (ξ i)) P = 0 := fun P =>
    w779695 hX c w314287 w966260 int g' hj
  exact ⟨⟨r, L, j, T, ξ, N, hT, w314287, fun i => (int i).v703851, p1⟩, ev, rfl, ⟨r1, w966260⟩, int, p2, fun _ => rfl, g, rel, alg⟩

theorem w938749 : w250492 := by
  intro κ _ s k R hR c
  replace hR : w299695.w524132 R := hR
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, w517237, w253382, w933439, M⟩ := w297737 _ (k + 7) (s ∘ e.symm) R hR
  have h₀ := hR.mono w253382
  have b : 2 ^ X ≤ E 1 X := w938564 h₀ (Le.pow (j := 97) .v952775 (.v570375 le_rfl))
  have l := w253382.trans (w633640 1 X)
  have w608183 : E 1 (E 1 (E 1 (E 1 (E 1 X)))) = E 4 (E 1 X) := by simp only [w579519]
  obtain ⟨G, pt, q, g⟩ := w263466 (s := s) (ξ := fun i => ξ (e i)) (ev := ev) (h₀.E 1) M.basis M.pos (M.le.trans b) (w517237.trans (c.trans l))
    (c.trans l) (fun i => w349034 h₀ M (e i)) (fun i => (w176911 M e i).imp fun _ h => ⟨w172116 h.1 (w633640 1 X), h.2⟩)
    (_root_.funext fun i => (M.w362701 (e i)).trans (congrArg s (e.symm_apply_apply i))) (w234838 h₀ M (Nat.le_add_right k 5))
    fun a h => w234838 h₀ M (i := 4) (by omega) a (h.mono w608183.le)
  exact ⟨G, pt, _, l, w715631 c w933439, q.le.trans (w517237.trans c), g⟩

end w399838.w293061
