module
public import P.M30805
public import P.M75558

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, w523590 (k o) (K o)] {σ : v088177}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.w380327 → B[X][Y]}

namespace w609803

abbrev w328975 (β : w609803 σ) : Type :=
  Fin 2 ⊕ Unit ⊕ Fin β.r ⊕ Fin 3 × Fin β.r × Fin (σ.w095456 * β.d)

def w776222 (β : w609803 σ) : β.w328975 → σ.w380327
  | .inl j => σ.inf j
  | .inr (.inl _) => β.eta
  | .inr (.inr (.inl i)) => β.w610401 i
  | .inr (.inr (.inr (j, i, e))) => ![β.top i e, β.bot i e, β.w129921 i e] j

structure w153885 (β : w609803 σ) : Prop where
  injective : Function.Injective β.w776222
  ne : ∀ c j l, β.w776222 l ≠ σ.s c j

theorem w144128 (β : w609803 σ) (hβ : β.w885911) (w243059 : β.w153885) (h : σ.w983577 ev ξ υ G N)
    (hB : v140110 ev) (hN : ∀ s, w856334 (σ.wt s * σ.w095456 ^ 2) (N s)) {π : B[X]} (hπ : π.coeff β.d = 1)
    (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : w188832 ev ξ π a) :
    ∃ (x : σ.w420227 → B) (y : β.w204133 → B), v088177.Core x ∧ v782116 y x ∧ v088177.w399135 x = G ∧
      (∀ s, s ∉ Set.range β.w776222 → v088177.w872776 x s = N s) ∧ w270279 y = π ∧ w527508 y = a ∧
      σ.w983577 ev ξ υ (v088177.w399135 x) (v088177.w872776 x) := by
  classical
  obtain ⟨u, hu, w172573⟩ := h.w078645 hB
  obtain ⟨η, T, D, E, A, hη, hT, hD, hE, hA, w985724, hfac, w358853⟩ := β.w829844 hβ h hB hπ hd ha
  let val : β.w328975 → B[X][Y] := fun
    | .inl j => u j
    | .inr (.inl _) => η
    | .inr (.inr (.inl i)) => A i
    | .inr (.inr (.inr (j, i, e))) => ![T i e, D i e, E i e] j
  have w107972 : ∀ l, σ.w086522 ev ξ υ G (σ.wt (β.w776222 l)) (val l) := by
    rintro (j | _ | i | ⟨j, i, e⟩)
    · rw [w776222, σ.w569330 j]
      exact hu j
    · exact hη
    · exact hA i
    · fin_cases j
      exacts [hT i e, hD i e, hE i e]
  set N' := Function.extend β.w776222 val N with hN'
  have w879942 : ∀ l, N' (β.w776222 l) = val l := fun l => w243059.injective.extend_apply _ _ l
  have w114914 : ∀ s, s ∉ Set.range β.w776222 → N' s = N s := fun s hs => Function.extend_apply' _ _ _ hs
  have w679712 : ∀ c j, N' (σ.s c j) = N (σ.s c j) := fun c j =>
    w114914 _ fun ⟨l, hl⟩ => w243059.ne c j l hl
  have w737373 : σ.w983577 ev ξ υ G N' := by
    intro o
    refine (h o).congr (fun c j => by rw [w679712]) fun s => ?_
    by_cases hs : s ∈ Set.range β.w776222
    · obtain ⟨l, rfl⟩ := hs
      simp only [v088177.w000012, w879942]
      exact (w107972 l).2 o
    · simp only [v088177.w000012, w114914 s hs]
      exact (h o).mem s
  have w795580 : ∀ s, w856334 (σ.wt s * σ.w095456 ^ 2) (N' s) := by
    intro s
    by_cases hs : s ∈ Set.range β.w776222
    · obtain ⟨l, rfl⟩ := hs
      rw [w879942]
      exact (w107972 l).1
    · rw [w114914 s hs]
      exact hN s
  have w519650 : ∀ j, N' (σ.inf j) = u j := fun j => w879942 (.inl j)
  have hinf : σ.w762517 G N' := by
    simp only [v088177.w762517, w679712, w519650]
    exact w172573
  obtain ⟨x, hx, w895189, w254376⟩ := w737373.w483252 hB w795580 hinf
  have hinv : ∀ i j, i ≠ j → ∃ b', (a i - a j) * b' = 1 := fun i j hij =>
    hB.v020430 fun o => by
      rw [map_sub]
      exact sub_ne_zero.2 fun e => hij ((ha o).1 e)
  choose! inv hinv using hinv
  let y : β.w204133 → B := fun
    | .coeff j => π.coeff j
    | .value i => a i
    | .inverse i j => inv i j
  have w724196 : w270279 y = π := by
    change X ^ β.d + ∑ j : Fin β.d, monomial j.val (π.coeff j) = π
    conv_rhs => rw [π.as_sum_range' (β.d + 1) (Nat.lt_succ_of_le hd)]
    rw [Finset.sum_range_succ, hπ, ← X_pow_eq_monomial, add_comm,
      Fin.sum_univ_eq_sum_range (fun j => monomial j (π.coeff j))]
  have w012739 : w527508 y = a := rfl
  have w972228 : N' β.eta = η := w879942 (.inr (.inl ()))
  have htop : ∀ i e, N' (β.top i e) = T i e := fun i e => w879942 (.inr (.inr (.inr (0, i, e))))
  have hbot : ∀ i e, N' (β.bot i e) = D i e := fun i e => w879942 (.inr (.inr (.inr (1, i, e))))
  have w510651 : ∀ i e, N' (β.w129921 i e) = E i e := fun i e => w879942 (.inr (.inr (.inr (2, i, e))))
  have w758589 : ∀ i, N' (β.w610401 i) = A i := fun i => w879942 (.inr (.inr (.inl i)))
  refine ⟨x, y, hx, ⟨?_, fun i j hij => hinv i j hij⟩, w895189, fun s hs => ?_, w724196, w012739, ?_⟩
  · change β.v359278 (v088177.w399135 x σ.w827718) (v088177.w872776 x) (w270279 y) (w527508 y)
    rw [w895189, w254376, w724196, w012739]
    refine ⟨?_, fun i e => ?_, fun i => ?_⟩
    · rw [w679712, w972228]
      exact w985724
    · rw [htop, hbot, w972228]
      exact hfac i e
    · simp only [w679712, w758589, w510651, htop, hbot]
      exact w358853 i
  · rw [w254376]
    exact w114914 s hs
  · rw [w895189, w254376]
    exact w737373

end w609803

end w439130.w250134
