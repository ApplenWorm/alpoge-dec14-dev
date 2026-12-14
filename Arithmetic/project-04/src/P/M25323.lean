import P.M97399
import P.M99437
set_option autoImplicit false

namespace w740347.w821864
open IntermediateField Filter w955610 Submodule
open w196953 hiding w682062 w696482 v035323 v824674 w914087 w705646 w972588 w830746 w767388 w385141 w714109 w538605 w026662 w602770 v579169 w307622 w368206 w579552
noncomputable section
variable (k : Type) [Field k]
class w682062 (K : Type) [Field K] [Algebra k K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField k K).FG
  reg : ∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)
abbrev w696482 := ∀ (K : Type) [Field K] [Algebra k K], ℕ → ValuationSubring K
variable {k} in
structure v035323 (W : w696482 k) : Prop where
  w532367 : ∀ᶠ p in w727035, (W k p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [Algebra k K] [w682062 k K] (a : K), ∀ᶠ p in w727035, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [w682062 k K] [Algebra k K'] [w682062 k K'] (α : K →ₐ[k] K'),
    ∀ᶠ p in w727035, (W K' p).comap (α : K →+* K') = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [Algebra k K] [w682062 k K] [Algebra k K'] [w682062 k K'] [Algebra K K'] [IsScalarTower k K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], LinearIndependent (w452652 (W K p)) (w398963 (W K' p) ∘ g)
  w500014 : ∀ (K ι : Type) [Field K] [Algebra k K] [w682062 k K] [Finite ι] (z : ι → K), AlgebraicIndependent k z →
    ∀ᶠ p in w727035, ∀ [w878349 (W k p) (W K p)], AlgebraicIndependent (w452652 (W k p)) (w398963 (W K p) ∘ z)
def v824674 : Prop := ∃ W : w696482 k, v035323 W
def w914087 (P : ∀ (_ : w696482 k) (K K' : Type) [Field K] [Field K'] [Algebra k K] [w682062 k K] [Algebra k K'] [w682062 k K'] [Algebra K K'] [IsScalarTower k K K'], Prop) : Prop :=
  ∀ W : w696482 k, v035323 W → ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [w682062 k K] [Algebra k K'] [w682062 k K'] [Algebra K K'] [IsScalarTower k K K'], P W K K'
def w705646 : Prop := w914087 k fun W K K' _ _ _ _ _ _ _ _ => (∀ᶠ p in w727035, Nonempty (w878349 (W K p) (W K' p)) ∧ CharP (w452652 (W K p)) p ∧ PerfectField (w452652 (W k p))) ∧
  (∀ p [w878349 (W K p) (W K' p)] U a, a ∈ w199037 (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ w398963 _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], w199037 (W K p) (W K' p) (span K s) = span _ (w398963 _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (w452652 (W K p)) (w398963 (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], w199037 (W K p) (W K' p) (U * U') = w199037 _ _ U * w199037 _ _ U' ∧
    w199037 (W K p) (W K' p) (U ⊔ U') = w199037 _ _ U ⊔ w199037 _ _ U' ∧ (w199037 (W K p) (W K' p) U ≤ w199037 _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in w727035, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (w398963 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ w398963 (W K' p) g' = w398963 _ g)
def w972588 : Prop := w914087 k fun W K K' _ _ _ _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)],
    Module.finrank (w452652 (W K p)) (w452652 (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (w452652 (W K p)) _ (w398963 (W K' p) a) = w398963 _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, w196953 (k := k) z D → ∀ᶠ p in w727035, ∀ [w878349 (W k p) (W K p)],
    ∃ D', w196953 (k := w452652 (W k p)) (w398963 (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (w398963 _ a) = w398963 _ (D i a)
def w830746 : Prop := ∀ W : w696482 k, v035323 W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [w682062 k Ω] [Algebra k Y] [w682062 k Y] [Algebra k R] [w682062 k R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : w224615 ν Ω Y R), S.v364617 k → S.v359527 a n e → ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)] [w878349 (W Ω p) (W Y p)] [w878349 (W Y p) (W R p)]
    [w878349 (W k p) (W Ω p)] [w878349 (W k p) (W Y p)] [w878349 (W k p) (W R p)], ∃ S' : w224615 ν (w452652 (W Ω p)) (w452652 (W Y p)) (w452652 (W R p)),
      S'.v364617 (w452652 (W k p)) ∧ S'.v359527 a n e ∧ S'.t = w398963 _ ∘ S.t ∧ S'.y = w398963 _ ∘ S.y ∧ S'.x = w398963 _ ∘ S.x ∧ S'.E n a = w199037 _ _ (S.E n a)

section
variable {k} {L σ : Type} [Field L] [Algebra k L] [w682062 k L] [Fintype σ] [DecidableEq σ]
def w767388 (W : w696482 k) (z : σ → L) (s : ℕ) (G : Submodule k L) (I : Finset ℕ) (H : ℕ → Submodule k L) (U : Set L) : Prop :=
  ∀ᶠ p in w727035, ∀ [w878349 (W k p) (W L p)] C, w033648 p (w398963 (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ w199037 (W k p) (W L p) G ^ j * w199037 _ _ (H r), C g ∈ w398963 (W L p) '' U
variable (k) in
def w385141 {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over k O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def w714109 (P : ∀ {L σ : Type} [Field L] [Algebra k L] [w682062 k L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule k L → Finset ℕ → (ℕ → Submodule k L) →
    (Set L → Prop) → Prop) : Prop := ∀ W : w696482 k, v035323 W → ∀ (L σ : Type) [Field L] [Algebra k L] [w682062 k L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  w196953 (k := k) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (w767388 W z s G I H)
def w538605 : Prop := w714109 k fun {L _ _ _ _ _ _} _ _ _ _ _ w161820 => ∃ M : Submodule k L, M.FG ∧ w161820 M
def w026662 : Prop := w714109 k fun {L _ _ _ _ _ _} z s G I H w161820 => ∀ (M : Submodule k L) O u i D (w : L), M.FG → w161820 M → w196953 (k := k) u D → w385141 k O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * v511422 D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * v511422 D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, w161820 M'
def w602770 : Prop := w714109 k fun {L _ _ _ _ _ _} _ _ _ _ _ w161820 => ∀ (M : Submodule k L) (Ω : Type) [Field Ω] [Algebra k Ω] [w682062 k Ω] [Algebra Ω L] [IsScalarTower k Ω L] (U : Submodule Ω L),
  M.FG → U.FG → w161820 M → w161820 U → w161820 (M ∩ U)
def v579169 : Prop := ∀ (L σ : Type) [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, w196953 (k := k) u D → w385141 k O u i →
  O.valuation (v511422 D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (v511422 D z * u i) < 1)
def w307622 : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [w682062 k Ω] [Algebra k Y] [w682062 k Y] [Algebra k R] [w682062 k R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : w224615 ν Ω Y R), S.v364617 k → S.v359527 a n e → ∀ (L : Type) [Field L] [Algebra k L] [w682062 k L] [Algebra Ω L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, w196953 (k := k) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over k O → (∀ j, algebraMap Ω R (b j) ∈ O) → w874281 O S.x ^ s ≤ w874281 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, w196953 (k := k) u D → w385141 k O u i →
    O.valuation (g * v511422 D (S.Z ι) * u i) ^ s < max 1 (w874281 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, w874281 O (ι j ∘ X) ^ a
def w368206 : Prop := w673941 → w275580 → w283504 → v824674 k → w705646 k → w972588 k → w830746 k → w538605 k → w026662 k → w602770 k → v579169 k → w307622 k
def w779472 (Ω L : Type) [Field Ω] [Field L] [CharZero L] [Algebra Ω L] : Prop := ∀ a : L, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField Ω L)
def w230530 : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [CharZero Ω] [CharZero Y] [CharZero R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : w224615 ν Ω Y R), w779472 Ω Y → w779472 Ω R → S.v364617 ℚ → S.v359527 a n e → ∀ (L : Type) [Field L] [CharZero L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), w779472 Ω L → (∃ D, w196953 (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → w874281 O S.x ^ s ≤ w874281 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, w196953 (k := ℚ) u D → w196953.w385141 O u i →
    O.valuation (g * v511422 D (S.Z ι) * u i) ^ s < max 1 (w874281 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, w874281 O (ι j ∘ X) ^ a
def w262921 : Prop := (∀ (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k], w307622 k) → w230530
def w579552 : Prop := w383877 → w230530 → S.w884680

end
end w740347.w821864
