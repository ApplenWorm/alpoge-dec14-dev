import P.M72022
set_option autoImplicit false

namespace w740347.w196953
open IntermediateField Filter w955610 Submodule
noncomputable section
section
variable {k K L σ : Type} [Field k] [Field K] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ]
structure w196953 (z : σ → L) (D : σ → Derivation k L L) : Prop where
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
  ind : AlgebraicIndependent k z
  fin : FiniteDimensional (adjoin k (Set.range z)) L
  sep : Algebra.IsSeparable (adjoin k (Set.range z)) L
def v511422 (D : σ → Derivation k L L) (h : σ → L) : L := (Matrix.of fun a b => D a (h b)).det
def w081230 (α : K →+* L) (g : L) : K := letI := α.toAlgebra; Algebra.trace K L g
structure w033648 (p : ℕ) (z : σ → L) (C : L →+ L) : Prop where
  gen : ∀ g, ∃ h : (σ → Fin p) → L, g = ∑ α, h α ^ p * ∏ i, z i ^ (α i).1
  lin : ∀ a b, C (a ^ p * b) = a * C b
  mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0
end
def w335149 (P : ∀ (_ : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ], (σ → L) → (σ → Derivation k L L) → Prop) :
    Prop := ∀ (p : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] [CharP k p] [PerfectField k] z D,
  p.Prime → w196953 z D → P p k L σ z D
def w673941 : Prop := w335149 fun p _ _ _ _ _ _ _ _ z _ => ∃ C, w033648 p z C
def w492923 : Prop := w335149 fun p _ _ _ _ _ _ _ _ z D => ∀ C h, w033648 p z C → v511422 D h ≠ 0 → ∃ C', w033648 p h C' ∧ ∀ g, C (g * v511422 D h) = C' g * v511422 D h
def w631695 : Prop := ∀ (p : ℕ) (K L σ : Type) [Field K] [Field L] [Fintype σ] [DecidableEq σ] [CharP K p] (α : K →+* L) (z : σ → K) C C',
  p.Prime → w033648 p z C → w033648 p (α ∘ z) C' → (∀ a, C' (α a) = α (C a)) ∧ ∀ g, w081230 α (C' g) = C (w081230 α g)

structure w536022 where (q κ M δ c d D : ℕ)
structure w224615 (ν : w536022) (Ω Y R : Type) [Field Ω] [Field R] [Algebra Ω R] where
  t : Fin ν.q → Ω
  y : Fin ν.κ → Y
  x : Fin (ν.M + 1) → R
  m : Fin ν.D → R
  φ : R →ₐ[Ω] R
  lam : R
  τ : R →ₗ[Ω] R
namespace w224615
variable {ν : w536022} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : w224615 ν Ω Y R)
def V : Submodule Ω R := span Ω (Set.range S.x)
def P : Submodule Ω R := span Ω (insert 1 (Set.range (algebraMap Y R ∘ S.y)))
def w760416 : Submodule Ω R := span Ω (Set.range fun i => S.lam * S.φ (S.x i))
def z : Fin ν.q ⊕ Fin ν.κ → R := algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y
def T (a : ℕ) : R →ₗ[Ω] R := S.τ ∘ₗ LinearMap.mulLeft Ω (S.lam⁻¹ ^ a)
def E : ℕ → ℕ → Submodule Ω R
  | 0, a => S.V ^ (a - (ν.κ + 1))
  | n + 1, a => S.V ^ (a - (ν.κ + 1)) ⊔ (E n (a * ν.δ)).map (S.T a)
structure v364617 (k : Type) [Field k] [Algebra k Ω] [Algebra k Y] [Algebra k R] : Prop where
  tow : IsScalarTower Ω Y R ∧ IsScalarTower k Ω Y ∧ IsScalarTower k Y R
  two : 2 ≤ ν.δ
  fr : (∃ D, w196953 (k := k) S.t D) ∧ (∃ D, w196953 (k := k) (Sum.elim (algebraMap Ω Y ∘ S.t) S.y) D) ∧
    ∃ D, w196953 (k := k) S.z D ∧ v511422 D (S.φ ∘ S.z) ≠ 0 ∧ ∀ g, S.τ g = w081230 (S.φ : R →+* R) (g / v511422 D (S.φ ∘ S.z))
  lin : insert 1 (Set.range (algebraMap Y R ∘ S.y)) ⊆ span k (Set.range S.x)
  top : adjoin Ω (Set.range S.y) = ⊤
  bas : LinearIndependent Y S.m ∧ span Y (Set.range S.m) = ⊤ ∧ ∀ l, S.m l ∈ S.V ^ ν.d
  int : S.V ^ (ν.c + 1) ≤ S.P * S.V ^ ν.c ∧ ∀ j ≤ ν.c, ∀ g ∈ S.V ^ j, algebraMap Y R (Algebra.trace Y R g) ∈ S.P ^ j
  w455305 : S.lam ≠ 0 ∧ S.τ ≠ 0 ∧ S.w760416 ≤ S.V ^ ν.δ ∧ S.V ^ (ν.c + ν.δ) ≤ S.w760416 * S.V ^ ν.c
structure v359527 (a n e : ℕ) : Prop where
  le : ν.κ + 1 ≤ a
  w006465 : ∀ j ≤ ν.c, (S.V ^ ((a + j) * ν.δ - a) * S.E n a).map (S.T (a + j)) ≤ S.V ^ j * S.E n a
  del : ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧ ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1))
variable {L : Type} [Field L] [Algebra Ω L] {m : ℕ} (ι : Fin m → R →ₐ[Ω] L)
def Z : Fin ν.q ⊕ Fin m × Fin ν.κ → L := Sum.elim (algebraMap Ω L ∘ S.t) fun i => ι i.1 (algebraMap Y R (S.y i.2))
variable (k : Type) [Field k] [Algebra k L]
def G {l : ℕ} (X : Fin l → R) (j j' : ℕ) : Submodule k L :=
  span k (insert 1 (Set.range (algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span k (Set.range (ι i ∘ X)) ^ j'
end w224615
def w159674 (ν : w536022) (k : Type) [Field k] (P : ∀ {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
    [Algebra k Ω], w224615 ν Ω Y R → Prop) : Prop := ∀ (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  [Algebra k Ω] [Algebra k Y] [Algebra k R] (S : w224615 ν Ω Y R), S.v364617 k → P S
def w383877 : Prop := ∀ ν, w159674 ν ℚ fun S => ∃ a n e, S.v359527 a n e ∧ S.v359527 (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a
def v542217 {ν : w536022} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : w224615 ν Ω Y R) (p a n : ℕ) :
    Prop := ∀ C, w033648 p S.z C → (∀ g ∈ S.V ^ (a * p - (ν.κ + 1)), C g ∈ S.E n a) ∧ ∀ h ∈ S.E n a,
  ∃ g ∈ S.V ^ (a * p - (ν.κ + 1)), ∀ c : Ω, C (c • g) = C (c • ∏ i, algebraMap Y R (S.y i) ^ (p - 1)) * h
def w275580 : Prop := ∀ ν a n e, ∀ᶠ p in atTop, p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k],
  w159674 ν k fun S => S.v359527 a n e → v542217 S p a n
def w283504 : Prop := ∀ ν (p a n : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k], w159674 ν k fun {Ω _ R _ _ _ _ _ _ _} S =>
  v542217 S p a n → ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R)
    (s c j r : ℕ) C, w033648 p (S.Z ι) C → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → p = s * j + r → c + ν.κ + 1 ≤ a * r →
      span Ω (C '' (S.G ι k X (ν.q * s) a ^ j * S.G ι k S.x (ν.q * r) (a * r - (ν.κ + 1)) :)) = ∏ i, (S.E n a).map (ι i).toLinearMap

section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) (W' : ValuationSubring K')
def w452652 : Type := IsLocalRing.ResidueField W
instance : Field (w452652 W) := inferInstanceAs (Field (IsLocalRing.ResidueField W))
open Classical in
def w398963 (a : K) : w452652 W := if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0
def w139207 (α : K →+* K') (β : w452652 W →+* w452652 W') : Prop := W'.comap α = W ∧ ∀ a, β (w398963 W a) = w398963 W' (α a)
class w878349 [Algebra K K'] where
  β : w452652 W →+* w452652 W'
  w221899 : w139207 W W' (algebraMap K K') β
instance [Algebra K K'] [o : w878349 W W'] : Algebra (w452652 W) (w452652 W') := o.β.toAlgebra
def w199037 [Algebra K K'] [w878349 W W'] (U : Submodule K K') : Submodule (w452652 W) (w452652 W') := span _ (w398963 W' '' U)
variable (K) in
class w682062 : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
  reg : ∀ a : K, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ K)
end
def w727035 : Filter ℕ := atTop ⊓ principal {p | p.Prime}
abbrev w696482 := ∀ (K : Type) [Field K], ℕ → ValuationSubring K
structure v035323 (W : w696482) : Prop where
  w532367 : ∀ᶠ p in w727035, (W ℚ p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [w682062 K] (a : K), ∀ᶠ p in w727035, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [w682062 K] [w682062 K'] (α : K →+* K'), ∀ᶠ p in w727035, (W K' p).comap α = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [w682062 K] [w682062 K'] [Algebra K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], LinearIndependent (w452652 (W K p)) (w398963 (W K' p) ∘ g)
  w500014 : ∀ (K ι : Type) [Field K] [w682062 K] [Finite ι] (z : ι → K), AlgebraicIndependent ℚ z →
    ∀ᶠ p in w727035, ∀ [w878349 (W ℚ p) (W K p)], AlgebraicIndependent (w452652 (W ℚ p)) (w398963 (W K p) ∘ z)
def v824674 : Prop := ∃ W, v035323 W
def w914087 (P : ∀ (_ : w696482) (K K' : Type) [Field K] [Field K'] [w682062 K] [w682062 K'] [Algebra K K'], Prop) : Prop :=
  ∀ W, v035323 W → ∀ (K K' : Type) [Field K] [Field K'] [w682062 K] [w682062 K'] [Algebra K K'], P W K K'
def w705646 : Prop := w914087 fun W K K' _ _ _ _ _ => (∀ᶠ p in w727035, Nonempty (w878349 (W K p) (W K' p)) ∧ CharP (w452652 (W K p)) p ∧ PerfectField (w452652 (W ℚ p))) ∧
  (∀ p [w878349 (W K p) (W K' p)] U a, a ∈ w199037 (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ w398963 _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], w199037 (W K p) (W K' p) (span K s) = span _ (w398963 _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (w452652 (W K p)) (w398963 (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], w199037 (W K p) (W K' p) (U * U') = w199037 _ _ U * w199037 _ _ U' ∧
    w199037 (W K p) (W K' p) (U ⊔ U') = w199037 _ _ U ⊔ w199037 _ _ U' ∧ (w199037 (W K p) (W K' p) U ≤ w199037 _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in w727035, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (w398963 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ w398963 (W K' p) g' = w398963 _ g)
def w972588 : Prop := w914087 fun W K K' _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)],
    Module.finrank (w452652 (W K p)) (w452652 (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (w452652 (W K p)) _ (w398963 (W K' p) a) = w398963 _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, w196953 (k := ℚ) z D → ∀ᶠ p in w727035, ∀ [w878349 (W ℚ p) (W K p)],
    ∃ D', w196953 (k := w452652 (W ℚ p)) (w398963 (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (w398963 _ a) = w398963 _ (D i a)
def w830746 : Prop := ∀ W, v035323 W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [w682062 Ω] [w682062 Y] [w682062 R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : w224615 ν Ω Y R), S.v364617 ℚ → S.v359527 a n e → ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)] [w878349 (W Ω p) (W Y p)] [w878349 (W Y p) (W R p)]
    [w878349 (W ℚ p) (W Ω p)] [w878349 (W ℚ p) (W Y p)] [w878349 (W ℚ p) (W R p)], ∃ S' : w224615 ν (w452652 (W Ω p)) (w452652 (W Y p)) (w452652 (W R p)),
      S'.v364617 (w452652 (W ℚ p)) ∧ S'.v359527 a n e ∧ S'.t = w398963 _ ∘ S.t ∧ S'.y = w398963 _ ∘ S.y ∧ S'.x = w398963 _ ∘ S.x ∧ S'.E n a = w199037 _ _ (S.E n a)

section
variable {L σ : Type} [Field L] [w682062 L] [Fintype σ] [DecidableEq σ]
def w767388 (W : w696482) (z : σ → L) (s : ℕ) (G : Submodule ℚ L) (I : Finset ℕ) (H : ℕ → Submodule ℚ L) (U : Set L) : Prop :=
  ∀ᶠ p in w727035, ∀ [w878349 (W ℚ p) (W L p)] C, w033648 p (w398963 (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ w199037 (W ℚ p) (W L p) G ^ j * w199037 _ _ (H r), C g ∈ w398963 (W L p) '' U
def w385141 {L σ : Type} [Field L] [CharZero L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over ℚ O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} ℚ, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def w714109 (P : ∀ {L σ : Type} [Field L] [w682062 L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule ℚ L → Finset ℕ → (ℕ → Submodule ℚ L) →
    (Set L → Prop) → Prop) : Prop := ∀ W, v035323 W → ∀ (L σ : Type) [Field L] [w682062 L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  w196953 (k := ℚ) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (w767388 W z s G I H)
def w538605 : Prop := w714109 fun {L _ _ _ _ _} _ _ _ _ _ w161820 => ∃ M : Submodule ℚ L, M.FG ∧ w161820 M
def w026662 : Prop := w714109 fun {L _ _ _ _ _} z s G I H w161820 => ∀ (M : Submodule ℚ L) O u i D (w : L), M.FG → w161820 M → w196953 (k := ℚ) u D → w385141 O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * v511422 D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * v511422 D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, w161820 M'
def w602770 : Prop := w714109 fun {L _ _ _ _ _} _ _ _ _ _ w161820 => ∀ (M : Submodule ℚ L) (Ω : Type) [Field Ω] [w682062 Ω] [Algebra Ω L] (U : Submodule Ω L),
  M.FG → U.FG → w161820 M → w161820 U → w161820 (M ∩ U)
def v579169 : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, w196953 (k := ℚ) u D → w385141 O u i →
  O.valuation (v511422 D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (v511422 D z * u i) < 1)
def w307622 : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [w682062 Ω] [w682062 Y] [w682062 R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : w224615 ν Ω Y R), S.v364617 ℚ → S.v359527 a n e → ∀ (L : Type) [Field L] [w682062 L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, w196953 (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → w874281 O S.x ^ s ≤ w874281 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, w196953 (k := ℚ) u D → w385141 O u i →
    O.valuation (g * v511422 D (S.Z ι) * u i) ^ s < max 1 (w874281 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, w874281 O (ι j ∘ X) ^ a
def w368206 : Prop := w673941 → w275580 → w283504 → v824674 → w705646 → w972588 → w830746 → w538605 → w026662 → w602770 → v579169 → w307622
def w579552 : Prop := w383877 → w307622 → w884680

end
end w740347.w196953
