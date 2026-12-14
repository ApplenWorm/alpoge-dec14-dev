module
public import P.M10593
public import P.M03936
public import P.M51495
public import P.M64960
public import P.M54858

@[expose] public section

noncomputable section
namespace w387988.w430892.w192698
open NumberField MvPolynomial
variable (S : w192698) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

instance : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
instance : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective

theorem w255103 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.v294081 K × S.G.v294081 L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.v753664 (fun l => i (z l)) ∧ p.v753664 fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  exact w382609.w255103 S i hi φ

theorem w743429 {P : S.G.v294081 K} {p : S.G.v294081 L} (h : P.w440010 S.E p) (n : ℤ) :
    (n • P).w440010 S.E (n • p) := by
  exact w382609.w743429 S h n

theorem w223748 (P : S.G.v294081 K) (δ : S.G.v294081 L) :
    S.w785189 (S.w213036 P) δ ↔ P.w440010 S.E δ := by
  exact w382609.w223748 S P δ

theorem w057218 (P : S.G.v294081 K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.v294081 K₀),
    S.v129616 P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  exact w382609.w057218 S P

theorem v129616.w477668 {P : S.G.v294081 K} (h : S.v129616 P) {ξ b} (hξ : P.v753664 ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  exact w382609.v129616.w477668 S h hξ

theorem w052213 (f : K →ₐ[S.E] L) (P : S.G.v294081 K) :
    S.w213036 (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.w213036 P := by
  exact w382609.w052213 S f P

theorem v129616.w026673 {P : S.G.v294081 K} (h : S.v129616 P) {Q : S.G.v294081 L} (hPQ : P.w440010 S.E Q)
    (hQP : Q.w440010 S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  exact w382609.v129616.w026673 S h hPQ hQP

theorem w594019 (P : S.G.v294081 K) (b : S.G.v294081 S.E) :
    b ∈ S.w885065 P ↔ ∀ p ∈ S.w213036 P, p + b ∈ S.w213036 P := by
  exact w686111.w594019 S P b

theorem v129616.w428862 {P : S.G.v294081 K} (h : S.v129616 P) :
    ∃ τ : Multiplicative (S.w885065 P) →* (K ≃ₐ[S.E] K), ∀ b : S.w885065 P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  exact w686111.v129616.w428862 S h

theorem _root_.w387988.w430892.v140306.v938846 {A M X : Type} [AddCommGroup A] [Group M] [MulAction M X]
    {H : AddSubgroup A} (hH : v140306 H) (τ : Multiplicative H →* M) {x : X}
    (hx : (Set.range fun b => τ b • x).Finite) (b : Multiplicative H) : τ b • x = x := by
  exact w323587.w166864 hH τ hx b

theorem w775851 (D : Derivation S.E K K) (c : S.G.v294081 S.E) : S.w911943 D (S.const K c) = 0 := by
  exact w427334.w775851 S D c

theorem w252547 (f : K →ₐ[S.E] L) {n : Type} [Finite n] (P : n → S.G.v294081 K) (v : n → Fin S.ω.g → L) :
    (∃ D : Derivation S.E L L, ∀ i, S.w911943 D (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) = v i) ↔
      v ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) i a => f (S.w911943 D (P i) a)) := by
  exact w427334.w252547 S f P v

theorem w791428 (f : K →ₐ[S.E] L) (P : S.G.v294081 K) (v : Fin S.ω.g → S.E) :
    (∃ D : Derivation S.E L L, S.w911943 D (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
      fun a => algebraMap S.E L (v a)) ↔ ∃ D : Derivation S.E K K, S.w911943 D P = fun a => algebraMap S.E K (v a) := by
  exact w427334.w791428 S f P v

theorem w308571 (P : S.G.v294081 K) : ∃ (m p : ℕ) (e : Fin m → Fin S.ω.g → S.E)
    (lam : Fin p → Fin S.ω.g → S.E), LinearIndependent S.E e ∧
      (∀ v, (∃ D, S.w911943 D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e)) ∧
      ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
        v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
  exact w427334.w308571 S P

theorem w963817 (σ τ : S.E ≃ₐ[S.k] S.E) : S.v089970 (σ * τ) = S.v089970 σ * S.v089970 τ := by
  exact w323587.w963817 S σ τ

theorem v834731 : S.v089970 1 = 1 := by
  exact w323587.v834731 S

theorem w816453 (σ : S.E ≃ₐ[S.k] S.E) (p : S.G.v294081 S.E) : ∃ j : ℕ, j ≠ 0 ∧ (S.v089970 σ ^ j) p = p := by
  exact w323587.w816453 S σ p

theorem w466619 (O : ValuationSubring S.E) {p : S.G.v294081 S.E} {x} (h : p.v753664 x) :
    S.Integral O p ↔ w737083 S.ω.Λ O x := by
  exact w323587.w466619 S O h

theorem w448409.w385762 {H₀ H : AddSubgroup (S.G.v294081 S.E)} (h : S.w448409 H₀ H) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ∈ H, n • p ∈ H₀ := by
  exact w323587.w448409.w385762 S h

end w387988.w430892.w192698
