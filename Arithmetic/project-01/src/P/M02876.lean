import P.M59368
import P.M45289

noncomputable section

open MvPolynomial IsLocalRing w341306 w341306.w618655 w675311.E w675311.w403748

namespace w675311.W

def v602443 : Prop := ∀ (N n : ℕ) (A : Type) [CommRing A] (I : Ideal (v288669 N A)),
  (∀ d a b, w887255 n d a b I → w755449 n I ∧ (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ∧
    ∀ D, d ≤ D → w887255 n D a b I) ∧ (w755449 n I → (∀ g : GL (Fin N) A, w755449 n (move g I)) ∧
      (∀ (B : Type) [CommRing B] (ψ : A →+* B), w755449 n (I.map (map ψ))) ∧ (Nontrivial A → n + 1 ≤ N))

def w146744 : Prop := w686899 fun σ D => ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L]
  (G : Fin c → v288669 c F) (x : Fin c → L) (t : v288669 c F), (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) →
  aeval x (v015178 G id id) ≠ 0 → t.totalDegree ≤ 1 →
    ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0

def w157996 : Prop := ∀ (N c D : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (O : ValuationSubring K) (ξ : Fin N → L) (κ : Fin c → Fin N) (I : Ideal (v288669 N O)) (t : Fin N → O)
  (x : Fin N → ResidueField O) (χ : Polynomial (IntermediateField.adjoin K (ξ '' (Set.range κ)ᶜ))),
  (∀ f, f ∈ I ↔ aeval ξ (map O.subtype f) = 0) → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (AlgebraicIndependent K fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Subring.closure (algebraMap K L '' O ∪ ξ '' (Set.range κ)ᶜ)) (ξ i)) → χ ≠ 0 → χ.natDegree ≤ D →
  Polynomial.aeval (∑ i, (t i : K) • ξ i) χ = 0 →
  (∀ (k : Type) [Field k] (φ : ResidueField O →+* k) (z : Fin N → k), (∀ f ∈ I, eval₂ (φ.comp (residue O)) z f = 0) →
    (∀ i ∉ Set.range κ, z i = φ (x i)) → ∑ i, φ (residue O (t i)) * (z i - φ (x i)) = 0 → z = φ ∘ x) →
    ∃ f ∈ I, ∃ m ≤ D, f.IsHomogeneous m ∧ ((∃ g ∈ I, eval₂ (residue O) x g ≠ 0) → eval₂ (residue O) x f ≠ 0) ∧
      ∀ G : Fin c → v288669 N O, (∀ j, G j ∈ I) → (∀ g ∈ I, eval₂ (residue O) x g = 0) →
        eval₂ (residue O) x (v015178 G id κ) ≠ 0 →
          ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * residue O (t (κ j))

def v612951 : Prop := ∀ (N n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (I : Ideal (v288669 N k))
  (w : Fin (n + 1) → Fin N → k), w755449 n I → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → LinearIndependent k w →
  ∃ (g : GL (Fin N) k) (κ : Fin (N - (n + 1)) → Fin N), κ.Injective ∧
    (∀ (K : Type) [Field K] (φ : k →+* K) x, w662836 (move g I) φ x → ∃ i ∉ Set.range κ, x i ≠ 0) ∧
      ∀ v : Fin N → k, g.val.mulVec v ∈ Submodule.span k (Set.range w) → (∀ i ∉ Set.range κ, v i = 0) → v = 0

def v897839 : Prop := ∀ (N : ℕ) (A B : Type) [CommRing A] [IsLocalRing A] [CommRing B] (ι : A →+* B) (I : Ideal (v288669 N A))
  (S : Set (Fin N)) (ξ : Fin N → B), (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → (∀ f ∈ I, eval₂ ι ξ f = 0) →
  (∀ (k : Type) [Field k] (φ : ResidueField A →+* k) x, w662836 I (φ.comp (residue A)) x → ∃ i ∈ S, x i ≠ 0) →
    ∀ i, IsIntegral (Subring.closure (Set.range ι ∪ ξ '' S)) (ξ i)

def w820705 (Q : ∀ (w925879 N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (v288669 N O)), Prop) : Prop :=
  w686899 fun σ D => σ ≤ D ∧ ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (v288669 N K)),
    N + d ≤ σ → w887255 n d a b I → w755449 n (I.comap (map O.subtype)) → Q D N n K O (I.comap (map O.subtype))

def w850430 : Prop := w820705 fun D N n K _ O J => IsAlgClosed K → ∀ x : Fin N → ResidueField O, x ≠ 0 →
  (∀ f ∈ J, f.IsHomogeneous D → eval₂ (residue O) x f = 0) → w662836 J (residue O) x ∧ ∃ (G : Fin (N - (n + 1)) → v288669 N O)
    (κ : _), (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (v015178 G id κ) ≠ 0

def w640844 : Prop := w820705 fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → v288669 N O), IsDiscreteValuationRing O →
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) →
    v589840 (N - (n + 1)) G ∧ ∀ (k : Type) [Field k] (φ : O →+* k) x, w662836 (gen G) φ x → w662836 J φ x

def w215908 : Prop := ∀ (N c : ℕ) (A k : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field k]
  (φ : A →+* k) (G : Fin c → v288669 N A) (κ : Fin c → Fin N) (x : Fin N → k), (∀ j, eval₂ φ x (G j) = 0) →
  eval₂ φ x (v015178 G id κ) ≠ 0 → ∃ P : Ideal (v288669 N A), P.IsPrime ∧ (∀ u, C u ∈ P → u = 0) ∧
    ∀ f, f ∈ P ↔ ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen G

def w434565 (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (v288669 N O)), Prop) :
    Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (v288669 N K)),
  IsDiscreteValuationRing O → w887255 n d a b I → w755449 n (I.comap (map O.subtype)) →
    Q N n d a b K O (I.comap (map O.subtype))

def v468098 : Prop := w434565 fun N n _ _ _ _ _ O J => ∀ (q : ℕ) (G : Fin q → v288669 N O), (∀ j, G j ∈ J) →
  v589840 (N - (n + 1)) G → (∀ (k : Type) [Field k] (φ : O →+* k) x, w662836 (gen G) φ x → w662836 J φ x) →
    w802996 (N - (n + 1)) G ∧ v609327 (gen G) = J

def Order : Prop := w434565 fun N _ _ _ _ _ _ O J => ∀ π : O, Irreducible π → J.IsPrime ∧ Flat J ∧
  (v609327 (J ⊔ Ideal.span {C π})).IsPrime ∧ ∀ l, X l ∉ v609327 (J ⊔ Ideal.span {C π}) ∧ ∀ (f : v288669 N O) (m : ℕ), f ∉ J →
    f.IsHomogeneous m → ∃ (k e : ℕ) (f₀ : v288669 N O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ v609327 (J ⊔ Ideal.span {C π}) ∧
      X l ^ e * f - C π ^ k * f₀ ∈ J

def v717933 : Prop := w434565 fun N n d a b _ _ O J => ∀ (q : ℕ) (G : Fin q → v288669 N O),
  (∀ j, (G j).IsHomogeneous d) → n + 1 ≤ N → w802996 (N - (n + 1)) G → v609327 (gen G) = J → ∃ e γ, w487496 n a b e J γ

def w177987 : Prop := w686899 fun σ D => ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (v288669 N K)), N + d ≤ σ →
  w887255 n d a b I → w887255 n D a b I ∧ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → w856574 n O I →
    w060234 n D a b O I

def w798481 : Prop := (w063834.v502029 → w403748.v502029) ∧ (w063834.w695740 → w403748.w695740)

structure w257558 : Prop where
  w727006 : v119115 → w087046 → v602443
  degBound : v119115 → w087046 → w146744
  w925191 : v119115 → w087046 → w157996
  position : v119115 → w087046 → w236525 → v612951
  w582376 : v119115 → w087046 → v897839
  w441271 : v119115 → w087046 → v602443 → w146744 → w157996 → v612951 → v897839 → w850430
  w624103 : v119115 → w087046 → v602443 → w850430 → w640844
  w300677 : v119115 → w087046 → w215908
  cut : v119115 → w087046 → v602443 → w215908 → v468098
  order : v119115 → w087046 → Order
  generator : v119115 → w087046 → w826678 → Order → v717933
  w679176 : v119115 → w087046 → v602443 → w640844 → v468098 → v717933 → w177987
  w067306 : v119115 → w087046 → w552825 → w177987 → w798481

theorem w846923 (o : v119115) (e : w087046) (q : w257558) (w212555 : w236525) (w841703 : w826678)
    (w163371 : w552825) : w798481 :=
  have w080602 := q.w727006 o e
  have w368237 := q.degBound o e
  have w679036 := q.w925191 o e
  have w047608 := q.position o e w212555
  have w580095 := q.w582376 o e
  have w982227 := q.w441271 o e w080602 w368237 w679036 w047608 w580095
  have w380145 := q.w624103 o e w080602 w982227
  have w794116 := q.w300677 o e
  have w094007 := q.cut o e w080602 w794116
  have w585495 := q.order o e
  have w709301 := q.generator o e w841703 w585495
  have w287118 := q.w679176 o e w080602 w380145 w094007 w709301
  have w549164 := q.w067306 o e w163371 w287118
  w549164

end w675311.W
