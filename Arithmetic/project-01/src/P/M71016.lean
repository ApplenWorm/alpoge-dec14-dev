import P.M61882

namespace w595962

open w807688 CategoryTheory

variable {K : w870640} {A B : w589644 K}

def w043975 (φ : w207321 B →+ w207321 A) : Prop :=
  Function.Injective φ ∧ ∃ f : B.X ⟶ A.X, ∀ Q, (φ Q).hom = Q.hom ≫ f

def w884953 (P : w300491 A (RingHom.id K)) : Prop := ∀ (B : w589644 K) (φ : w207321 B →+ w207321 A) (n : ℕ),
  w043975 φ → dim B < dim A → n ≠ 0 → w300491.map A (algebraMap K w340002) rfl (n • P) ∉ φ.range

def v609671 (A : w589644 K) : Prop := ∀ (B : w589644 K) (φ : w207321 B →+ w207321 A), w043975 φ → dim B < dim A → dim B = 0

def w124729 : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) (P : w300491 A (RingHom.id K)),
  (w884953 P → w127876 P) ∧ (v609671 A → ¬ IsOfFinAddOrder P → w884953 P)

def w192353 : Prop := (∀ g ≠ 0, ∃ N, w342026 g N) ∧ ∀ (K : w870640) [NumberField K] (A : w589644 K)
  (e : w340002 →+* ℂ), ∃ k, ∀ N ≠ 0, 16 ∣ N → ∃ m, Nonempty (w095571 A (e.comp (algebraMap K w340002)) (dim A) k N m)

end w595962
