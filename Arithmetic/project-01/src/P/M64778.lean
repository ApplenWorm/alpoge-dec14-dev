import P.M69148
import P.M69038

noncomputable section

open MvPolynomial w341306

namespace w675311

structure w884527 {N n : ℕ} {E R J : Type} [Field E] [Field R] [Algebra E R] (G : J → v288669 N E) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R) : Prop where
  w630204 : w597018 G x
  one : x l = 1
  top : IntermediateField.adjoin E (Set.range x) = ⊤
  frame : w803620.w387038 (x ∘ S) D

def w508020 : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : w572068 s N K), w371974 n d a b F →
  w887255 n d a b (w001567 d F)

def w000907 : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → v288669 N E),
  (∀ j, (G j).IsHomogeneous d) → w887255 n d a b (v609327 (gen G)) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R), w884527 G l S x D

def w239526 (Q : ∀ (N n _d : ℕ) (E R J : Type) [Field E] [Field R] [Algebra E R] (_ : J → v288669 N E) (_ : Fin N)
    (_ : Fin n → Fin N) (_ : Fin N → R) (_ : Fin n → Derivation E R R), Prop) : Prop :=
  ∀ (N n d : ℕ) (E R J : Type) [Field E] [CharZero E] [Field R] [Algebra E R] [Fintype J] (G : J → v288669 N E) l S
    (x : Fin N → R) D, (∀ j, (G j).IsHomogeneous d) → w884527 G l S x D → Q N n d E R J G l S x D

def w164811 : Prop := w239526 fun _ n d E R _ _ _ _ G _ _ _ _ => ∀ a b, w887255 n d a b (v609327 (gen G)) → w803620.v775441 E R

def w770112 : Prop := w239526 fun N n _ E R _ _ _ _ G l S x D => ∀ a b e γ, w487496 n a b e (gen G) γ →
  (∀ (k : ℕ) (f : v288669 N E) (O : ValuationSubring R), f.IsHomogeneous (b * k) → Over E O →
    w803620.w588642 D O (a * k) (aeval x f / aeval x (w868153 γ l S) ^ k) 1) ∧ (0 < a → 0 < b → GT.w909576 E R)

def w307959 (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (_ : Subalgebra k L), Prop) : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (B : Subalgebra k L) [IsFractionRing B L], B.FG → Q k L B

def w934338 : Prop := w307959 fun _ L _ _ _ B => Module.Finite B (integralClosure B L)

def w158179 : Prop := w307959 fun k L _ _ _ B => ∀ D : Derivation k L L, (∀ x ∈ B, D x ∈ B) →
  ∀ x, IsIntegral B x → IsIntegral B (D x)

def w750543 : Prop := w307959 fun k L _ _ _ B => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (D : σ → Derivation k L L) (m : ℕ)
  (g : L), (∀ i, ∀ x ∈ B, D i x ∈ B) → w803620.w161820 D m (fun _ => 1) g → IsIntegral B g

def Integral : Prop := ∀ (N n d a b e q m : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L]
  [Algebra k L] [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → v288669 N A)
  (γ : w915440 N n a A) (l : Fin N) (S : Fin n → Fin N) (t : T → L) (y : Fin q → L) (x : I → Fin N → L)
  (D : T ⊕ I × Fin n → Derivation k L L) (g : L), (∀ j, (G j).IsHomogeneous d) → w487496 n a b e (gen G) γ →
  (∀ i, w662836 (gen G) φ (x i) ∧ x i l = 1) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ Set.range fun u : I × Fin N => x u.1 u.2) = ⊤ →
  w803620.w387038 (Sum.elim t fun u => x u.1 (S u.2)) D → w803620.w161820 D m (fun _ => 1) g →
    ∀ (O : ValuationSubring L) (l' : I → Fin N), Over k O → (∀ i, y i ∈ O) →
      (∀ i, x i (l' i) ≠ 0 ∧ ∀ j, x i j / x i (l' i) ∈ O) →
        g ^ a * (∏ i, eval₂ φ (x i) (w868153 γ l S) / x i (l' i) ^ b) ^ m ∈ O

def w906854 : Prop := w239526 fun N n _ E _ _ _ _ _ G l S x D => ∀ a b e γ, 0 < a → 0 < b →
  w802996 (N - (n + 1)) G → w487496 n a b e (gen G) γ → ∃ k₀, ∀ k ≥ k₀, ∀ g, w803620.w161820 D (a * k) (fun _ => 1) g →
    ∃ f : v288669 N E, f.IsHomogeneous (b * k) ∧ aeval x f = g * aeval x (w868153 γ l S) ^ k

def v722125 : Prop := ∀ (s N n d a b : ℕ) (k E R : Type) [Field k] [CharZero k] [Field E] [Field R] [Algebra k E]
  [Algebra E R] (F F' : w572068 s N E) (l l' : Fin N) (S S' : Fin n → Fin N) (x x' : Fin N → R) D D' (δ : Derivation k E E),
  0 < a → 0 < b → w371974 n d a b F → w371974 n d a b F' → w884527 (w553143 d F) l S x D → w884527 (w553143 d F') l' S' x' D' →
    w814801 δ F = 0 → ∃ Y, w814801 δ F' = w393319 Y F'

def w070328 {E R Ω R' : Type} [Field E] [Field R] [Field Ω] [Field R'] [Algebra E R] [Algebra Ω R'] (φ : E →+* Ω)
    (j : R →+* R') : Prop := (∀ c, j (algebraMap E R c) = algebraMap Ω R' (φ c)) ∧
  IntermediateField.adjoin Ω (Set.range j) = ⊤ ∧ Algebra.trdeg Ω R' = Algebra.trdeg E R

def w905897 : Prop := ∀ (E R : Type) [Field E] [CharZero E] [Field R] [Algebra E R] (r : ℕ) (ψ : Fin r → R),
  w803620.v775441 E R → w803620.w450223 E ψ → ∃ s₀, ∀ (L Ω I : Type) [Field L] [Algebra E L] [Field Ω] [Fintype I]
    (ι : I → R →ₐ[E] L) (i j : L →+* Ω) (g : Matrix (Fin r) (Fin r) Ω), s₀ ≤ Fintype.card I → w803620.v499093 ι → g.det ≠ 0 →
    (∀ z, ∃ c : Ω, (fun u => j (ι z (ψ u))) = c • g.mulVec fun u => i (ι z (ψ u))) →
      ∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (i' j' : R →+* R'),
        w070328 (i.comp (algebraMap E L)) i' ∧ w070328 (j.comp (algebraMap E L)) j'

def w206093 : Prop := w239526 fun _ _ _ E R _ _ _ _ G l S x _ => ∀ (Ω R' : Type) [Field Ω] [Field R'] [Algebra Ω R']
  (φ : E →+* Ω) (j : R →+* R'), w803620.v775441 E R → w070328 φ j → ∃ D', w884527 (w910061 φ G) l S (j ∘ x) D'

def w788527 (E R : Type) [Field E] [Field R] [Algebra w340002 E] [Algebra E R] : Prop := ∀ (r : ℕ) (ψ : Fin r → R),
  w803620.w450223 E ψ → ∃ s₀, w803620.w225957 w340002 E R (Fin s₀ × Fin r) fun L _ _ _ _ ι =>
    ∀ w : E, IsAlgebraic (w803620.Φ w340002 ψ ι) (algebraMap E L w)

def w115693 : Prop := w685459 fun _ N n d _ _ _ E _ _ _ _ F => ∀ (R : Type) [Field R] [Algebra E R] (l : Fin N)
  (S : Fin n → Fin N) (x : Fin N → R) D, w884527 (w553143 d F) l S x D → w803620.v775441 E R → w788527 E R

def w535217 : Prop := ∀ (k K ι κ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] (z : ι → K) (w : κ → K),
  (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range z)) (w i)) → ∃ (P : MvPolynomial ι k) (l : ℕ), 0 < l ∧
    aeval z P ≠ 0 ∧ ∀ O : ValuationSubring K, Over k O → O.valuation (aeval z P) * w803620.ht w O ≤ w803620.ht z O ^ l

def v983624 : Prop := w803620.w671555 w340002 fun E R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => w788527 E R → ∀ (q κ : ℕ) (w : Fin q → E),
  ∃ (r M : ℕ) (L : Type) (_ : Field L) (_ : Algebra E L) (_ : Algebra w340002 L) (_ : IsScalarTower w340002 E L)
    (ι : Fin r → R →ₐ[E] L) (s : L), 0 < M ∧ w803620.v499093 ι ∧ s ≠ 0 ∧ ∀ D, w803620.w387038 (k := w340002) (w803620.Z t y ι) D →
      ∀ i, w803620.w161820 D M (fun _ => 1) (s * (algebraMap E L (v122109 w i) ^ κ) ^ M)

def v375591 : Prop := w803620.w558847 fun k L σ _ _ _ _ _ _ D => ∀ (M : ℕ) (s : L), 0 < M → ∃ (L' : Type) (_ : Field L')
  (_ : Algebra L L') (_ : Algebra k L') (_ : IsScalarTower k L L') (D' : σ → Derivation k L' L') (ω : L'),
    FiniteDimensional L L' ∧ ω ^ M = algebraMap L L' s ∧ (∀ i x, D' i (algebraMap L L' x) = algebraMap L L' (D i x)) ∧
      ∀ h : L, w803620.w161820 D M (fun _ => 1) (s * h ^ M) → v703907 D' (ω * algebraMap L L' h)

end w675311
