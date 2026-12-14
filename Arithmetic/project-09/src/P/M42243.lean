import P.M06603

noncomputable section
namespace w439130.v861911.v633830
open NumberField Height MvPolynomial Module w313156

def w029893 {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) : (Σ i, (ρ i).support) → F :=
  fun p => (ρ p.1).coeff p.2

def w960936 {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) (i : ι) :
    MvPolynomial ((Σ i, (ρ i).support) ⊕ τ) ℤ :=
  ∑ α : (ρ i).support, X (.inl ⟨i, α⟩) * monomial (Finsupp.mapDomain Sum.inr α.1) 1

def w238857 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F),
  Fintype.card ι ≤ n + 3 → Fintype.card τ ≤ n + 3 → (∀ i, ∃ δ ≤ n + 3, (ρ i).IsHomogeneous δ) →
    Fintype.card ((Σ i, (ρ i).support) ⊕ τ) ≤ w297667 n ∧ ∀ i, v721114 Sum.isLeft (w297667 n) (w960936 ρ i)

def w977180 : Prop := ∀ (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F) (z : τ → F)
  (w : (Σ i, (ρ i).support) ⊕ τ → F) (i : ι),
  aeval (Sum.elim (w029893 ρ) z) (w960936 ρ i) = eval z (ρ i) ∧
    ((∀ k, w (.inl k) = 0) → ∑ l, w l * aeval (Sum.elim (w029893 ρ) z) (pderiv l (w960936 ρ i)) =
      ∑ l, w (.inr l) * eval z (pderiv l (ρ i)))

def w754223 : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [Field F] [NumberField F] (c : κ → F) (z : τ → F)
  (Λ : Set τ), w485692 Sum.isLeft (Sum.elim c z) true = logHeight c ∧
    w485692 Sum.isLeft (Sum.elim c z) false = logHeight z ∧
    w743146 Sum.isLeft (Sum.inr '' Λ) (Sum.elim c z) = w743146 (fun _ => ()) Λ z

def w325946 : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (D : Finset (κ ⊕ τ)) (q : ℕ), (Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) →
    ∑ s : {s // s ∉ D}, w485692 Sum.isLeft (Sum.elim c z) (Sum.isLeft s.1) ≤
      Fintype.card κ * logHeight c + (q + 1) * logHeight z

def w911101 : Prop := w754223 → w325946

def w592813 : Prop := (∀ e U j, U ≤ w892801 e U j) ∧ (∀ e U j j', j ≤ j' → w892801 e U j ≤ w892801 e U j') ∧
  (∀ a b, a ≤ b → w724329 a ≤ w724329 b) ∧
  (∀ e (B : ℕ → ℕ → ℕ) n d j, j ≤ w297667 n → B (w892801 e (w297667 n) j) d ≤ lift e B n d) ∧
  ∀ n, n + 3 ≤ w297667 n

def w704046 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (e : ℕ → ℕ)
  (U : ℕ), ∃ (j : ℕ) (S : v750023 β x (w892801 e U j)), S.D.card = j ∧
    ∀ S' : v750023 β x (w892801 e U (j + 1)), S'.D.card ≠ j + 1

def w824142 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (N E : ℕ) (S : v750023 β x N) (v : τ → τ → F) (H : MvPolynomial τ ℤ), S.Dual v → H ≠ 0 → v721114 β E H →
    (∀ l ∈ H.vars, l ∉ S.D) → aeval x H = 0 → ∃ s, s ∉ S.D ∧ ∃ S' : v750023 β x (N + (E + 1) ^ (E + 1)), S'.D = insert s S.D

def w181246 : Prop := w904174 → w169444 → w824142

def w110926 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (e : ℕ → ℕ) (U j : ℕ) (S : v750023 β x (w892801 e U j)) (v : τ → τ → F) (ι : Type)
  (ρ : ι → MvPolynomial τ ℤ), S.Dual v → S.D.card = j → (∀ S' : v750023 β x (w892801 e U (j + 1)), S'.D.card ≠ j + 1) →
    (∀ i, v721114 β U (ρ i)) → (∀ i, aeval x (ρ i) = 0) →
    (∀ s ∉ S.D, β s = false → ∀ i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) ∧
      ¬ ∃ H : MvPolynomial τ ℤ, H ≠ 0 ∧ v721114 β (e (w892801 e U j)) H ∧ (∀ l ∈ H.vars, l ∉ S.D) ∧ aeval x H = 0

def w881712 : Prop := w904174 → w824142 → w110926

def w581106 : Prop := w866641 → w365536 → w387395 → w736809 → w428741 → w238857 →
  w977180 → w754223 → w325946 → w592813 → w704046 → w110926 →
  ∀ w045661 𝒟 e B C, w017512 w045661 𝒟 e B C → w606046 w045661 𝒟 e B C

end w439130.v861911.v633830
