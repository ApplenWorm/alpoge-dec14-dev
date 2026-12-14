import P.M24064
import P.M92445
import P.M83698
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

def w925568 : Prop := ∀ (S : w911996 w687479) (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω] (T : w436027 S Ω),
  (∀ β, w418408 {u | ¬ T.v405171 u β}) ∨ ∃ s E m β, T.w261951 s E m β
def w333004 : Prop := ∀ t, ∃ C : ℕ, ∀ (S : w911996 w687479) (x) (σ : w816080) (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω]
  (T : v298554 S x σ Ω), S.v527894 x → T.t = t → ∀ (u n : ℕ) (ι : Type) [Fintype ι] (a : ι → Ω), (∀ i, a i ∈ T.A u n) →
    σ.w868153 (T.e.val ∘ a) ≤ C * n * σ.w868153 (T.e.val ∘ T.w u)
def v930162 : Prop := ∀ (S : w911996 w687479) (x) (σ : w816080) (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω]
  (T : v298554 S x σ Ω), S.v527894 x → (∀ β, w418408 {u | ¬ T.v405171 u β}) → ∀ (l : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
    w418408 {u | ¬ σ.v754230.mass {q | ∃ τ : Ω ≃ₐ[w687479] Ω, (∀ a ∈ T.w284578 u, τ a = a) ∧ ∃ a ∈ v343061 (τ ∘ T.w (u + l)),
      T.e.val a ∉ σ.v754230.w265173 q} ≤ ε * σ.w868153 (T.e.val ∘ T.w u)}
def w514152 : Prop := ∀ (S : w911996 w687479) (x) (D), S.v527894 x → S.v445937 D → Hom D → ¬ S.w767836 D → ∃ (i₁ : ℕ) (c : ℝ≥0∞), c ≠ 0 ∧
  ∀ (σ : w816080) (n : σ.I → ℕ), σ.w478512 S.d n →
    (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.w059429 S x n) P = 0 → P ∈ S.I) → c * σ.w868153 (σ.w059429 S x n) ≤
      σ.v754230.mass {q | ∃ i ≤ i₁, ∀ P ∈ D, (σ.v754230.O q).valuation (aeval (S.v987712^[i] (σ.w059429 S x n)) P) < 1}
def w392872 : Prop := ∀ (S : w911996 w687479) (x) (σ : w816080) (n : σ.I → ℕ) (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω]
  (e : σ.w300491 Ω) (y y' : ℤ → S.ι → Ω), S.v527894 x → σ.w478512 S.d n → S.w323147 y → S.w323147 y' → (∃ a, y a = y' a) →
  (∀ b i, y b i ∈ e.O ∧ e.val (y b i) = σ.w059429 S x (fun j => (n j - b).toNat) i) →
  (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.w059429 S x n) P = 0 → P ∈ S.I) →
  (∀ b, ∀ a ∈ v343061 (y' b), σ.v721114 (e.val a)) → S.w960669 y y'
def w049929 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : w593071 k), S.w733139 → ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (z : ℤ → S.ι → k) (π : ℕ), S.v307400 y y' → Over k O →
  0 < π → (∀ b, z (b + π) = z b) → S.w641392 (z 0) →
  (∀ b i, O.valuation (y b i - algebraMap k Ω (z b i)) < 1 ∧ O.valuation (y' b i - algebraMap k Ω (z b i)) < 1) → y = y'
def v035323 : Prop := ∀ (S : w911996 w687479) (x), S.v527894 x → ∃ m : ℕ, 0 < m ∧ ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω]
  (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (p : ℕ), p.Prime → ¬ p ∣ m → O.valuation (p : Ω) < 1 → S.v307400 y y' →
  (∀ b, ∃ n, ∀ i, O.valuation (y b i - algebraMap w687479 Ω (S.v987712^[n] x i)) < 1 ∧
    O.valuation (y' b i - algebraMap w687479 Ω (S.v987712^[n] x i)) < 1) → y = y'
def w796369 : Prop := ∀ (K : IntermediateField ℚ w687479) [FiniteDimensional ℚ K] (O : ValuationSubring w687479), O ≠ ⊤ →
  ∀ (ι : Type) [Fintype ι] (G : ι → MvPolynomial ι w687479) (ζ : ℤ → ι → w687479) (N : ℕ → ℕ),
  (∀ i α, (G i).coeff α ∈ K ∧ (G i).coeff α ∈ O) → (∀ b i, eval (ζ b) (G i) = ζ (b + 1) i) →
  (∀ i, ζ 0 i ∈ K ∧ ζ 0 i ∈ O) → (∀ b i, O.valuation (ζ b i - ζ 0 i) < 1) →
  (∀ b : ℕ, {z | ∃ ρ : w687479 ≃ₐ[K] w687479, (∀ a ∈ O, O.valuation (ρ a - a) < 1) ∧ z = ρ ∘ ζ (-b)}.ncard ≤ N b) →
  (∀ c r : ℕ, ∃ b, c * N (r * b) < 2 ^ b) → ∀ H : MvPolynomial ι w687479, {j : ℕ | eval (ζ j) H = 0}.Infinite →
    ∃ a b : ℕ, 0 < b ∧ ∀ j : ℕ, eval (ζ (a + b * j : ℕ)) H = 0

def w581836 : Prop := w983438 → w333004 → v160468 → v930162
def w519473 : Prop := w983438 → w333004
def w335735 : Prop := w983438 → w514152
def w576922 : Prop := w983438 → w925568 → v930162 → w514152 → w392872
def w326373 : Prop := w049929 → v035323
def w605339 : Prop := w925568 → v930162 → w392872 → v035323 → w796369 → ∀ S : w911996 w687479, S.w731249
def w471721 : Prop := (∀ S : w911996 w687479, S.w731249) → v359527

theorem w319606 (hV : w983438) (c : w925568) (s : v160468) (a : w519473) (p : w581836) (w : w335735) (x : w576922) (z : w049929)
    (r : w326373) (l : w796369) (t : w605339) (f : w471721) : v359527 :=
  f (t c (p hV (a hV) s) (x hV c (p hV (a hV) s) (w hV)) (r z) l)

end
end w955610
