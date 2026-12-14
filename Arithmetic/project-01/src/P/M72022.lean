import P.M80963
import P.M34931
import P.M82492
set_option autoImplicit false

namespace w740347
open MvPolynomial IntermediateField Filter w955610 E291425 ENNReal Matrix
noncomputable section
abbrev w387038 (M : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin (M + 1)) R
def v987712 {M : ℕ} {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (F : Fin (M + 1) → w387038 M R) (x : Fin (M + 1) → L) :
    Fin (M + 1) → L := fun j => aeval x (F j)

section
variable (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
def w307492 (O : ValuationSubring L) (u : Fin (n + 1) → L) : Prop := Over k O ∧ u 0 ≠ 0 ∧ O.valuation (u 0) < 1 ∧
  ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → O.valuation (aeval (fun i => u i.succ) P) = 1
structure w963519 (D : Fin n → Derivation k L L) (y : Fin n → L) : Prop where
  tb : IsTranscendenceBasis k y
  dual : ∀ a b, D a (y b) = if a = b then 1 else 0
variable {k}
def w799124 (D : Fin (n + 1) → Derivation k L L) (g : L) (A : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) : Prop :=
  ∀ O u, w307492 k O u → O.valuation g ^ A < O.valuation (w527511 D u) ^ A * w O
end
def w095298 (P : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (n : ℕ), (Fin (n + 1) → Derivation k L L) → (Fin (n + 1) → L) → Prop) :
    Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] n D y, w963519 k D y → P k L n D y
def w632331 : Prop := w095298 fun k L _ _ _ n D y => ∀ (g : L) (A l : ℕ) (s : Fin l → L), 0 < A → w799124 D g A (w874281 · s) →
  ∀ O : ValuationSubring L, Over k O → O ≠ ⊤ → ∃ z : Fin (n + 1) → L,
    (∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) ∧ O.valuation (g * ∏ j, z j) ^ A < w874281 O s
def w025473 : Prop := w095298 fun k L _ _ _ n D y => ∀ (E : IntermediateField k L) (A r l l' l'' : ℕ) (g : Fin r → L) (s : Fin l → L)
  (s' : Fin l' → L) (b : Fin l'' → L), (∀ i, y i ∈ E) → (∀ i, g i ∈ E) → (∀ i, s i ∈ E) → (∀ i, s' i ∈ E) → (∀ i, b i ∈ E) → 0 < A →
  s ≠ 0 → (∀ i, w799124 D (g i) A (w874281 · s)) → (∀ O : ValuationSubring L, Over k O → (∀ i, b i ∈ O) → w874281 O s = w874281 O s' ^ A) →
  ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, w527511 D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, Over k O → ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧
      w874281 O g ^ A ≤ O.valuation (w527511 D u) ^ A * (w874281 O s * max 1 (w874281 O b) ^ A)

structure w889322 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  reg : ∀ a : Ω, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k Ω)
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (w387038 M Ω)
  hom : Hom I
  w281695 : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (w387038 M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → w387038 M Ω
  w169362 : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  w455305 : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ w001567 Ω x → w874281 O (v987712 F x) = w874281 O x ^ δ
structure v393366 {M : ℕ} {Ω : Type} [Field Ω] (I : Ideal (w387038 M Ω)) where
  e : ℕ
  r : Fin 2 → ℕ
  P : ∀ a, Fin (r a) → w387038 M Ω
  hom : ∀ a j, (P a j).IsHomogeneous (e + 1 + a)
  ind : ∀ a, LinearIndependent Ω fun j => Ideal.Quotient.mk I (P a j)
  mul : Submodule.span Ω (Set.range fun j => Ideal.Quotient.mk I (P 1 j)) =
    Submodule.span Ω (Set.range fun p : Fin (M + 1) × Fin (r 0) => Ideal.Quotient.mk I (X p.1 * P 0 p.2))
  ne : 0 < r 0
def w401430 {M m r : ℕ} {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (P : Fin r → w387038 M Ω) (x : Fin m → Fin (M + 1) → L)
    (J : Fin m → Fin r) : L := ∏ i, aeval (x i) (P (J i))
def v658437 {M : ℕ} {Ω L ι : Type} [Field Ω] [Field L] [Algebra Ω L] (I : Ideal (w387038 M Ω)) (κ : ℕ) (x : ι → Fin (M + 1) → L) : Prop :=
  (∀ i, I ≤ w001567 Ω (x i) ∧ ∃ j, x i j = 1) ∧ ∀ s : Finset ι, v159054 Ω {a | ∃ i ∈ s, ∃ j, a = x i j} = (s.card * κ : ℕ)
def w884680 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : w889322 ℚ Ω), ∃ (A : v393366 Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), w963519 ℚ D y → v658437 Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      w799124 D (η * (C.map (algebraMap Ω L) *ᵥ w401430 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (w874281 O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, w874281 O ((v987712 Φ.F)^[ν] (x i)) ^ w a

instance (σ : w816080) : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap w687479 σ.Q).injective
structure v930451 (σ : w816080) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → w387038 M w687479
  w691645 : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → w387038 M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (w387038 M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ w001567 σ.Q x → v987712 F x = 0 → x = 0
variable {σ : w816080}
def w816339 (a : σ.Q) : Prop := ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep a i = q
def v930451.P (D : v930451 σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ w001567 σ.Q x ∧ (∀ j, w816339 (x j)) ∧
  ∀ᶠ i in σ.U, ∃ (m n : ℕ) (c : w687479), m < n ∧ (v987712 (D.f i))^[n] (fun j => σ.rep (x j) i) = c • (v987712 (D.f i))^[m] (fun j => σ.rep (x j) i)}
structure w704127 (σ : w816080) extends v930451 σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (w387038 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  w006465 : ∀ x ∈ tov930451.P, ∃ c : σ.Q, c • v987712 F x ∈ tov930451.P
  dense : ∀ (G : w387038 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ tov930451.P, eval x G ≠ 0
def w704127.w254213 (D : w704127 σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  w001567 σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ w874281 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
def w673381 {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] (E : IntermediateField k Q) (I : Ideal (w387038 M Q)) (F : Fin (M + 1) → w387038 M Q) :
    Prop := (∀ j α, (F j).coeff α ∈ E) ∧ (I.comap (MvPolynomial.map (algebraMap E Q))).map (MvPolynomial.map (algebraMap E Q)) = I
structure w161820 (σ : w816080) extends w704127 σ where
  w619158 : tow704127.w254213
  frame : 1 ∈ tov930451.P ∧ ∀ j, Pi.single j 1 ∈ tov930451.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ tov930451.P ∧ y i 0 = 1
  one : σ.w868153 y.uncurry = 1
  w309973 : w673381 (adjoin ℚ (Set.range y.uncurry)) I F
abbrev w161820.E (D : w161820 σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev w161820.J (D : w161820 σ) : Ideal (w387038 D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def w883958 : Prop := ¬ v419420 → ∃ σ, Nonempty (w704127 σ)
def w876214 : Prop := ∀ σ, w704127 σ → ∃ D : w704127 σ, D.w254213
def w296086 : Prop := ∀ σ (D : v930451 σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → w816339 c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, w673381 E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → w387038 D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def w404137 : Prop := ∀ (σ : w816080) (T : Type) (c : ℕ → σ.I → T → Prop), (∀ n, ∀ᶠ i in σ.U, ∃ t, ∀ m ≤ n, c m i t) →
  ∃ t : σ.I → T, ∀ n, ∀ᶠ i in σ.U, c n i (t i)
def w775187 : Prop := ∀ (k Q : Type) [Field k] [Field Q] [IsAlgClosed Q] [Algebra k Q] (E : IntermediateField k Q) M δ (I : Ideal (w387038 M Q))
  (F : Fin (M + 1) → w387038 M Q) (Y : Set (Fin (M + 1) → Q)), I.IsPrime → Hom I → (∀ j, (F j).IsHomogeneous δ) →
  (∀ x : Fin (M + 1) → Q, I ≤ w001567 Q x → v987712 F x = 0 → x = 0) → (∀ (G : w387038 M Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ Y, eval x G ≠ 0) →
  (∀ x ∈ Y, I ≤ w001567 Q x ∧ (∀ j, x j ∈ E) ∧ ∃ c : Q, c ≠ 0 ∧ ∀ j, c * v987712 F x j ∈ E) →
  ∃ (c : Q) (F' : Fin (M + 1) → w387038 M Q), c ≠ 0 ∧ (∀ j, (F' j).IsHomogeneous δ ∧ F' j - C c * F j ∈ I) ∧ w673381 E I F'
def w846000 : Prop := ∀ σ (D : w704127 σ), D.w254213 → ∃ σ', Nonempty (w161820 σ')
def w231710 : Prop := ∀ σ (D : w161820 σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.w868153 x ≤ C
def w760416 : Prop := ∀ (σ : w816080) (T : Set σ.Q), (∀ a ∈ T, w816339 a ∧ σ.w868153 ![1, a] ≠ ⊤) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
  (e : L →+* σ.Q) n (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), w963519 ℚ D y → (∀ i, e (y i) ∈ T) →
  (∀ u ∈ U, w527511 D u ≠ 0 ∧ ∀ i, e (u i) ∈ T) → σ.w130151 (fun u : U => e (w527511 D u.1)) (fun u i => e (u.1 i)) 0
def w645496 : Prop := ∀ σ (D : w161820 σ), ∃ (A : v393366 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → v658437 D.J D.κ x → σ.w868153 (C *ᵥ w401430 (A.P a) x) ≤ C₀
def w773204 : Prop := w296086 → w231710 → w760416 → w025473 → w884680 → w645496
def w222084 : Prop := ∀ (σ : w816080) (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) σ.Q) (w : Fin m → Fin 2 × Fin r → Fin r → σ.Q)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ≥0∞), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  (∀ i : Fin m → Fin 2 × Fin r, σ.w868153 (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, σ.w868153 ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * Θ
def w954241 : Prop := ∀ σ (D : w161820 σ), ∃ (A : v393366 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : w387038 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, v987712 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.w868153 (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def w133676 : Prop := w296086 → w404137 → w222084 → w645496 → w954241
def w793860 : Prop := w296086 → w775187 → w231710 → w954241 → ∀ σ, IsEmpty (w161820 σ)

theorem w332822 (red : w883958) (w225675 : w876214) (w457624 : w296086) (sat : w404137) (w309973 : w775187) (w676138 : w846000) (hb : w231710) (w600593 : w760416) (loc : w025473) (w301740 : w884680)
    (w042049 : w773204) (det : w222084) (cr : w133676) (en : w793860) : v419420 := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := w225675 σ D
  obtain ⟨σ, ⟨G⟩⟩ := w676138 σ D c
  exact (en w457624 w309973 hb (cr w457624 sat det (w042049 w457624 hb w600593 loc w301740)) σ).false G

end
end w740347
