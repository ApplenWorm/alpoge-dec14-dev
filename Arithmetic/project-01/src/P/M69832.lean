module
public import P.M90199
public import P.M54617
public import P.M02675
public import P.M98793

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}

def w371575 (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ v992012 s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def w681483 (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  w371575 s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | w137641 d.2} fun (o : Option (Option (w574215 g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * w667951 M d.2 (f i)

def w031002 (g M s : ℕ) : Prop := (∀ a : w935068 g M, w681483 s M 1 fun τ => w667951 M τ a) ∧
  (∀ f : Frame g M, w681483 s M (w277345 g) fun τ => w593078 M τ f) ∧
  (∀ E : Fin g → w935068 g M, w681483 s M (g + 2) fun τ => w652013 M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → w935068 g M),
    w371575 s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | w137641 d.2.1}
      (Sum.elim (fun i d => d.1.1 * w667951 M d.2.1 (f i)) fun j d => d.1.2 * w304546 M d.2.1 d.2.2 (c j))

def w475963 (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → w031002 g M (G (g + M))

def w496447 (P : w466598 g M) (σ₀ : w935068 g 2 → w935068 g M)
    (n₂ : (w935068 g 2 → w935068 g M) → ℤ) : Prop :=
  w908040 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → w908040 σ) ∧ (w890875 M σ₀).1 ≠ 0 ∧
    w692956 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w890875 M σ₀).1 →
      (x₂ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w692956 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def w131898 (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ w399623 g M ∧ w555918 g M ∧
  w921191 g M ∧ w703035 g M ∧ w688208 g M ∧
    ∀ P : w466598 g M, ∃ σ₀ n₂, w496447 P σ₀ n₂

def w984269 (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → w131898 g M

def w786004 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (s : ℕ) (w : ι → K) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (y : τ → K) (h : AlgebraicIndependent ℚ y), (w198150.mk K τ y h).w889322 s w

def w223371 (T : w651927 g M) : (T.cone.θ ⊕ T.cone.η) ⊕ w935068 g M → w660187 g :=
  Sum.elim (fun l => w415910 g (T.ρ (X l))) (w907575 M)

def w918602 (g M : ℕ) :
    Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M)) ⊕ w935068 g M → w660187 g :=
  Sum.elim (fun o => w837711 g (o.elim (algebraMap ℂ _ (w794249 M))
    (Sum.elim (w252331 M) (Sum.elim (w725268 M) (w829896 M))))) (w907575 M)

structure w340785 (P : w466598 g M) (s : ℕ) : Prop where
  level : g + M ≤ s
  sized : w786004 s (Sum.elim (fun l => w415910 g (P.w763552 l)) (w918602 g M))
  weight : ∀ y, P.wt y ≤ s
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (w935068 g M) ℤ), q.Monic ∧ w596923 s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.v185394 ℤ) ∈ P.v714870
  w382262 : ∃ n : ℕ, 0 < n ∧ n ≤ s ∧
    (∀ f, ∃ y, P.gen y = n * algebraMap (w034115 g) (w951984 g) (w725268 M f)) ∧
    ∀ E, ∃ y, P.gen y = n * algebraMap (w034115 g) (w951984 g) (w829896 M E)

structure w284411 (T : w651927 g M) (s : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ s
  sized : w786004 s (w223371 T)
  weight : ∀ y, T.cone.wt y ≤ s
  w849280 : T.c ≤ s ∧ T.r ≤ s ∧ T.Φ.natDegree ≤ s ∧ card T.cone.A ≤ s ∧ T.N₀ ∣ s.factorial
  w382262 : (∀ f, v992012 s (T.cone.W f)) ∧ (∀ E, v992012 s (T.D E)) ∧ (∀ k, v992012 s (T.ch k)) ∧ v992012 s T.root
  w961102 : ∃ f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
    (∀ j, f j ∈ T.cone.I ∧ v992012 s (f j) ∧ ∃ d, (f j).IsWeightedHomogeneous T.cone.v668546 d) ∧
    (∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ w596923 s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, T.cone.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ),
      (∃ a, n ∣ s.factorial ^ a) ∧ T.cone.Δ α = n • Δ ∧ v992012 s Δ ∧
      (Matrix.of fun i j : T.cone.bound α => pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (T.cone.eqn α))

variable (G : ℕ → ℕ)

def w247482 : Prop := w991617 G ∧ v849713 G ∧ w062003 G

def v125222 : Prop := ∀ g M s, w131898 g M → g + M ≤ s → w031002 g M s → w786004 (G s) (w918602 g M)

def w231086 : Prop := ∀ g M, w131898 g M → ∀ x ∈ w165526 g M,
  w415910 g x ∈ Subfield.closure (Set.range fun o => w918602 g M (.inl o))

def v897773 : Prop := ∀ g M s, w131898 g M → g + M ≤ s → w786004 s (w918602 g M) →
  ∃ P : w466598 g M, w340785 P (G s)

def Pair : Prop := ∀ g M s (P : w466598 g M), w131898 g M → w340785 P s →
  ∃ σ₀ n₂, w496447 P σ₀ n₂ ∧ ∀ σ, (n₂ σ).natAbs ≤ G s

def w183419 : Prop := ∀ g M s (P : w466598 g M), w131898 g M → w340785 P s →
  ∃ T : w651927 g M, w284411 T (G s)

def w140969 : Prop := ∀ (E : w198150) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
  (y : c → E.K) (N : ℕ), E.w889322 s w → E.w889322 s y → N ≠ 0 → (G s)! ∣ N →
  let 𝔞 := RingHom.ker (aeval (R := w116803 N w) y)
  (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
  (∀ a, Module.Flat (w116803 N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
  ∀ (B' ν : Type) [CommRing B'] [Algebra (w116803 N w) B'] (q m : ℕ), G s ≤ m →
    v100749.w712523 (v100749.w266051 𝔞 (ν →₀ B')) (v100749.w058857 𝔞 (ν →₀ B')) q m

def v861911 : Prop := ∀ g M s (T : w651927 g M), w131898 g M → w284411 T s →
  ∃ (N : ℕ) (F : w558219 T.cone.w708171 (w660187 g) g), T.N₀ ∣ N ∧ N ∣ (G s)! ∧ F.w757149 ∣ (G s)! ∧
    F.rank ≤ G s ∧ F.w341637 ≤ G s ∧ card F.w069212 ≤ s ∧ (∀ a, ∃ c, F.coord a = w907575 M c) ∧
    Nonempty (T.w505523 N F)

def v768034 : Prop := ∀ g M s (T : w651927 g M), w131898 g M → w284411 T s →
  ∃ b ≤ G s, T.cone.w276765 g (g * w277345 g - 2) b fun _ => G s

def v472481 : Prop := ∀ g M s (T : w651927 g M) (e b p₀ : ℕ), w284411 T s → s ≤ p₀ →
  T.cone.w276765 g e b (fun _ => p₀) →
    ∃ 𝒞 : Cone, 𝒞.v907411 g M ∧ 𝒞.w016848 (2 ^ (s + w277345 g)) ∧ 𝒞.w276765 g e b fun _ => p₀

def w982122 (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M →
  ∃ 𝒞 : Cone, 𝒞.v907411 g M ∧ 𝒞.w016848 (G (g + M)) ∧
    𝒞.w276765 g (g * w277345 g - 2) (G (g + M)) fun _ => 2 * G (g + M)

def w288960 : Prop := ∀ G G', Lift G G' → v125222 G'
def w277221 : Prop := w231086 → ∀ G G', Lift G G' → w247482 G → v897773 G'
def w215089 : Prop := ∀ G G', Lift G G' → w247482 G → Pair G'
def w899673 : Prop := ∀ G G', Lift G G' → w247482 G → Pair G → w183419 G'
def w289503 : Prop := ∀ G G', v383889 1 G G' → w247482 G → w140969 G'
def w258784 : Prop := ∀ G G', Lift G G' → w247482 G → w140969 G → v861911 G'
def w184368 : Prop := ∀ G G', Lift G G' → w247482 G → v861911 G → v768034 G'
def w321922 : Prop := v472481 → ∀ M₁ M₂ G G', Lift G G' → w984269 M₁ → w475963 M₂ G → v125222 G →
  v897773 G → w183419 G → v768034 G → w982122 G' fun g => M₁ g * M₂ g

def w610434 (R : ℕ → ℕ) : ℕ → ℕ := w126701^[3] fun b => w832872 b + ∑ j ∈ Finset.range (b + 1), R j

def w272523 : Prop := ∀ M₁ M₂ R, w984269 M₁ → w475963 M₂ R →
  w523190 (fun g => M₁ g * M₂ g) (fun g M => w610434 R (g + M)) (fun g M => w610434 R (g + M))
    (fun g M _ => 2 * w610434 R (g + M)) ∧ (Computable R → Computable (w610434 R))

end w439130.w611278.w808686
