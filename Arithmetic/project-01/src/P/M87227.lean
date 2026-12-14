import P.M41489
set_option autoImplicit false

namespace w858682.M
end w858682.M
namespace w438756.M
open w858682 w858682.M
variable [v139598]
open MvPolynomial IntermediateField w955610 E291425 w740347 w456828 w439130.V.w618655
open w456828.C (w676138 w108942 w386578)
open Fintype (card)
noncomputable section
abbrev w213904 (N d : ℕ) := Fin (N + 1) → Fin (d + 1)
section
variable {M κ δ : ℕ} {K : Type} [Field K]
def w117276 : w387038 (κ + 1) K →ₐ[K] w387038 κ K := bind₁ (Fin.cons 1 X)
def v424999 (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) : w387038 (κ + 1) K →ₐ[K] w387038 M K :=
  bind₁ (Fin.cons (X (e 0)) (Fin.cons (∑ i, C (n i) * X i) fun j => X (e j.succ)))
structure w478944 (I : Ideal (w387038 M K)) (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) (H : w387038 (κ + 1) K)
    (A : Fin (M + 1) → w387038 (κ + 1) K) : Prop where
  ind : ∀ P : w387038 κ K, rename e P ∈ I → P = 0
  w403806 : Irreducible (w117276 H)
  key : ∀ R m, R.IsHomogeneous m → (v424999 e n R ∈ I ↔ w117276 H ∣ w117276 R)
  eq : ∀ i, v424999 e n (A i) * X (e 0) - v424999 e n (A (e 0)) * X i ∈ I
  off : v424999 e n (A (e 0)) ∉ I
end
structure w681938 (M κ δ : ℕ) where
  (s d t : ℕ)
  e : Fin (κ + 1) ↪ Fin (M + 1)
  n : Fin (M + 1) → Fin s
  h : w213904 (κ + 1) d → Fin s
  a : Fin (M + 1) → w213904 (κ + 1) d → Fin s
  f : Fin (M + 1) → w213904 M δ → Fin s
  c : Fin (M + 1) → Fin (M + 1) → w213904 M t → Fin s
  μ : w213904 (κ + 1) d
  deg : ∑ i, (μ i : ℕ) = d
  pos : (μ 1 : ℕ) ≠ 0
namespace w681938
variable {M κ δ : ℕ} (σ : w681938 M κ δ) {K : Type} [Field K] (b : Fin σ.s → K)
def Le (g : ℕ) : Prop := M + δ + σ.s + σ.d + σ.t ≤ g
abbrev H : w387038 (κ + 1) K := w676138 (b ∘ σ.h)
abbrev A (i : Fin (M + 1)) : w387038 (κ + 1) K := w676138 (b ∘ σ.a i)
abbrev F (i : Fin (M + 1)) : w387038 M K := w676138 (b ∘ σ.f i)
abbrev π : w387038 (κ + 1) K →ₐ[K] w387038 M K := v424999 σ.e (b ∘ σ.n)
abbrev w823596 (i : Fin (M + 1)) : w387038 M K := X i ^ (σ.t + δ) - ∑ l, w676138 (b ∘ σ.c i l) * σ.F b l
def v251885 (P : w387038 M K) : Prop := w117276 (σ.H b) ∣ bind₁ (fun i => w117276 (σ.A b i)) P
structure w947202 : Prop where
  one : b (σ.h σ.μ) = 1
  w403806 : Irreducible (w117276 (σ.H b))
  del : ¬ σ.v251885 b (X (σ.e 0))
  w074208 : ∀ j : Fin κ, w117276 (σ.H b) ∣ w117276 (σ.A b (σ.e j.succ)) - w117276 (σ.A b (σ.e 0)) * X j.succ
  on : σ.v251885 b (bind₁ (σ.F b) (σ.π b (σ.H b)))
  eq : ∀ i, σ.v251885 b (bind₁ (σ.F b) (σ.π b (σ.A b i) * X (σ.e 0) - σ.π b (σ.A b (σ.e 0)) * X i))
  off : ¬ σ.v251885 b (bind₁ (σ.F b) (X (σ.e 0) * σ.π b (σ.A b (σ.e 0))))
  w234448 : ∀ i, σ.v251885 b (σ.w823596 b i)
def Ab : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L], σ.w947202 (algebraMap K L ∘ b)
def v413950 (I : Ideal (w387038 M K)) : Prop := Hom I ∧ ∀ P m, P.IsHomogeneous m → (P ∈ I ↔ σ.v251885 b P)
def w588642 (z : Fin (M + 1) → K) : Prop := ∃ w, eval w (w117276 (σ.H b)) = 0 ∧ eval w (w117276 (σ.A b (σ.e 0))) ≠ 0 ∧
  ∀ i, eval w (w117276 (σ.A b i)) = eval w (w117276 (σ.A b (σ.e 0))) * z i
end w681938

def w846000 : Prop := ∀ (K : Type) [Field K] N d, (∀ u : w213904 N d → K, (w676138 u).IsHomogeneous d ∧ (∀ (L : Type) [Field L] (φ : K →+* L),
  MvPolynomial.map φ (w676138 u) = w676138 (φ ∘ u))) ∧ (∀ P : w387038 N K, P.IsHomogeneous d → ∃ u : w213904 N d → K, w676138 u = P) ∧
  (∀ P : w387038 N K, P.totalDegree ≤ d → ∃ u : w213904 (N + 1) d → K, w117276 (w676138 u) = P) ∧ ∀ u : w213904 (N + 1) d → K, (w117276 (w676138 u)).totalDegree ≤ d ∧
    (∀ μ : w213904 (N + 1) d, ∑ i, (μ i : ℕ) = d → (w117276 (w676138 u)).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i.succ) = u μ) ∧
    ∀ α ∈ (w117276 (w676138 u)).support, ∃ μ : w213904 (N + 1) d, ∑ i, (μ i : ℕ) = d ∧ ∀ i, α i = μ i.succ
def w802107 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] κ (χ : w387038 κ K) (w : Fin (κ + 1) → L), Irreducible χ →
  (AlgebraicIndependent K fun j : Fin κ => w j.succ) → aeval w χ = 0 → ∀ P, aeval w P = 0 → χ ∣ P
def w356771 : Prop := ∀ (R K : Type) [CommRing R] [CommRing K] (φ : R →+* K) κ (χ P : w387038 κ R) α, Function.Injective φ → χ.coeff α = 1 →
  MvPolynomial.map φ χ ∣ MvPolynomial.map φ P → χ ∣ P

def v508713 : Prop := w159674 fun {M κ _} D k _ => ∃ (L : Type) (_ : Field L) (_ : Algebra w687479 L) (x : Fin (M + 1) → L) (e : Fin (κ + 1) ↪ Fin (M + 1)),
  (∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I)) ∧ (∀ P : w387038 κ w687479, rename e P ∈ D.I → P = 0) ∧ x (e 0) = 1 ∧
    w821864 w687479 (T 9 k) (fun j : Fin κ => x (e j.succ)) x
def w410146 : Prop := w159674 fun {M κ _} D k _ => ∃ d ≤ T 20 k, ∃ (e : _) (n : Fin (M + 1) → ℕ) (u : w213904 (κ + 1) d → w687479)
  (a : Fin (M + 1) → w213904 (κ + 1) d → w687479) (μ : w213904 (κ + 1) d), (∀ i, n i ≤ d) ∧ w478944 D.I e (fun i => n i) (w676138 u) (fun i => w676138 (a i)) ∧
    ∑ i, (μ i : ℕ) = d ∧ (μ 1 : ℕ) ≠ 0 ∧ u μ ≠ 0
def w856118 (U : ℝ) {ι : Type} (q : ι → v641076) : Prop := ∀ i, w901613.w168457 ![1, q i] ≤ U
def w537404 : Prop := (∀ (γ : Type) [Fintype γ] g (R : MvPolynomial γ ℤ) (c : γ → v641076) (U : ℝ), card γ ≤ g → v992012 g R → 1 ≤ U → w856118 U c →
  w901613.w168457 ![1, aeval c R] ≤ (T 6 g : ℕ) * U) ∧ (∀ a b : v641076, w901613.w168457 ![1, a / b] ≤ w901613.w168457 ![1, a] + w901613.w168457 ![1, b]) ∧ ∀ n : ℕ, w901613.w168457 ![1, (n : v641076)] ≤ n
def w013658 : Prop := ∀ (α ι V : Type) [Fintype ι] [AddCommGroup V] [Module w687479 V] (v : α → ι → v641076) (φ : (ι → w687479) →ₗ[w687479] V) (u : ι → w687479)
  (U : ℝ), 1 ≤ U → (∀ a, w856118 U (v a)) → (∀ a, ∑ l, u l * v a l = 0) → φ u ≠ 0 → ∃ u' : ι → v641076, w856118 ((T 10 (card ι) : ℕ) * U) u' ∧
    (∀ a, ∑ l, u' l * v a l = 0) ∧ φ (fun l => u' l) ≠ 0 ∧ ∀ l, u l = 0 → u' l = 0
def v441779 : Prop := w159674 fun {M _ _} D k G => k ≤ G → ∀ U : ℝ, D.w135607 1 U → D.w962158 G {x | D.I ≤ w001567 w687479 x ∧ ∃ (p q : Fin (M + 1) → v641076) (c : w687479),
  w856118 U p ∧ w856118 U q ∧ c ≠ 0 ∧ (x = fun i => (p i : w687479)) ∧ c • v987712 D.F x = fun i => (q i : w687479)}
structure w528174 {M κ δ : ℕ} (D : w886607 M κ δ) (σ : w681938 M κ δ) (b : Fin σ.s → w687479) : Prop where
  one : b (σ.h σ.μ) = 1
  par : w478944 D.I σ.e (b ∘ σ.n) (σ.H b) (σ.A b)
  sp : ∃ a : w687479, a ≠ 0 ∧ ∀ i, σ.F b i - C a * D.F i ∈ D.I ∧ σ.w823596 b i ∈ D.I
def w604155 : Prop := w159674 fun {M κ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.w135607 1 U → ∃ (σ : w681938 M κ δ) (b : Fin σ.s → v641076),
  σ.Le (T 30 k) ∧ w856118 ((T 40 k : ℕ) * U) b ∧ w528174 D σ fun i => b i
def w817842 : Prop := ∀ M κ δ (D : w886607 M κ δ) σ b, w528174 D σ b → σ.w947202 b ∧ (σ.π b (σ.A b (σ.e 0))).IsHomogeneous σ.d ∧
  ∀ z, D.I ≤ w001567 w687479 z → z (σ.e 0) = 1 → eval z (σ.π b (σ.A b (σ.e 0))) ≠ 0 → σ.w588642 b z

def v874007 {ι K F : Type} [Field K] [Field F] (g : ℕ) (β : ι → K) (b : ι → F) : Prop :=
  w440010 β b ∧ ∀ R : MvPolynomial ι ℤ, v992012 g R → aeval b R = 0 → aeval β R = 0
def w496632 : Prop := ∀ (ι : Type) [Fintype ι] (b : ι → v641076) (S : Finset ι) k G, 2 * card ι ≤ k → T 2 k ≤ G →
  (∀ i, w854558 k (fun t : S => b t) (b i)) → ¬ w536890 (T 10 G) (fun t : S => b t) → ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω)
    (β : ι → Ω), adjoin ℚ (Set.range β) = ⊤ ∧
      B.w889322 (T 2 k) (fun t : S => β t) β ∧ v874007 G β b
def w868753 : Prop := ∀ (ι K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g (β : ι → K) (b : ι → F)
  (P : w386578 ι), v874007 (T 8 g) β b → w108942 g P → (P K β ↔ P F b)
def w473210 : Prop := ∀ M κ δ (σ : w681938 M κ δ) (K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g
  (β : Fin σ.s → K) (b : Fin σ.s → F), σ.Le g → v874007 (T 20 g) β b → σ.w947202 b → σ.w947202 β

def w714109 (P : ∀ {M κ δ : ℕ} (σ : w681938 M κ δ) (Ω : Type) [Field Ω] [CharZero Ω], (Fin σ.s → Ω) → Prop) : Prop :=
  ∀ M κ δ (σ : w681938 M κ δ) (Ω : Type) [Field Ω] [CharZero Ω] β, σ.Ab β → P σ Ω β
def w797647 : Prop := w714109 fun {M κ _} σ Ω _ _ β => ∃ I : Ideal (w387038 M Ω), σ.v413950 β I ∧
  (∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime) ∧
  Algebra.trdeg Ω (w387038 M Ω ⧸ I) = (κ + 1 : ℕ) ∧ (∀ P ∈ I, bind₁ (σ.F β) P ∈ I) ∧ ∀ i, σ.w823596 β i ∈ I
def w188430 : Prop := w714109 fun {M κ _} σ Ω _ _ β => ∀ I, σ.v413950 β I → ∀ q (S : Fin q → Fin σ.s) j m, σ.Le j → B.w889322 j (β ∘ S) β →
  ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), v658437 I κ x ∧
    (∀ i, x i (σ.e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (σ.e p.2.succ)) ∧
    (∀ i l, w854558 (T 25 j) (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (σ.e p.succ)) (x i l)) ∧
    ∀ (b : Fin σ.s → w687479) (z : Fin m → w480226 M), w440010 β b → (∀ i, σ.w588642 b (z i)) →
      w440010 (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim b z.uncurry)
def w417709 : Prop := B.w250134 → w604155 → w817842 → w496632 → w473210 → w797647 → w188430 → w937554

end
end w438756.M
