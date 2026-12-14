module
public import P.M17281

@[expose] public section

namespace w439130.w250134.v370472

open Polynomial NumberField

def w931175 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R] (a b : R),
    (p : R) * v978183 p a b = a ^ p + b ^ p - (a + b) ^ p

def w108579 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R],
    (∀ (S : Type) [CommRing S] (f : R →+* S) (a b : R), f (v978183 p a b) = v978183 p (f a) (f b)) ∧
    (∀ a b : R, v978183 p a b = v978183 p b a) ∧
    (∀ c a b : R, v978183 p (c * a) (c * b) = c ^ p * v978183 p a b) ∧
    (∀ r b s : R, v978183 p r b + v978183 p s (r + b) = v978183 p s r + v978183 p (s + r) b) ∧
    ∀ b d : R, (v978183 p (X - C b) (C d)).natDegree ≤ p

def w157616 : Prop := w931175 → w108579

def w873788 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (x y : WittVector p R),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + v978183 p (x.coeff 0) (y.coeff 0) ∧
      (x * y).coeff 1 =
        x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * x.coeff 1 * y.coeff 1

def w582316 : Prop := w931175 → w873788

def w212358 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (b ρ : WittVector p k), ρ.coeff 0 ≠ 0 →
    w199371 p (b + ρ) - w199371 p b = C (ρ.coeff 0 ^ p) *
      (C (w285178 p ρ) + (v978183 p (X - 1 : k[X]) 1).comp (C (ρ.coeff 0)⁻¹ * (X - C (b.coeff 0))))

def w016988 : Prop := w108579 → w873788 → w212358

def w800281 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (u y y' ρ : WittVector p k)
    (m n : ℕ), u.coeff 0 ≠ 0 → ρ * u ^ m = u ^ n * y → y * y' = u →
      u.coeff 0 ^ p * w285178 p ρ = ((n : k) - m) * u.coeff 1 + y'.coeff 0 ^ p * y.coeff 1

def w579533 : Prop := w873788 → w800281

def w428419 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : w237025 k A),
    (∀ (n : ℕ) (z : ℤ), (z : A) ∈ F.level n) ∧
    (∀ (m j : ℕ) (a : A), a ∈ F.level m → a ^ j ∈ F.level (j * m)) ∧
    ∀ (α : Type) (s : Finset α) (f : α → A) (e : α → ℕ), (∀ i ∈ s, f i ∈ F.level (e i)) →
      ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i)

def w536087 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : w237025 k A),
    Monotone (w331577 F) ∧ (1 : A[X]) ∈ w331577 F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ w331577 F m → H ∈ w331577 F n →
        G * H ∈ w331577 F (m + n)

def w527492 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : w237025 k A),
    (X : A[X]) ∈ w331577 F 1 ∧
    (∀ (n : ℕ) (a : A), a ∈ F.level n → C a ∈ w331577 F n) ∧
    (∀ (n : ℕ) (G : ℤ[X]), G.natDegree ≤ n → G.map (Int.castRingHom A) ∈ w331577 F n) ∧
    (∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ w331577 F n → G.eval b ∈ F.level n) ∧
    ∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ w331577 F n →
      G /ₘ (X - C b) ∈ w331577 F n

def w505670 : Prop := w428419 → w527492

def w648503 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : w237025 k A) (α : Type)
    (s : Finset α) (b ν : α → A) (Q : A[X]) (r e e' : ℕ), s.card ≤ r → Q ∈ w331577 F e →
    (∀ i ∈ s, ν i ∈ F.level e') → (∀ i ∈ s, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ w331577 F (r * (e + e')), (∏ i ∈ s, (X - C (b i))) ∣ 1 - V * Q

def w095139 : Prop := w536087 → w527492 → w648503

def w240255 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [CharP k p] [CommRing A] [Algebra k A]
    (F : w237025 k A) (P Q V : A[X]) (c e : ℕ), V ∈ w331577 F c →
    Q ∈ w331577 F e → P ∣ 1 - V * Q →
      ∃ V' ∈ w331577 F (4 * p * (c + e)), P ^ (p + 1) ∣ 1 - V' * Q ^ (p + 1)

def w768828 : Prop := w428419 → w536087 → w527492 → w240255

def w091023 : Prop :=
  ∀ (k B : Type) [CommRing k] [CommRing B] [Algebra k B] (G : w237025 k B) (σ : Type)
    [Fintype σ] [DecidableEq σ] (n : σ → ℕ) (χ : σ → ℕ → B) (τ : (σ → ℕ) → B) (c₀ c₁ : ℕ),
    (∀ c i, i < n c → χ c i ∈ G.level c₀) →
    (∀ (β : σ → ℕ) (c : σ), τ (β + Pi.single c (n c)) =
      -∑ i ∈ Finset.range (n c), χ c i * τ (β + Pi.single c i)) →
    (∀ β : σ → ℕ, (∀ c, β c < n c) → τ β ∈ G.level c₁) →
      ∀ β : σ → ℕ, τ β ∈ G.level (c₁ + c₀ * ∑ c, β c)

def w008075 : Prop :=
  (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : w237025 k A) (L : List A)
    (G : A[X]) (n : ℕ), (∀ b ∈ L, b ∈ F.level 1) → G ∈ w331577 F n →
      w516687 L G ∈ F.level n) ∧
  ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (L : List A) (G : A[X]),
    f (w516687 L G) = w516687 (L.map f) (G.map f)

def w322745 : Prop := w527492 → w008075

def w447688 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    w392644 k R x B → ∀ L : List k, L ≠ [] → (∀ b ∈ L, b ∈ B) →
      R (L.map fun b => x - algebraMap k K b).prod⁻¹ = if L.length = 1 then 1 else 0

def w605656 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    w392644 k R x B → ∀ (L : List k) (G : k[X]), (∀ b ∈ L, b ∈ B) →
      R (aeval x G / aeval x (w854020 L)) = w516687 L G

def w815976 : Prop := w447688 → w605656

def w422434 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    w392644 k R x B → ∀ (L : List k) (G V Q : k[X]), (∀ b ∈ L, b ∈ B) →
      (∀ b ∈ B, Q.eval b ≠ 0) → w854020 L ∣ 1 - V * Q →
        R (aeval x G / (aeval x (w854020 L) * aeval x Q)) = w516687 L (G * V)

def w404688 : Prop := w605656 → w422434

def w759129 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ι : Type) (res : k → K →ₗ[k] k) (t : K),
    (∀ c, w392644 k (res c) t {c}) → ∀ (a : ι → k) (s : Finset ι) (b ρ : k),
      Set.InjOn a s → ρ ≠ 0 →
        w392644 k (ρ⁻¹ • ∑ i ∈ s, res (a i)) ((t - algebraMap k K b) / algebraMap k K ρ)
          ((fun i => (a i - b) / ρ) '' s)

def w017622 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      w268933 v a (Fintype.card ι) ∧ (IsNonarchimedean v → w268933 v a 1)

def w191908 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L) (w568087 κ : ℝ), Function.Injective a → w568087 ≤ κ → w268933 v a w568087 →
    (∀ x y : L, v y ≤ w568087 * v x → v (x + y) ≤ κ * v x) →
      ∀ i, w733139 (w331140 v a κ) Finset.univ i

def w668125 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a → IsNonarchimedean v →
      ∀ i, w733139 (w331140 v a 1) Finset.univ i

def w631594 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      ∀ i, w733139 (w331140 v a (Fintype.card ι + 1)) Finset.univ i

def w080175 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r : ι × ι × ι × ι → R)
      (T : Finset ι) (i j l : ι), (w379305 r T i j l).map f = w379305 (f ∘ r) T i j l) ∧
    (∀ (k : Type) [Field k] (a : ι → k) (T : Finset ι) (i j l l' : ι), Function.Injective a →
      i ≠ j → i ∈ T → l ≠ l' →
        (w379305 (w252216 a) T i j l').eval (w252216 a (l, i, j, i)) *
          (if l' ∈ T then w252216 a (j, i, l, l') else w252216 a (l', i, l', l)) = 1) ∧
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (a : ι → k) (T : Finset ι) (i j l : ι)
      (t : K), Function.Injective a → i ≠ j → i ∈ T →
        aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
            (w379305 (w252216 a) T i j l) =
          if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
          else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i)) ∧
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : w237025 k A)
      (r : ι × ι × ι × ι → A) (T : Finset ι) (i j l : ι),
      (l ∈ T → r (l, i, j, i) ∈ F.level 1) → (l ∉ T → r (j, i, l, i) ∈ F.level 1) →
        w379305 r T i j l ∈ w331577 F 2

def w939154 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (ι : Type) [Fintype ι]
    [DecidableEq ι] (Ω : Type) (F : w237025 k (Ω → k)) (a : ι → Ω → WittVector p k)
    (K : Ω → Type) [∀ ω, Field (K ω)] [∀ ω, Algebra k (K ω)] (t H : ∀ ω, K ω)
    (res : ∀ ω, k → K ω →ₗ[k] k) (ub : Ω → k) (Q : Set (ι × ι × ι × ι)) (n : ℕ),
    (∀ ω, Function.Injective fun l => (a l ω).coeff 0) →
    (∀ ω c, w392644 k (res ω c) (t ω) {c}) →
    (∀ q ∈ Q, (fun ω => w252216 (fun l => (a l ω).coeff 0) q) ∈ F.level 1) →
    ub ∈ F.level p →
    (∀ i j, i ≠ j → (fun ω => ub ω * w285178 p (a j ω - a i ω)) ∈ F.level (2 * p)) →
    (∀ T i j, w289150 Q T i j → ∃ G ∈ w331577 F n, ∀ ω,
      H ω * algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0) ^ (p + 1) *
          aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
              algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
            (w617463 (w252216 fun l => (a l ω).coeff 0) T i j) ^ (p + 1) =
        aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
            algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
          (G.map (Pi.evalRingHom (fun _ => k) ω))) →
    ∀ T i, w733139 Q T i →
      (fun ω => ub ω * ∑ l ∈ T, res ω ((a l ω).coeff 0)
          (H ω * aeval (t ω) (w199371 p (a l ω) - w199371 p (a i ω)))) ∈
        F.level (n + (20 * Fintype.card ι ^ 2 + 3) * p)

def w134698 : Prop :=
  w108579 → w873788 → w212358 → w428419 → w536087 →
    w527492 → w648503 → w240255 → w008075 → w422434 →
      w759129 → w080175 → w939154

def w296475 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (U q : ℕ), 0 < U → 0 < q →
    -(∑ v : InfinitePlace F, v.mult * Real.log (v ((U : F) / q)) +
        ∑ᶠ w : FinitePlace F, Real.log (w (1 / (U : F)))) =
      Module.finrank ℚ F * (Real.log q - 2 * Real.log U)

def w364431 : Prop :=
  ∀ (s x : ℝ) (R : ℕ), 0 < s → s < 1 → 0 < x → |Real.log x| ≤ R * |Real.log s| →
    ∃ e : ℤ, |e| ≤ R ∧ s ≤ x * s ^ (-e) ∧ x * s ^ (-e) ≤ 1

def w986423 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (μ : Type) [Fintype μ] (x : μ → F)
    (S : Finset (FinitePlace F)) (C₁ J : ℝ) (R n : ℕ), 0 < R → 0 < n → (∀ m, x m ≠ 0) →
    (∀ m, Height.logHeight₁ (x m) ≤ C₁ * J) →
    ∃ U : ℕ, 0 < U ∧ n ∣ U ∧
      (∀ w ∈ S, w (U : F) < 1 ∧ ∀ m, |Real.log (w (x m))| ≤ R * |Real.log (w (U : F))|) ∧
      (∀ v : InfinitePlace F, 1 < v (U : F) ∧
        ∀ m, |Real.log (v (x m))| ≤ R * Real.log (v (U : F))) ∧
      Real.log U ≤ 2 * Fintype.card μ * C₁ * J / R +
        ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + Real.log n + Real.log 3

def w838689 : Prop :=
  ∀ (k : ℕ) (lam δ J : ℝ), 0 < k → 0 < δ → 0 ≤ J → Real.exp (δ * J) ≤ lam →
    ∃ q : ℕ, 1 ≤ q ∧ lam ≤ (q : ℝ) ^ (2 * k) ∧ (q : ℝ) ^ (2 * k) ≤ 4 ^ k * lam ∧
      δ * J / (2 * k) ≤ Real.log q ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → Real.exp (C₀ * J) ≤ (q : ℝ) ^ ⌈2 * k * C₀ / δ⌉₊

def w722236 : Prop :=
  ∀ (k : ℕ) (δ J : ℝ), 0 < k → 4 * k * Real.log 2 ≤ δ * J →
    ∃ q : ℕ, 2 ≤ q ∧ Real.exp (δ * J / (4 * k)) ≤ q ∧ (q : ℝ) ^ (2 * k) ≤ Real.exp (δ * J) ∧
      Real.exp (δ * J) ≤ (q : ℝ) ^ (4 * k)

def w240471 : Prop := w838689 ∧ w722236

end w439130.w250134.v370472
