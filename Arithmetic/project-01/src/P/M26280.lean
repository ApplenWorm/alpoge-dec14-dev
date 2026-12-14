import P.M55994
import P.M01979
import P.M63483

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w357961.w560388.w846893 w439130.V w439130.V.v817492 w439130.V.w618655 v896959
open w439130.w906888 w439130.w906888.w487073 w439130.v274497
open w439130.One (lead w255620 w652294 w006416)
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open w439130.V.w214750.v126221 (subst)
open w351061 (ht)
open Fintype (card)

structure v088177 (ι : Type) where
  kind : Fin 3
  real : Bool
  e : ι → ℤ
  i₀ : ι

def v088177.w225876 {ι : Type} (κ : v088177 ι) (W : ℕ) : Prop :=
  (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
def v088177.v798554 {ι : Type} [Fintype ι] (κ : v088177 ι) (D W : ℕ) : ℕ :=
  ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] κ.kind

structure w308973 (s r : ℕ) (φ : Type) where
  j₁ : ℕ
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  σ : ℕ → Fin (s + r) → ℕ
  y : ℕ → ℕ
  G : ℕ → ℕ
  shape : φ → v088177 (Fin s ⊕ Fin r)
  l₁ : Fin s ⊕ Fin r

structure v295377 (s r : ℕ) (φ R : Type) where
  x : Fin s ⊕ Fin r → R
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) R
  u : Bool → R
  v : Bool → R
  u' : φ → Fin s ⊕ Fin r → R
  t : φ → Fin s ⊕ Fin r → R
  y : Fin (s + 1) → φ → Option (Fin s ⊕ Fin r) × Fin (s + r) → R
  b : Fin (s + 1) → φ → Fin (s + r) × Fin (s + r) → R
  β : Option (Fin (s + 1)) → φ → R

abbrev v696134 (s r : ℕ) : Type := ((Option (Fin s ⊕ Fin r) ⊕ (Fin s ⊕ Fin r)) ⊕ Option (Fin s ⊕ Fin r) × Fin (s + r)) ⊕
  Option (Fin (s + r) × Fin (s + r))

namespace w308973
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : w308973 s r φ) (z : v295377 s r φ R)
def v761929 (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k =>
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then z.ν l ⟨k, h.2⟩ else if l = P.π j k then 1 else 0
def v493246 (j : Option (Fin (s + 1))) (f : φ) : v696134 s r → R :=
  Sum.elim (Sum.elim (Sum.elim (fun o => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f)) (z.y (j.getD 0) f))
    fun o => o.elim (z.v (P.shape f).real) (z.b (j.getD 0) f)
def w077896 (D W T e t : ℕ) : Prop := z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
  (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
    z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
  z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e) ∧ ∀ j : Fin (s + 1),
    (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
    (∀ l k, u * v ^ P.σ j k * P.v761929 z j l k =
      ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)) ∧
    z.β (some j) f * u ^ κ.v798554 D W * v ^ P.G j =
      (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)
def v502187 (q : R → Prop) : Prop := (∀ l, q (z.x l)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧ ∀ j : Fin (s + 1),
  q ((P.v761929 z j).submatrix finSumFinEquiv.symm id).det ∧ ∀ f i, q (z.b j f (i, i))
def v960255 (q : R → Prop) : Prop := (∀ l, q (z.x l) ∧ ∀ k, q (z.ν l k)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧
  ∀ j f i, q (P.v493246 z j f i)
def w626514 (W T θ g : ℕ) : Prop := 1 ≤ P.j₁ ∧ P.j₁ ≤ s ∧ r * T + 3 ≤ θ + P.y s ∧ (∀ f, (P.shape f).w225876 W) ∧
  (∀ j, P.G j ≤ g ∧ ∀ k, P.σ j k ≤ g) ∧
  (∀ k : Fin (s + r), P.j₁ ≤ k → (k : ℕ) < s → T * ∑ i, P.σ (k + 1) i + Finset.univ.sup (P.σ (k + 1)) +
    P.y (k + 1) * P.σ (k + 1) k ≤ P.G (k + 1) + P.y k * P.σ (k + 1) k) ∧
  ∃ a, (∀ k : Fin (s + r), (k : ℕ) < P.j₁ → a ≤ P.σ P.j₁ k) ∧
    T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a ≤ P.G P.j₁ + T * a
end w308973

def v064536 {s r : ℕ} {φ R : Type} [CommRing R] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) R) (z : v295377 s r φ R)
    (i : Fin r × Option (Fin s)) : R :=
  i.2.elim (eval z.x (ρ i.1)) fun a => ∑ l, eval z.x (pderiv l (ρ i.1)) * (z.x l * z.ν l a)

def w892627 (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1), ∀ (s r W T θ B t g : ℕ) (φ : Type) (P : w308973 s r φ),
  P.w626514 W T θ g → D + 1 ≤ T → 2 * (s + r) ^ 2 * (D + 1) < B → m + s + r + W + T + B + t + G m (D + 1) ≤ g →
  ∃ len ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3, ∃ w002935 : ℕ → Option (Fin (s + 1)),
    (∀ a j, w002935 a = some j → P.j₁ ≤ j.val) ∧ ∀ (p : ℕ) [Fact p.Prime], g < p →
    ∀ (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S]
      (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r))
      (z : v295377 s r φ (WittVector p S)) (w : η → WittVector p S), (∀ i, (ρ i).totalDegree ≤ g) →
      w712000 p m K ρ D W θ Q → w648973 p m ρ θ g Q → w147029 p m B (T - 1) Q → P.w077896 z D W T e t →
      P.v502187 z (w575651 p m K w g) → w575651 p m K w g (w092630 p K z.x (v882934 ρ)) →
      P.v960255 z (w130144 p K (m + 1) w g) → ∀ k ≥ (g + 2) ^ 100, v524605 (w714333 p K (m + 1) w k)
        (w712334 p K (m + 1) k (v064536 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z))
        (fun a f => Submodule.span K {(z.β (w002935 a) f).coeff 0 ^ p ^ m} * w714333 p K (m + 1) (P.v493246 z (w002935 a) f) k) len

def w759260 : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r),
  P.w626514 W T θ g → 𝓛.v074912 g → s + r + D + W + T + e + t + card φ ≤ g →
  ∃ (ι : Type) (_ : Fintype ι) (𝒜 : w712604 𝓛.γ ι (v696134 s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s))),
    card ι ≤ (card φ + 1) * (s + r + 2) ^ 3 ∧ 𝒜.v074912 ((g + 2) ^ 20) ∧
    (∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ι → R) (E : R), w021680 c x 𝒜.D * E = 1 →
      let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * w021680 c x A
      let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
      ∃ z : v295377 s r φ R, P.w077896 z D W T e t ∧ P.v502187 z q' ∧ q' (eval z.x (v882934 fun i => subst c (𝓛.ρ i))) ∧
        P.v960255 z q ∧ (∀ j f, z.β j f = E * w021680 c x (𝒜.β j f) ∧ ∀ i, P.v493246 z j f i = E * w021680 c x (𝒜.z j f i)) ∧
        ∀ i, v064536 (fun i => subst c (𝓛.ρ i)) z i = w021680 c x (𝒜.ρ i)) ∧
    ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : v295377 s r φ F) (q : F → Prop), P.w077896 z D W T e t → P.v502187 z (· ≠ 0) →
      eval z.x (v882934 fun i => subst c (𝓛.ρ i)) ≠ 0 → P.v960255 z q → ∃ x : ι → F, (∀ l, q (x l)) ∧
        w021680 c x 𝒜.D ≠ 0 ∧ (∀ j f, w021680 c x (𝒜.β j f) / w021680 c x 𝒜.D = z.β j f ∧
          ∀ i, w021680 c x (𝒜.z j f i) / w021680 c x 𝒜.D = P.v493246 z j f i) ∧
        ∀ i, w021680 c x (𝒜.ρ i) = v064536 (fun i => subst c (𝓛.ρ i)) z i

def w944094 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [Nonempty ι] (K D W : ℕ) (x : ι → F) (J : ℝ),
  card ι ≤ K → D ≤ W → 0 < W → (∀ l, x l ≠ 0) → (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * w697787 F ≤ J →
  ∑ l, ht (x l) ≤ K * J → ∃ (u : Bool → F) (w568087 : InfinitePlace F → v088177 ι) (κ₁ : FinitePlace F → v088177 ι)
    (S : Finset (FinitePlace F)), (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
    (∀ w, (w568087 w).w225876 W ∧ (w568087 w).real = true ∧ (w568087 w).kind = 2 ∧ w (u true) ≤ 1 ∧
      ∀ l, w (x l * u true ^ (-(w568087 w).e l)) ≤ 1 ∧ w (u true ^ ((w568087 w).e l + 1) / x l) ≤ 1) ∧
    (∀ w, (κ₁ w).w225876 W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧ w (u false) ≤ 1 ∧
      (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
        w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
    -(∑ w : InfinitePlace F, w.mult * (w568087 w).v798554 D W * Real.log (w (u true)) +
      ∑ w ∈ S, (κ₁ w).v798554 D W * Real.log (w (u false))) ≤
      (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) + finrank ℚ F * (10 * (K + 1) ^ 2 * J)

def w705294 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F)
  (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)), Function.Injective V.mulVec →
  (∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)) →
  ∃ (C : Matrix (Fin s) (Fin s) F) (L : Fin s → ℝ), C.det ≠ 0 ∧ Monotone L ∧
    (∀ l k, (∀ w : FinitePlace F, w ((Φ w * (V * C)) l k) ≤ 1) ∧ ∀ w : InfinitePlace F, w ((V * C) l k) ≤ Real.exp (L k)) ∧
    (∀ k, L k ≤ ∑ l, ∑ a, ht (V l a) + 2 * w697787 F) ∧
    ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
      (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
      finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤ ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * w697787 F)

def v628191 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n ≃ ι),
  (∀ i, lead M τ i ≠ 0) → ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
    (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, w913216 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, w913216 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue L ℝ, (∀ i l, w (One.v015178 M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧ ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

def w282082 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] (x : ι → F) (V : Matrix σ ι F) (X : ℝ) : Prop :=
  ∃ a : σ → F, a ≠ 0 ∧ (∀ w, w868657 w x (Matrix.vecMul a V)) ∧
    ∀ (w : InfinitePlace F) l, w (Matrix.vecMul a V l / x l) ≤ Real.exp X

def w182274 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r D W T θ y g : ℕ) (𝓛 : v963597 (Fin s) r)
  (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W →
  r * T + 3 ≤ θ + y → 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g → 𝓛.v074912 g →
  w588642 𝓛 c x V A → G g * (v319926 c + w697787 F) ≤ J → ∑ l, ht (x l) ≤ K * J → ¬ w282082 x V (J / k) →
  ∃ (φ : Type) (_ : Fintype φ) (P : w308973 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧ P.w626514 W T θ (G g) ∧ ∀ e : ℕ,
    ∃ (z : v295377 s r φ F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), z.x = x ∧ P.w077896 z D W T e (G g) ∧
      P.v502187 z (· ≠ 0) ∧ P.v960255 z (ht · ≤ G g * J) ∧ (∀ i, v064536 (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.v493246 z j (a w) i) ≤ 1) ∧ (∀ j (w : FinitePlace F) i, w (P.v493246 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) → finrank ℚ F * J ≤ w136331 (z.β j) a b

def w281435 (K k L s : ℕ) : ℕ := 10 ^ 25 * k * (K + 1) ^ 7 * (2 ^ s * (s + 2).factorial) * (L + 1)

def w771914 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L s r : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.v074912 (2 ^ 2 ^ L) → w588642 𝓛 c x V A →
  (2 ^ 2 ^ w281435 K k L s : ℕ) * (v319926 c + w067547 (2 ^ w281435 K k L s) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  w282082 x V (J / k)

def w151413 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L : ℕ) (x₀ : F)
  (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.v074912 (2 ^ 2 ^ L) →
  w960950 𝓛 c (w913974 k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ w481695 x₀ →
  let M := w281435 (w006416 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d
  let g := v538031 d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))
  (2 ^ 2 ^ M : ℕ) * (v319926 c + w067547 (2 ^ M) k) ≤ ht x₀ → w739731 g (g * v319926 c) (w913974 k d x₀ ∘ 𝓛.e)

def w120000 : Prop := v748001.w800262 → w901800 → v636811 → w807129 → w442952 → w994923 →
  ∀ G, w545467 G → w892627 G
def w266220 : Prop := w450958 → w759260
def w708456 : Prop := w970938 → w287398 → w944094
def w980005 : Prop := w053831 → w705294
def w973124 : Prop := w575420 → w450958 → w053831 → w332159 (v538031 0 1) → w255620 → w944094 →
  w705294 → v628191 → w182274 (v538031 0 2)
def w889061 : Prop := w155274 → w575420 → v748001.w800262 → w286904 → (w892627 fun m d => v538031 (m + 2) 2 d) →
  w759260 → w182274 (v538031 0 2) → (w825288 fun y => (y + 2) ^ 10 ^ 20) → w771914
def w678471 : Prop := w155274 → w575420 → w116457 → (∀ d, w094405 d (v538031 d 3)) → w679797 →
  w111832 → v625783 → w771914 → w151413
def w631774 : Prop := w155274 → w575420 → w634614 → (∀ d, w336088 d (v538031 d 3)) → w111832 →
  w151413 → w968224

end w439130.w078010
