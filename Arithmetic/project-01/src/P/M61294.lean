import P.M40116

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473
open w439130.V.w214750.v126221 (subst)
open Fintype (card)

def w359020 {s r : ℕ} {φ : Type} [Fintype φ] (D W T θ e t g : ℕ) (P : w308973 s r φ)
    (𝓛 : v963597 (Fin s) r) : Prop :=
  P.w626514 W T θ g ∧ 𝓛.v074912 g ∧ s + r + D + W + T + e + t + card φ ≤ g

def w163286 : Prop := ∀ (s r : ℕ) (φ : Type) [Fintype φ],
  card (w033810 s r φ) ≤ (card φ + 1) * (s + r + 2) ^ 3

def w388015 : Prop := w450958 → ∀ (σ ι : Type) [Fintype ι] (F : ι → MvPolynomial σ ℤ)
  (a : MvPolynomial σ ℤ) (N B b : ℕ) (k : ι → ℕ), v992012 b a → (∀ i, v992012 B (F i)) →
    v992012 (b + card ι * (N * B)) (a * ∏ i, F i ^ (N - k i))

def w368317 : Prop := w450958 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r), w359020 D W T θ e t g P 𝓛 →
    ∀ i, v992012 (3 * (g + 2) ^ 2) (w252402 P 𝓛 i)

def w987452 : Prop := w450958 → w388015 → w368317 →
  ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r),
    w359020 D W T θ e t g P 𝓛 → v992012 ((g + 2) ^ 20) (v796865 P 𝓛 g) ∧
      ∀ k a, v992012 ((g + 2) ^ 4) a → v992012 ((g + 2) ^ 20) (v022325 P 𝓛 g k a)

def w405494 : Prop := w450958 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r), w359020 D W T θ e t g P 𝓛 →
    (∀ l : Fin s ⊕ Fin r, v992012 ((g + 2) ^ 4) (v724479 (γ := 𝓛.γ) (φ := φ) l)) ∧
    (∀ (l : Fin s ⊕ Fin r) (k : Fin s), v992012 ((g + 2) ^ 4) (w697876 (γ := 𝓛.γ) (φ := φ) l k)) ∧
    (∀ a, v992012 ((g + 2) ^ 4) (w405995 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ a, v992012 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), v992012 ((g + 2) ^ 4) (w907641 (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, v992012 ((g + 2) ^ 4) (w049674 (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, v992012 ((g + 2) ^ 4) (w479048 P 𝓛 f l)) ∧
    (∀ f l, v992012 ((g + 2) ^ 4) (w759651 P 𝓛 f l)) ∧ ∀ f, v992012 ((g + 2) ^ 4) (w206809 P 𝓛 e t f)

def w171711 : Prop := w450958 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r), w359020 D W T θ e t g P 𝓛 →
    ∀ j f l i, v992012 ((g + 2) ^ 4) (w453601 P 𝓛 j f l i)

def w462424 : Prop := w450958 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r), w359020 D W T θ e t g P 𝓛 →
    ∀ j f, v992012 ((g + 2) ^ 4) (w698790 P 𝓛 D T j f)

def w734558 : Prop := w450958 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r), w359020 D W T θ e t g P 𝓛 →
    ∀ i, v992012 ((g + 2) ^ 20) (w165129 (φ := φ) 𝓛 i)

def w963669 : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] [DecidableEq φ]
  (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r),
    (∀ k a, v992012 ((g + 2) ^ 4) a → v992012 ((g + 2) ^ 20) (v022325 P 𝓛 g k a)) →
    (∀ a, v992012 ((g + 2) ^ 4) (w405995 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ a, v992012 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), v992012 ((g + 2) ^ 4) (w907641 (γ := 𝓛.γ) j f q)) →
    (∀ j f i, v992012 ((g + 2) ^ 4) (w049674 (γ := 𝓛.γ) P j f i)) →
    (∀ f l, v992012 ((g + 2) ^ 4) (w479048 P 𝓛 f l)) →
    (∀ f l, v992012 ((g + 2) ^ 4) (w759651 P 𝓛 f l)) → (∀ f, v992012 ((g + 2) ^ 4) (w206809 P 𝓛 e t f)) →
    (∀ j f l i, v992012 ((g + 2) ^ 4) (w453601 P 𝓛 j f l i)) →
    (∀ j f, v992012 ((g + 2) ^ 4) (w698790 P 𝓛 D T j f)) →
    (∀ j f i, v992012 ((g + 2) ^ 20) (w811814 P 𝓛 g j f i)) ∧
      ∀ o f, v992012 ((g + 2) ^ 20) (w441624 P 𝓛 D W T e t g o f)

def w989151 : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (F : ι → R) (N : ℕ)
  (k : ι → ℕ) (E a : R), (∀ i, k i ≤ N) → E * ∏ i, F i ^ N = 1 →
    E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = a

def w377626 : Prop := ∀ (s r : ℕ) (φ γ R : Type) [CommRing R] (P : w308973 s r φ) (c : γ → R)
  (x : w033810 s r φ → R) (z : v295377 s r φ R), (∀ l k, z.ν l k = w021680 c x (w697876 l k)) →
    (∀ j l k, w021680 c x (P.v761929 (w696835 (γ := γ)) j l k) = P.v761929 z j l k) ∧
      ∀ j, w021680 c x (w982110 (γ := γ) P j) = ((P.v761929 z j).submatrix finSumFinEquiv.symm id).det

def w666284 : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : v963597 (Fin s) r)
  (c : 𝓛.γ → R) (x : w033810 s r φ → R),
    eval (fun l => w021680 c x (v724479 l)) (v882934 fun i => subst c (𝓛.ρ i)) =
      w021680 c x (w200581 (φ := φ) 𝓛)

def w024467 : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : v963597 (Fin s) r)
  (c : 𝓛.γ → R) (x : w033810 s r φ → R) (z : v295377 s r φ R), (∀ l, z.x l = w021680 c x (v724479 l)) →
    (∀ l k, z.ν l k = w021680 c x (w697876 l k)) →
      ∀ i, v064536 (fun i => subst c (𝓛.ρ i)) z i = w021680 c x (w165129 (φ := φ) 𝓛 i)

def w367963 : Prop := w989151 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r), w359020 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R),
    w021680 c x (v796865 P 𝓛 g) * E = 1 → let z := w515368 P 𝓛 D W T e t g c x E
    z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real
      (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
        z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
      z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e)

def w502084 : Prop := w989151 → w377626 → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r), w359020 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R),
    w021680 c x (v796865 P 𝓛 g) * E = 1 → let z := w515368 P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
      ∀ l k, u * v ^ P.σ j k * P.v761929 z j l k =
        ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)

def w673163 : Prop := w989151 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r), w359020 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R),
    w021680 c x (v796865 P 𝓛 g) * E = 1 → let z := w515368 P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      z.β (some j) f * u ^ κ.v798554 D W * v ^ P.G j =
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

def w270349 : Prop := w989151 → w377626 → w666284 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r),
  w359020 D W T θ e t g P 𝓛 →
  (∀ k a, v992012 ((g + 2) ^ 4) a → v992012 ((g + 2) ^ 20) (v022325 P 𝓛 g k a)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R),
    w021680 c x (v796865 P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ w033810 s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * w021680 c x A
    let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
    let z := w515368 P 𝓛 D W T e t g c x E
    P.v502187 z q' ∧ q' (eval z.x (v882934 fun i => subst c (𝓛.ρ i)))

def w625564 : Prop := w989151 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r), w359020 D W T θ e t g P 𝓛 →
  (∀ k a, v992012 ((g + 2) ^ 4) a → v992012 ((g + 2) ^ 20) (v022325 P 𝓛 g k a)) →
  (∀ j f i, v992012 ((g + 2) ^ 20) (w811814 P 𝓛 g j f i)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R),
    w021680 c x (v796865 P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ w033810 s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * w021680 c x A
    P.v960255 (w515368 P 𝓛 D W T e t g c x E) q

def w820714 : Prop := w989151 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r), w359020 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R),
    w021680 c x (v796865 P 𝓛 g) * E = 1 → let z := w515368 P 𝓛 D W T e t g c x E
    ∀ (j : Option (Fin (s + 1))) f, z.β j f = E * w021680 c x (w441624 P 𝓛 D W T e t g j f) ∧
      ∀ i, P.v493246 z j f i = E * w021680 c x (w811814 P 𝓛 g (j.getD 0) f i)

def w653146 : Prop := ∀ (s r : ℕ) (φ F : Type) [Field F] (P : w308973 s r φ) (z : v295377 s r φ F)
  (q : F → Prop), P.v960255 z q → ∀ l, q (w452128 z l)

def w244392 : Prop := w377626 → w666284 → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r), w359020 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : v295377 s r φ F), P.v502187 z (· ≠ 0) →
    eval z.x (v882934 fun i => subst c (𝓛.ρ i)) ≠ 0 → w021680 c (w452128 z) (v796865 P 𝓛 g) ≠ 0

def w114333 : Prop := w989151 → w377626 → w666284 → w244392 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r),
  w359020 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : v295377 s r φ F), P.w077896 z D W T e t → P.v502187 z (· ≠ 0) →
    eval z.x (v882934 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := w021680 c (w452128 z); let δ := ev (v796865 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (w811814 P 𝓛 g j f (.inl (.inl (.inl o)))) / δ = P.v493246 z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (w811814 P 𝓛 g j f (.inl (.inl (.inr l)))) / δ = P.v493246 z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (w811814 P 𝓛 g j f (.inl (.inr (none, i)))) / δ = P.v493246 z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (w811814 P 𝓛 g j f (.inr o)) / δ = P.v493246 z j f (.inr o)) ∧
      ∀ o, ev (w441624 P 𝓛 D W T e t g o f) / δ = z.β o f

def w521553 : Prop := w989151 → w377626 → w666284 → w244392 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r),
  w359020 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : v295377 s r φ F), P.w077896 z D W T e t → P.v502187 z (· ≠ 0) →
    eval z.x (v882934 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := w021680 c (w452128 z); let δ := ev (v796865 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (w811814 P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end w439130.w078010
