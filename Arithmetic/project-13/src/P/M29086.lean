import P.M81933

noncomputable section
namespace w439130.w078010.w545473
open MvPolynomial w439130.V w439130.V.v817492
open w439130.V.w214750.v126221 (subst)

abbrev w033810 (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ ((Fin s ⊕ Fin r) × Fin s) ⊕ Bool ⊕ Unit ⊕
    (Fin (s + 1) × φ × (Fin (s + r) × Fin (s + r))) ⊕ (Fin (s + 1) × φ × Fin (s + r))

abbrev Poly (γ : Type) (s r : ℕ) (φ : Type) : Type := MvPolynomial (γ ⊕ w033810 s r φ) ℤ

abbrev w991129 (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ Bool ⊕ Unit ⊕ Fin (s + 1) ⊕ (Fin (s + 1) × φ × Fin (s + r)) ⊕ Unit

variable {s r : ℕ} {φ γ : Type}

def v724479 (l : Fin s ⊕ Fin r) : Poly γ s r φ := X (.inr (.inl l))
def w697876 (l : Fin s ⊕ Fin r) (k : Fin s) : Poly γ s r φ := X (.inr (.inr (.inl (l, k))))
def w405995 (a : Bool) : Poly γ s r φ := X (.inr (.inr (.inr (.inl a))))
def size (a : Bool) : Poly γ s r φ := if a then X (.inr (.inr (.inr (.inr (.inl ()))))) else 1
def w907641 (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)) : Poly γ s r φ :=
  if q.1 ≤ q.2 then X (.inr (.inr (.inr (.inr (.inr (.inl (j, f, q))))))) else 0
def w049674 (P : w308973 s r φ) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : Poly γ s r φ :=
  if (P.shape f).kind = 1 then X (.inr (.inr (.inr (.inr (.inr (.inr (j, f, i))))))) else 0

def w696835 : v295377 s r φ (Poly γ s r φ) :=
  ⟨v724479, w697876, w405995, size, 0, 0, 0, w907641, 0⟩

def w982110 (P : w308973 s r φ) (j : ℕ) : Poly γ s r φ :=
  ((P.v761929 (w696835 (γ := γ)) j).submatrix finSumFinEquiv.symm id).det

def w200581 (𝓛 : v963597 (Fin s) r) : Poly 𝓛.γ s r φ :=
  rename (Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b)))
    (v882934 fun i => rename (Equiv.sumAssoc _ _ _).symm (𝓛.ρ i))

def w252402 (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) : w991129 s r φ → Poly 𝓛.γ s r φ :=
  Sum.elim v724479 <| Sum.elim w405995 <| Sum.elim (fun _ => size true) <|
    Sum.elim (fun j => w982110 P j) <| Sum.elim (fun q => w907641 q.1 q.2.1 (q.2.2, q.2.2))
      fun _ => w200581 𝓛

def v495401 (g : ℕ) : ℕ := 3 * (g + 2) ^ 2

def v796865 [Fintype φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) (g : ℕ) : Poly 𝓛.γ s r φ :=
  ∏ i, w252402 P 𝓛 i ^ v495401 g

def v022325 [Fintype φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) (g : ℕ) (k : w991129 s r φ → ℕ)
    (a : Poly 𝓛.γ s r φ) : Poly 𝓛.γ s r φ :=
  a * ∏ i, w252402 P 𝓛 i ^ (v495401 g - k i)

instance w928727 [DecidableEq φ] : DecidableEq (w991129 s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance inferInstance))

instance w044651 [DecidableEq φ] : DecidableEq (w033810 s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance inferInstance))))

section w420116
variable [DecidableEq φ]
def v565515 (i : w991129 s r φ) (n : ℕ) : w991129 s r φ → ℕ := fun i' => if i' = i then n else 0
def w756120 (a : Bool) : w991129 s r φ := .inr (.inl a)
def w871733 : w991129 s r φ := .inr (.inr (.inl ()))
def w023087 (l : Fin s ⊕ Fin r) : w991129 s r φ := .inl l
def w815074 (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : w991129 s r φ :=
  .inr (.inr (.inr (.inr (.inl (j, f, i)))))
end w420116

section Values
variable [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) (D W T e t g : ℕ)

def w479048 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  v724479 l * w405995 (P.shape f).real ^ (-(P.shape f).e l).toNat
def w759651 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  w405995 (P.shape f).real ^ ((if (P.shape f).kind = 2 then 1 else 0) + ((P.shape f).e l).toNat)
def w293657 (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  fun l k => w405995 (P.shape f).real * size (P.shape f).real ^ P.σ j k *
    P.v761929 (w696835 (γ := 𝓛.γ)) j l k
def w551600 (j : Fin (s + 1)) (f : φ) : Matrix (Fin (s + r)) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  Matrix.of fun i k => w907641 j f (i, k)
def w453601 (j : Fin (s + 1)) (f : φ) (l : Fin s ⊕ Fin r) (i : Fin (s + r)) : Poly 𝓛.γ s r φ :=
  (w293657 P 𝓛 j f * (w551600 𝓛 j f).adjugate) l i -
    ((P.shape f).e l : Poly 𝓛.γ s r φ) * w049674 P j f i * ∏ i', w907641 j f (i', i')
def w698790 (j : Fin (s + 1)) (f : φ) : Poly 𝓛.γ s r φ :=
  (∏ l, v724479 l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
      w907641 j f (i, i)) ^ (T - 2 * P.y j - 1)
def w206809 (f : φ) : Poly 𝓛.γ s r φ :=
  v724479 P.l₁ ^ (if 0 ≤ (P.shape f).e P.l₁ then e + t else e)
def w763162 (j : Fin (s + 1)) (f : φ) : w991129 s r φ → ℕ :=
  v565515 (w756120 (P.shape f).real) 1 + ∑ i, v565515 (w815074 j f i) 1
def w050994 (j : Fin (s + 1)) (f : φ) : w991129 s r φ → ℕ :=
  v565515 (w756120 (P.shape f).real) ((P.shape f).v798554 D W) +
    if (P.shape f).real then v565515 w871733 (P.G j) else 0

def w811814 (j : Fin (s + 1)) (f : φ) : v696134 s r → Poly 𝓛.γ s r φ :=
  let fr := v022325 P 𝓛 g
  let κ := P.shape f
  Sum.elim (Sum.elim (Sum.elim
    (fun o => o.elim (fr 0 (w405995 κ.real)) fun l => fr (v565515 (w756120 κ.real) (κ.e l).toNat)
      (w479048 P 𝓛 f l))
    (fun l => fr (v565515 (w023087 l) 1 + v565515 (w756120 κ.real) (-κ.e l).toNat)
        (w759651 P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (w049674 P j f q.2)) fun l =>
        fr (w763162 P j f) (w453601 P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (w907641 j f q)

def w441624 (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (v022325 P 𝓛 g 0 (w206809 P 𝓛 e t f)) fun j =>
    v022325 P 𝓛 g (w050994 P D W j f) (w698790 P 𝓛 D T j f)

open Classical in
def w165129 (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (v724479 l * w697876 l a)

def v425603 : w712604 𝓛.γ (w033810 s r φ) (v696134 s r) φ (Option (Fin (s + 1)))
    (Fin r × Option (Fin s)) :=
  ⟨v796865 P 𝓛 g, fun o f => w811814 P 𝓛 g (o.getD 0) f, fun o f =>
      w441624 P 𝓛 D W T e t g o f,
    w165129 𝓛⟩

def w515368 {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R) :
    v295377 s r φ R :=
  let ev := w021680 c x
  ⟨fun l => ev (v724479 l), fun l k => ev (w697876 l k), fun a => ev (w405995 a), fun a => ev (size a),
    fun f l => E * ev (w811814 P 𝓛 g 0 f (.inl (.inl (.inl (some l))))),
    fun f l => E * ev (w811814 P 𝓛 g 0 f (.inl (.inl (.inr l)))),
    fun j f q => E * ev (w811814 P 𝓛 g j f (.inl (.inr q))),
    fun j f q => ev (w907641 j f q), fun o f => E * ev (w441624 P 𝓛 D W T e t g o f)⟩
end Values

def w452128 {F : Type} (z : v295377 s r φ F) : w033810 s r φ → F :=
  Sum.elim z.x <| Sum.elim (fun q => z.ν q.1 q.2) <| Sum.elim z.u <| Sum.elim (fun _ => z.v true) <|
    Sum.elim (fun q => z.b q.1 q.2.1 q.2.2) fun q => z.y q.1 q.2.1 (none, q.2.2)

end w439130.w078010.w545473

end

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
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        v992012 ((g + 2) ^ 4) (w907641 (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, v992012 ((g + 2) ^ 4) (w049674 (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, v992012 ((g + 2) ^ 4) (w479048 P 𝓛 f l)) ∧
    (∀ f l, v992012 ((g + 2) ^ 4) (w759651 P 𝓛 f l)) ∧ ∀ f,
        v992012 ((g + 2) ^ 4) (w206809 P 𝓛 e t f)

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
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        v992012 ((g + 2) ^ 4) (w907641 (γ := 𝓛.γ) j f q)) →
    (∀ j f i, v992012 ((g + 2) ^ 4) (w049674 (γ := 𝓛.γ) P j f i)) →
    (∀ f l, v992012 ((g + 2) ^ 4) (w479048 P 𝓛 f l)) →
    (∀ f l, v992012 ((g + 2) ^ 4) (w759651 P 𝓛 f l)) →
        (∀ f, v992012 ((g + 2) ^ 4) (w206809 P 𝓛 e t f)) →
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
  [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r),
      w359020 D W T θ e t g P 𝓛 →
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
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
            z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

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
  [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r),
      w359020 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : v295377 s r φ F), P.v502187 z (· ≠ 0) →
    eval z.x (v882934 fun i => subst c (𝓛.ρ i)) ≠ 0 → w021680 c (w452128 z) (v796865 P 𝓛 g) ≠ 0

def w114333 : Prop := w989151 → w377626 → w666284 → w244392 →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r),
  w359020 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : v295377 s r φ F), P.w077896 z D W T e t →
      P.v502187 z (· ≠ 0) →
    eval z.x (v882934 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := w021680 c (w452128 z); let δ := ev (v796865 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (w811814 P 𝓛 g j f (.inl (.inl (.inl o)))) / δ =
          P.v493246 z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (w811814 P 𝓛 g j f (.inl (.inl (.inr l)))) / δ =
          P.v493246 z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (w811814 P 𝓛 g j f (.inl (.inr (none, i)))) / δ =
          P.v493246 z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (w811814 P 𝓛 g j f (.inr o)) / δ = P.v493246 z j f (.inr o)) ∧
      ∀ o, ev (w441624 P 𝓛 D W T e t g o f) / δ = z.β o f

def w521553 : Prop := w989151 → w377626 → w666284 → w244392 →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r),
  w359020 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : v295377 s r φ F), P.w077896 z D W T e t →
      P.v502187 z (· ≠ 0) →
    eval z.x (v882934 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := w021680 c (w452128 z); let δ := ev (v796865 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (w811814 P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

theorem w166452 (hcard : w163286) (hfb : w388015)
    (w108786 : w368317) (hdb : w987452) (hln : w405494)
    (w621878 : w171711) (hgn : w462424) (w877478 : w734558) (w758808 : w963669)
    (hfe : w989151) (hfr : w377626) (w862095 : w666284) (w795422 : w024467)
    (hul : w367963) (huf : w502084) (w046248 : w673163)
    (w391890 : w270349) (w219420 : w625564) (w916552 : w820714) (hfp : w653146)
    (hfd : w244392) (hfl : w114333) (hfc : w521553) : w266220 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have w181343 : w359020 D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, w762077⟩ := hdb hL hfb w108786 s r D W T θ e t g φ P 𝓛 w181343
  obtain ⟨-, -, hu, w573381, w631905, w062432, hloc, hinv, w890221⟩ := hln hL s r D W T θ e t g φ P 𝓛 w181343
  obtain ⟨w023342, w169087⟩ := w758808 s r D W T θ e t g φ P 𝓛 w762077 hu w573381 w631905 w062432 hloc hinv w890221
    (w621878 hL s r D W T θ e t g φ P 𝓛 w181343) (hgn hL s r D W T θ e t g φ P 𝓛 w181343)
  refine ⟨w033810 s r φ, inferInstance, v425603 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => w023342 _ _ _, fun j f => w169087 _ _, w877478 hL s r D W T θ e t g φ P 𝓛 w181343⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 w181343 R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 w181343 R c x E hE
    have w393615 := w046248 hfe s r D W T θ e t g φ P 𝓛 w181343 R c x E hE
    have hu' := w391890 hfe hfr w862095 s r D W T θ e t g φ P 𝓛 w181343 w762077 R c x E hE
    refine ⟨w515368 P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        w393615 f j⟩⟩⟩, hu'.1, hu'.2,
      w219420 hfe s r D W T θ e t g φ P 𝓛 w181343 w762077 w023342 R c x E hE,
      w916552 hfe s r D W T θ e t g φ P 𝓛 w181343 R c x E hE,
      w795422 s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU w513829 hE
    have hδ := hfd hfr w862095 s r D W T θ e t g φ P 𝓛 w181343 F c z hU w513829
    have w503237 := hfl hfe hfr w862095 hfd s r D W T θ e t g φ P 𝓛 w181343 F c z hF hU w513829
    have hcol := hfc hfe hfr w862095 hfd s r D W T θ e t g φ P 𝓛 w181343 F c z hF hU w513829
    refine ⟨w452128 z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(w503237 (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (w795422 s r φ F 𝓛 c (w452128 z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (w503237 (j.getD 0) f).1 o
      · exact (w503237 (j.getD 0) f).2.1 l
      · exact (w503237 (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (w503237 (j.getD 0) f).2.2.2.1 o
    · simp [v724479, w452128, w021680]
    · simp [w697876, w452128, w021680]

end w439130.w078010

end
