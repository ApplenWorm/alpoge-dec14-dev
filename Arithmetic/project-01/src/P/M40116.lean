import P.M26280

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
  (∏ l, v724479 l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, w907641 j f (i, i)) ^ (T - 2 * P.y j - 1)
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
    (fun l => fr (v565515 (w023087 l) 1 + v565515 (w756120 κ.real) (-κ.e l).toNat) (w759651 P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (w049674 P j f q.2)) fun l => fr (w763162 P j f) (w453601 P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (w907641 j f q)

def w441624 (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (v022325 P 𝓛 g 0 (w206809 P 𝓛 e t f)) fun j =>
    v022325 P 𝓛 g (w050994 P D W j f) (w698790 P 𝓛 D T j f)

open Classical in
def w165129 (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (v724479 l * w697876 l a)

def v425603 : w712604 𝓛.γ (w033810 s r φ) (v696134 s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) :=
  ⟨v796865 P 𝓛 g, fun o f => w811814 P 𝓛 g (o.getD 0) f, fun o f => w441624 P 𝓛 D W T e t g o f,
    w165129 𝓛⟩

def w515368 {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R) : v295377 s r φ R :=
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
