import P.M13756
import P.M48689
import P.M58801
import P.M95527
import P.M56484
import P.M71008
import P.M52671
import P.M29992

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial

abbrev w732678 (r m : ℕ) : w439130.v896959.v574918 r → ℕ := fun _ => m + 1

abbrev w463384 (d r m : ℕ) : w439130.v896959.v574918 r × Fin d → ℕ := fun _ => m + 1

section w062003

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def w601466 : w300491 p (Fin 7) (v129527 K (w732678 r m)) :=
  fun j => aeval (w317477 p (w732678 r m) K) (w439130.v896959.rel r j)

def w413468 : w300491 p (Fin 7 × Fin d) (v129527 K (w463384 d r m)) :=
  fun x => aeval (fun y => w317477 p (w463384 d r m) K (y, x.2)) (w439130.v896959.rel r x.1)

def w433691 (k : ℕ) : Submodule K (v129527 K (w732678 r m)) :=
  w439130.w783971 p K (m + 1) k (w601466 p K r m)

def w873457 (k : ℕ) : Submodule K (v129527 K (w463384 d r m)) :=
  w439130.w783971 p K (m + 1) k (w413468 p K d r m)

def w126839 (i : Fin d) : v129527 K (w732678 r m) →ₐ[K] v129527 K (w463384 d r m) :=
  ev (p := p) K (w732678 r m) (fun y => w317477 p (w463384 d r m) K (y, i))

def w921325 : w300491 p (Fin 2) (v129527 K (w732678 r m)) :=
  ![w317477 p (w732678 r m) K w439130.v896959.v574918.v599770 ^ r * w317477 p (w732678 r m) K
      w439130.v896959.v574918.v604374,
    w317477 p (w732678 r m) K w439130.v896959.v574918.v641011 ^ r * w317477 p (w732678 r m) K
            w439130.v896959.v574918.w277002]

def w426601 (y : w439130.v896959.v574918 r) : v129527 K (w732678 r m) := w199037 p (w732678 r m) K (X y)

end w062003

section w738162

variable (K : Type) [Field K] (d r : ℕ)

def w298893 (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (w439130.v896959.v574918 r × Fin d)
    K :=
  aeval ![X (w439130.v896959.v574918.a, i), X (w439130.v896959.v574918.c, i) - X (w439130.v896959.v574918.a, i)] h

def w687989 (κ : ℕ) (i : Fin d) : ℕ := w439130.v896959.w354531 d κ ((i : ℕ) + 1)

def w026800 (κ δ : ℕ) (i : Fin d) : MvPolynomial (w439130.v896959.v574918 r × Fin d) K :=
  X (w439130.v896959.v574918.c, i) ^ δ * X (w439130.v896959.v574918.m, i) ^ w687989 d κ i *
    (∏ i' ∈ Finset.univ.erase i, X (w439130.v896959.v574918.c, i')) ^ w687989 d κ i

def w249105 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (w439130.v896959.v574918 r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), w298893 K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), w026800 K d r κ δ i

def w906087 (j : Fin 7) (i : Fin d) : MvPolynomial (w439130.v896959.v574918 r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (w439130.v896959.rel r j))

end w738162

def w685544 (r s l m : ℕ) : ℕ := w439130.v896959.w355979 m * ((r - 1) * l - s * r)

def w420626 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * w439130.v896959.w355979 m * (l + s))

def w231380 (d κ δ : ℕ) (i : Fin d) : ℕ :=
  δ + ∑ i' ∈ Finset.univ.erase i, w687989 d κ i'

def w423997 (d κ : ℕ) (i : Fin d) : ℕ := w687989 d κ i

section w065918

def w200152 (r : ℕ) : MvPolynomial (w439130.v896959.v574918 r) ℤ :=
  w439130.v896959.w857491 r 0 * (w439130.v896959.w857491 r 2 * X (w439130.v896959.v574918.q 1) + X w439130.v896959.v574918.v641011 ^ r * w439130.v896959.w857491 r
      1 * X (w439130.v896959.v574918.q 2))

def w825678 (r : ℕ) : MvPolynomial (w439130.v896959.v574918 r) ℤ :=
  w439130.v896959.w857491 r 1 * (w439130.v896959.w857491 r 2 * X (w439130.v896959.v574918.q 0) - X w439130.v896959.v574918.v599770 ^ r * w439130.v896959.w857491
      r 0 * X (w439130.v896959.v574918.q 2))

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def w307392 : v129527 K (w732678 r m) →ₐ[K] v129527 K (w732678 r m) :=
  ev (p := p) K (w732678 r m) fun y =>
    if y = w439130.v896959.v574918.v604374 then
      w317477 p (w732678 r m) K w439130.v896959.v574918.v604374 + aeval (w317477 p (w732678 r m) K)
              (w200152 r)
    else if y = w439130.v896959.v574918.w277002 then
      w317477 p (w732678 r m) K w439130.v896959.v574918.w277002 + aeval (w317477 p (w732678 r m) K)
              (w825678 r)
    else w317477 p (w732678 r m) K y

def w185973 : v129527 K (w732678 r m) →ₐ[K] v129527 K (w732678 r m) :=
  ev (p := p) K (w732678 r m) fun y =>
    if y = w439130.v896959.v574918.v604374 then
      w317477 p (w732678 r m) K w439130.v896959.v574918.v604374 - aeval (w317477 p (w732678 r m) K)
              (w200152 r)
    else if y = w439130.v896959.v574918.w277002 then
      w317477 p (w732678 r m) K w439130.v896959.v574918.w277002 - aeval (w317477 p (w732678 r m) K)
              (w825678 r)
    else w317477 p (w732678 r m) K y

end w065918

def w680416 {r m : ℕ} (y : w439130.v896959.v574918 r) : v973332 (w732678 r m) := ⟨(y, 0), Nat.succ_pos
    m⟩

def w227173 (p r s l m : ℕ) (a : v174850 (w732678 r m)) : Prop :=
  1 ≤ v957260 p (w502878 {w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ w357961.w560388.w574028.ex r j →
      (w357961.w560388.w574028.ex r j - 1) * (w439130.v896959.w355979 m * (l - (2 * s + 1))) * p ^ m ≤
        a (w680416 (w439130.v896959.v574918.u v j))

def w391572 (r s l m : ℕ) (τ : w439130.v896959.v574918 r → ℝ) : ℝ :=
  τ w439130.v896959.v574918.v604374 * ((w439130.v896959.w355979 m * (l + s) : ℕ) : ℝ) + τ w439130.v896959.v574918.w277002 *
      ((w439130.v896959.w355979 m * (l + s) : ℕ) : ℝ) +
    τ w439130.v896959.v574918.v599770 * ((w439130.v896959.w355979 m * (l + 2 * s * r) : ℕ) : ℝ) + τ w439130.v896959.v574918.v641011 *
        ((w439130.v896959.w355979 m * (l + 2 * s * r) : ℕ) : ℝ)

def w444281 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : w439130.v896959.v574918 r → ℝ) :
    Set (v129527 (w357961.w080701.w702044 p) (w732678 r m)) :=
  {Q | Q ∈ (Submodule.span (w357961.w080701.w702044 p)
        {w426601 p _ r m w439130.v896959.v574918.v034202 ^ (w439130.v896959.w355979 m * (l - (2 * s + 1)))} ⊔
        w433691 p (w357961.w080701.w702044 p) r m k) *
      w271546 p (w732678 r m) _ 1 (w420626 r s l m) ∧
    Q ∈ w271546 p (w732678 r m) _ 1 (w420626 r s l m) ∧
    Q ∈ w271546 p (w732678 r m) _ τ (w391572 r s l m τ)}

end w403962.w278415
