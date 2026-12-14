import P.M60356
import P.M14970
import P.M33362

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ}

def w306335 (y : v608917 p) : Matrix Unit Bool (v608917 p) := Matrix.of fun _ b => if b then y else 1

def w523928 (Z X : w131897 → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → w131897 → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def w860714 (ξ : w672285 W n) (V : Bool → w131897 → ZMod (p ^ n))
    (L : ZMod (p ^ n) → w816164 W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (w702044 p)ˣ) (y : v608917 p) (a : Unit × Fin n → ℝ≥0),
    w775657 p (fun D => w287216 ((L z).tor p D (w717125 D t)) • ξ V (w306335 y) a)
      (ξ V (w306335 ((z.val : v608917 p) + WittVector.teichmuller p ((t⁻¹ : (w702044 p)ˣ) : w702044 p) *
          (y - (z.val : v608917 p)))) a)

def w682720 (ξ : w672285 W n) (V : Bool → w131897 → ZMod (p ^ n))
    (L : ZMod (p ^ n) → w816164 W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : w702044 p) (y : v608917 p) (a : Unit × Fin n → ℝ≥0),
    w775657 p (fun D => w287216 (w506758 L D w (w945090 D t)) • ξ V (w306335 y) a)
      (ξ V (w306335 (y + WittVector.teichmuller p t * (w.val : v608917 p))) a)

def w855795 {D : v873289 W} (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : w672285 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p))
      (X : w248723 o Ω (w025060 p (w868153 U) (w868153 U)))
    (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ), w092834 S U lam o ξ →
    (∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) → ∀ z : v608917 p, ∃ c : ℝ,
        ∀ᶠ D in atTop,
      ∀ x : v608917 p, (WittVector.frobenius)^[D + o] x = z →
        w623087 (w287216 (w472139 (fun y => (X.w284285 y).map hφ) D x) • ((X.w284285 0).map hφ).up)
          (ξ (w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0) (w306335 z)
              (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w401407 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : w672285 W (m + 1)) (w005195 : w672285 W (o + 1)),
      w092834 S U lam m ξ →
    w092834 S U lam o w005195 → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → w131897 → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (v608917 p)), w369767 (fun ω α => Z α ω) → w012146 w →
      (∀ k, ∃ r : ℤ, (p : v608917 p) ^ (o + 1) ∣ w () k - r) →
      w005195 (fun α ω => w080701.v040221 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def w298881 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (w702044 p)ˣ) (w920358 : w131897 → ZMod (p ^ (m + 1)))
      (N N' : w816164 W.M), c ≤ o →
    (fun ω => w080701.v040221 p (o + 1) (w920358 ω)) = w357546 ι (v663444 0 : w617383 p o) →
    w369767 (fun ω b => w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω) →
    N.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 1 : w617383 p m)) → N.w807418 =
        S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) 1) →
    N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)) → N'.w807418 =
        S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      w623087 (w287216 (N'.tor p D (w717125 D t⁻¹)) •
          S.G (w868153 U) (o + 1) (o + 1) (fun ω =>
              w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            w357546 ι (v663444 1 : w617383 p m) ω)))
        (w287216 (N.tor p D (w717125 D t)) •
          S.G (w868153 U) (o + 1) (o + 1) (fun ω =>
              w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            w357546 ι (v663444 1 : w617383 p m) ω)))
        (C / (p : ℝ) ^ D)

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ}

def w304585 {A : Type} (r : A → v608917 p) : Matrix Unit A (v608917 p) := Matrix.of fun _ => r

def w109639 {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → w702044 p) : A →
    v608917 p :=
  ∑ l, Pi.single (k l) ((p : v608917 p) ^ c l * WittVector.teichmuller p (t l))

def w950122 (ξ : w672285 W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A]
    [DecidableEq L]
    [DecidableEq N] (Z : A → w131897 → ZMod (p ^ n)) (V : N × L → w131897 → ZMod (p ^ n)) (k : L → A)
        (c : L → ℕ)
    (t : L → w702044 p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (w304585 (Sum.elim 0 fun q => if q.1 = i then 1 else 0))
      (Pi.single ((), j) 1) ⊞₂
    w080701.w381257 Finset.univ fun l => ξ (Sum.elim Z V)
      (w304585 (Sum.elim (Pi.single (k l) ((p : v608917 p) ^ c l * WittVector.teichmuller p (t l)))
          (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def w471180 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n)
      (κ : ℝ),
    w970193 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n))
        (N L : ℕ)
      (V : Fin (N + 1) × Fin L → w131897 → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ)
      (t : Fin L → w702044 p) (j : Fin n),
      w369767 (fun ω α => Sum.elim Z V α ω) → w012146 (w304585 (w109639 k c t)) →
      dist (ξ Z (w304585 (w109639 k c t)) (Pi.single ((), j) 1))
          (w080701.w381257 Finset.univ fun i =>
              ((N + 1 : ℕ) : ℝ≥0)⁻¹ • w950122 ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w711107 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : w672285 W (m + 1)) (w005195 : w672285 W (o + 1)) (ι : ℕ ↪ ℕ)
    (w920358 : w131897 → ZMod (p ^ (m + 1))), w092834 S U lam m ξ → w092834 S U lam o w005195 →
    (fun ω => w080701.v040221 p (o + 1) (w920358 ω)) = w357546 ι (v663444 0 : w617383 p o) →
    (∃ I : Finset v642603, w573943 p m ι 1 ∉ I ∧ DependsOn w920358 (I : Set v642603)) →
    w369767 (fun ω b => w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω) →
    (∃ N : w816164 W.M, w849707 (S.v248192 (w868153 U) (m + 1)) ξ
        (w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0) true N ∧
      N.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 1 : w617383 p m)) ∧ N.w807418 =
          S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) 1)) ∧
    ∃ N' : w816164 W.M, w849707 (S.v248192 (w868153 U) (o + 1)) w005195
        (fun b ω => w080701.v040221 p (o + 1) (w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω)) false N' ∧
      N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)) ∧ N'.w807418 =
          S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0)

def w319562 : Prop := w010852 → w268939 → w711107

def w455184 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : w672285 W (m + 1)) (w005195 : w672285 W (o + 1)) (ι : ℕ ↪ ℕ)
    (w920358 : w131897 → ZMod (p ^ (m + 1))) (c : ℕ) (t : w702044 p), w092834 S U lam m ξ →
             w092834 S U lam o w005195 →
    (fun ω => w080701.v040221 p (o + 1) (w920358 ω)) = w357546 ι (v663444 0 : w617383 p o) →
    (∃ I : Finset v642603, w573943 p m ι 1 ∉ I ∧ DependsOn w920358 (I : Set v642603)) →
    w369767 (fun ω b => w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω) →
    w005195 (fun b ω => w080701.v040221 p (o + 1) (w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω))
             (w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0)
          (w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def w674444 : Prop := w521680 → w401407 → w711107 → w298881 →
    w455184

def w947002 : Prop := w455184 → w154204 fun S U lam m =>
    w551071 S U lam m w359631

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w205921 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : w816164 W.M),
    N.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 1 : w617383 p m)) → N.w807418 =
        S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) 1) →
    N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)) → N'.w807418 =
        S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0) →
    w560912.w469112 (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.w807418 else N'.w807418)

def w356957 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (w920358 : w131897 → ZMod (p ^ (m + 1)))
      (N N' : w816164 W.M), c ≤ o →
    (fun ω => w080701.v040221 p (o + 1) (w920358 ω)) = w357546 ι (v663444 0 : w617383 p o) →
    w369767 (fun ω b => w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω) →
    N.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 1 : w617383 p m)) → N.w807418 =
        S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) 1) →
    N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)) → N'.w807418 =
        S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0) →
    w560912.w746031 (N'.up ⊞₂ N.up) (N'.w807418 ⊞₂ N.w807418)
      (S.G (w868153 U) (o + 1) (o + 1) (fun ω =>
          w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        w357546 ι (v663444 1 : w617383 p m) ω)))

def w336758 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (w920358 : w131897 → ZMod (p ^ (m + 1)))
      (N' : w816164 W.M), c ≤ o →
    (fun ω => w080701.v040221 p (o + 1) (w920358 ω)) = w357546 ι (v663444 0 : w617383 p o) →
    w369767 (fun ω b => w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω) →
    N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)) → N'.w807418 =
        S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.v286093 p D c'
      (S.G (w868153 U) (o + 1) (o + 1) (fun ω =>
          w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        w357546 ι (v663444 1 : w617383 p m) ω)))

end w439130.w906888.w565755

end

end

section

open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888

namespace w894073
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w592853 {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : w816164 M}
    (hC : w560912.w469112 (fun b : Bool => if b then N₂.up else N₁.up)
        (fun b => if b then N₂.w807418 else N₁.w807418))
    {y : M.F} (hk : w560912.w746031 (N₁.up ⊞₂ N₂.up) (N₁.w807418 ⊞₂ N₂.w807418) y) {c : ℝ} (hF : N₁.v286093 p D c y)
    (t : Kˣ) :
    w623087 (w287216 (N₁.tor p D t⁻¹) • y) (w287216 (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.w957648
  have H₁ : w509382 C fun q => q false :=
    ⟨measurable_pi_apply _, w960171.w095080 C (measurable_pi_apply _) fun a =>
        (coord false a).1⟩
  have H₂ : w509382 C fun q => q true :=
    ⟨measurable_pi_apply _, w960171.w095080 C (measurable_pi_apply _) fun a =>
        (coord true a).1⟩
  have e₁ : w094551 H₁ = N₁ := w631184 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : w094551 H₂ = N₂ := w631184 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (w094551 (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.w499190 _ = C.w499190 _ ⊞₂ C.w499190 _
    rw [← C.w246466]
    exact congrArg C.w499190 eL
  have w807418 : (w094551 (H₁.add H₂)).w807418 = N₁.w807418 ⊞₂ N₂.w807418 := by
    rw [← e₁, ← e₂]
    show C.w499190 _ = C.w499190 _ ⊞₂ C.w499190 _
    rw [← C.w246466, ← neg_add]
    exact congrArg (fun f => C.w499190 (-f)) eL
  have w990904 : (w094551 (H₁.add H₂)).w746031 y := by
    show w560912.w746031 _ _ y
    rw [up, w807418]
    exact hk
  have F₀ : (w094551 (H₁.add H₂)).v286093 p D 0 y := w816164.v286093.w574338 w990904
  have F₁ : (w094551 H₁).v286093 p D c y := e₁ ▸ hF
  have F₂ : (w094551 H₂).v286093 p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := w796761 H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [w668163 H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : w287216 ((w094551 (H₁.add H₂)).tor p D t) • y = y :=
    w963078 fun a => by rw [w816164.w808315]; exact w816164.w522434 (w990904 a) _
  have w305471 := w950161 H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at w305471
  have := w305471.symm.smul (w287216 (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end w894073
end w439130.w906888.w565755

end

end

section

open Filter
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888

theorem w328417 (comm : w205921) (w990904 : w356957) (w253013 : w336758) :
    w298881 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t w920358 N N' hc w418967 hunif w070485 w070265 w435227 w516984
  obtain ⟨c', hc'⟩ := w253013 p W Dg S U lam m hU hI ok o ho ι c w920358 N' hc w418967 hunif w435227 w516984
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' w070485 w070265 w435227 w516984
  have hk := w990904 p W Dg S U lam m hU hI ok o ho ι c w920358 N N' hc w418967 hunif w070485 w070265 w435227 w516984
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : w717125 D t⁻¹ = (w717125 D t)⁻¹ := by simp [w717125]
  rw [e]
  exact w894073.w592853 (Fact.out : p.Prime).ne_zero hC hk hD (w717125 D t)

end w439130.w906888.w565755

end

end

noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888

theorem w955898 (w581994 : w401407) (levels : w319562)
    (comm : w205921)
    (w990904 : w356957) (w253013 : w336758) (w926195 : w674444)
    (standard : w947002)
    (move : w010852) (w051482 : w268939) : w587297 :=
  fun lim => standard (w926195 lim w581994 (levels move w051482) (w328417 comm w990904 w253013))

end w439130.w906888.w565755

end
