import P.M98726
import P.M51156

noncomputable section
namespace w439130.w335420
open w351061 AlgebraicGeometry NumberField Module w439130.V w439130.V.w618655 w439130.V.w052580 w439130.V.w121505 w439130.v875870
open w439130.v875870.w604267 w439130.w777336 w667230 Real

def v538031 (g : ℕ) : ℕ := 10 ^ 10 * (g + 2) ^ 2
def w953988 (g : ℕ) : ℕ := size (v538031 g + w353121 (g + 1) 2)
def w362116 (g n : ℕ) : ℕ := w953988 g + (Nat.log 2 (n + 1) + 1)
def v301926 (g : ℕ) : ℕ := 2 ^ (w953988 g + 1)
def w991152 (g : ℕ) : ℕ+ := w630835 1 (size (g + 1 + w353121 (g + 1) 5))
def w815504 (g : ℕ) : ℕ+ := w630835 (w991152 g) (size (v301926 g + w353121 (v301926 g) 4)) *
  (w991152 g ^ (g + 1) * w630835 (w991152 g) (size (v301926 g + w353121 (v301926 g) 5))) *
    w630835 (w991152 g) (size (g + 1 + w353121 (g + 1) 5))
def w548268 (g n : ℕ) : ℕ := w719260 3 (10 ^ 15 * (w333433 (v817492.w522146 0)^[9] g (w362116 g n) + 1) ^ 5)

def w909604 {K : Type} [Field K] [CharZero K] {n s r : ℕ} (D : Fin n → Derivation ℚ K K) (Φ : Set K)
    (t : Fin s → K) (φ κ : K) (c : ℚ≥0) (h j : Fin r → K) : Prop :=
  (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 → ∀ O : ValuationSubring K, w032380 O t → ∃ (u : Fin n → K) (i : Fin r),
    let b := (κ / (φ * j l)) ^ c.den * h i ^ c.num * w693344 D u ^ c.den
    (∀ a, u a ∈ Φ) ∧ w693344 D u ∈ Φ ∧ b ∈ Φ ∧ 1 ≤ O.valuation b

def w365609 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s)
  (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.v211053) (φ κ : V.K) (i : Fin (q + 1))
  (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin g → V.K), 𝒜.v074912 g → (∃ x, x ∈ (𝒜.U i).1) →
  (∀ a b, w107538 b (𝒜.τ a) = if a = b then 1 else 0) → K.w943873 (φ • v633096 𝒜.τ) → w854558 g 𝒜.τ φ →
  𝒜.w148481 g K i κ → w959603 Y c W → c.num + c.den ≤ g → w085055 Y (𝒜.U i) h →
  w085055 W (𝒜.U i) j → (∀ l, w854558 g 𝒜.τ (h l) ∧ w854558 g 𝒜.τ (j l)) →
    w909604 w107538 {f | w854558 (size (v538031 g)) 𝒜.τ f} (𝒜.t i) φ κ c h j

def w858137 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s r : ℕ) (Φ : Set 𝒢.K)
  (t : Fin s → 𝒢.K) (φ κ : 𝒢.K) (c : ℚ≥0) (h j : Fin r → 𝒢.K) (w : w877358 F) (N : ℕ+), 𝒢.w131981 a 2 L 0 → Φ.Finite →
  s + Φ.ncard ≤ a → (∀ u ∈ Φ, 𝒢.w799124 2 L u) → (∀ i, t i ∈ Φ) → φ ∈ Φ → κ ∈ Φ → (∀ i, h i ∈ Φ ∧ j i ∈ Φ) →
  w909604 𝒢.D Φ t φ κ c h j → (∀ i, w.norm (𝒢.z.val (t i)) ≤ w.bound N) →
    𝒢.w746658 Φ (w630835 N (size (L + w353121 a 4))) w (-log (w.norm (𝒢.z.val κ / 𝒢.z.val φ)) +
      (-(c : ℝ) * log (⨆ i, w.norm (𝒢.z.val (h i))) + log (⨆ i, w.norm (𝒢.z.val (j i))) - w.w370835))

def w268581 : Prop := ∀ e err, w637914 e err →
  w335420.w662566 (fun g n d => e g (w362116 g n) d + size (v301926 g + w353121 (v301926 g) 3))
    fun g n d L => err g (w362116 g n) d L + d * (1 + 2 * log (w815504 g : ℕ))

def w978942 : Prop := ∀ g n d, let c := size (v301926 g + w353121 (v301926 g) 3) + 2 * Nat.log 2 (w815504 g) + 4
  w548268 g n + c ≤ w323711 g n ∧ w160121 (g + d) (w362116 g n) + (d + 1) * c ≤ w323711 (g + d) n ∧
    w323711 (g + d) g ≤ w995611 (g + d)

def w714136 : Prop := w682922 → w534333.w991617 → w535275 →
  (∀ g, w269328 (g + 1) (w127987 (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1)]) → w365609
def w003885 : Prop := w110534 → w311652 → w121505.w819699 → w858137
def w966685 : Prop := w110534 → w945519 → w311652 → w345948 → w686567 → w882758 →
  w777336.w242247 → w622459 → w121505.w780227 → w121505.w071911 → w365609 → w858137 →
  w268581
def w670162 : Prop := v817492.w575420 → w978942
def w380228 : Prop := w978942 →
  ((w335420.w662566 (fun g n d => w160121 (g + d) (w362116 g n) + size (v301926 g + w353121 (v301926 g) 3))
      fun g n d L => L + w160121 (g + d) (w362116 g n) + d * (1 + 2 * log (w815504 g : ℕ))) →
    w335420.w182471 ∧ w532780 w995611) ∧
  ((w335420.w662566 (fun g n _ => w548268 g n + size (v301926 g + w353121 (v301926 g) 3)) fun g n d L =>
      w548268 g n * (d * (1 + log d) ^ w548268 g n + L) + d + d * (1 + 2 * log (w815504 g : ℕ))) →
    w432065)
def w692673 : Prop := w110534 → v875870.w572412 → w725322 → w945519 → w893318 →
  w179014 → w558349 → v875870.w128115 → w064737 → w463130 →
  w604267.w128115 → ∀ G₀, w096485 G₀ → w432065 → w405105
def w112548 : Prop := v817492.w575420 → ∀ g j, w752950 g j ≤ w544595 g j

end w439130.w335420
