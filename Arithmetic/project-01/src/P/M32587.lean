import P.M55994

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def w388550 {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (𝔅 : Submodule K S) :
    Submodule K (MvPolynomial σ S) where
  carrier := {f | ∀ b, f.coeff b ∈ 𝔅}
  add_mem' ha hb b := by simpa using 𝔅.add_mem (ha b) (hb b)
  zero_mem' b := by simp
  smul_mem' a f hf b := by simpa using 𝔅.smul_mem a (hf b)

def w664170 (S ι κ : Type) [CommRing S] :
    Matrix ι κ (WittVector p (v129527 S fun _ : ι × κ => m + 1)) :=
  fun l k => w317477 p (fun _ : ι × κ => m + 1) S (l, k)

def w673783 {R ι κ : Type} [CommRing R] [DecidableEq κ] (a : ι → ℕ) (k : κ)
    (ν : Matrix ι κ (WittVector p R)) : Matrix ι κ (WittVector p (v129527 R fun _ : ι => m + 1)) :=
  fun l k' => if k' = k then (a l : WittVector p _) + w317477 p (fun _ : ι => m + 1) R l
    else WittVector.map C (ν l k')

end Defs

def w150575 : Prop := w901800 → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ d : ℕ)
  (K S ι κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ]
  [DecidableEq κ] (Q : w007973 K (m + 1) ι) (x : w300491 p ι S) (𝔅 : Submodule K S)
  (I : v174850 fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → Q ∈ w271546 p _ K 1 d → w135607 p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m →
    ∃ G : v129527 (v129527 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1,
      (∀ ν : Matrix ι κ (WittVector p S), (w578634 p m x ν Q).coeff I =
        ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom)) ∧
      (∀ a : ι → ℕ, ev (v129527 S fun _ : ι × κ => m + 1) _
          (fun l => (a l : WittVector p (v129527 (v129527 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
            w317477 p _ _ l) G =
        (w578634 p m (w300491.map C (w300491.map C x)) (w673783 p m a k (w664170 p m S ι κ)) Q).coeff
          I) ∧
      (∀ γ, G.coeff γ ∉ w388550 𝔅 →
        2 * Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
          Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) ∧
      ∀ γ b, (G.coeff γ).coeff b ≠ 0 → v957260 p 1 γ + v957260 p 1 b ≤ d

def w112634 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m B T : ℕ) (K R ι κ : Type) [Field K]
  [CharP K p] [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ] [DecidableEq κ]
  (Q : w007973 K (m + 1) ι) (x : w300491 p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ)
  (I : v174850 fun _ : κ => m + 1), (∀ l, 1 ≤ a l ∧ a l ≤ B) → w147029 p m B T Q →
  (T + 1) * p ^ m ≤ w731930 p I k →
    ∀ c ∈ ((w578634 p m (w300491.map C x) (w673783 p m a k ν) Q).coeff I).support,
      p ^ m ≤ Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) c

def w255762 : Prop := w668204 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ) (K ι : Type) [Field K]
  [CharP K p] [Fintype ι] (f : v129527 K fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ b ∈ f.support,
    2 * Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b < p ^ m ∧
      Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
    ∀ c ∈ (ev K _ (fun l => (a l : WittVector p (v129527 K fun _ : ι => m + 1)) + w317477 p _ K l) f).support,
      p ^ m ≤ Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) c) →
  f = 0

def w501832 : Prop := w255762 → w668204 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ)
  (K A ι : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Fintype ι] (Z : Submodule K A)
  (G : v129527 A fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ γ, G.coeff γ ∉ Z →
    2 * Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
      Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) → ∀ c,
    (ev A _ (fun l => (a l : WittVector p (v129527 A fun _ : ι => m + 1)) + w317477 p _ A l) G).coeff c ∉ Z →
      p ^ m ≤ Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) c) →
  ∀ γ, G.coeff γ ∈ Z

def w202577 : Prop := v748001.w800262 → ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ)
  (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (k : κ)
  (G : v129527 (v129527 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1), (∀ l a, w130144 p K (m + 1) w c (ν l a)) →
  (∀ γ, G.coeff γ ∈ w388550 𝔅) → (∀ γ b, (G.coeff γ).coeff b ≠ 0 → v957260 p 1 γ + v957260 p 1 b ≤ d) →
    ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) ∈
      𝔅 * w714333 p K (m + 1) w (c * d : ℕ)

end w439130.w078010
