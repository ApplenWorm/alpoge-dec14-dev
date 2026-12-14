import P.M81933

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

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630 w717044)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def w149587 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (w092630 p K x (ρ i))

def w147075 (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, w130144 p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support,
        T < a.degree

def w800910 (x : w300491 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : w007973 K (m + 1) (σ ⊕ ν)) : v129527 S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (w317477 p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def w430635 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, w130144 p K (m + 1) w c (x l)) →
  w575651 p m K w c (w092630 p K x (v882934 ρ)) →
    ∃ g, w147075 p m K w ((c + k + 2) ^ 4) T (w149587 p ρ x) g

def w876615 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : w007973 K (m + 1) (σ ⊕ ν)) (x : w300491 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : v174850 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      Q ∈ w271546 p _ K 1 k →
  (∀ l, w130144 p K (m + 1) w c (x l)) → w147075 p m K w ((c + k + 2) ^ 4) T
      (w149587 p ρ x) g →
  w135607 p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (w800910 p m x g Q).coeff I ∈ 𝔅 * w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def w716879 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : w007973 K (m + 1) (σ ⊕ ν)) (x : w300491 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : v174850 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ w271546 p _ K 1 k → w648973 p m ρ t k Q →
  (∀ l, w130144 p K (m + 1) w c (x l)) → w575651 p m K w c (w092630 p K x (v882934 ρ)) →
  w147075 p m K w ((c + k + 2) ^ 4) T (w149587 p ρ x) g → index p m Γ I ≤ T →
  ∑ i, w731930 p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (w800910 p m x g Q).coeff I ∈
      w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)) * w714333 p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)

def w559869 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
      [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : w007973 K (m + 1) (σ ⊕ ν)) (x : w300491 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : v174850 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
      Q ∈ w271546 p _ K 1 k →
  (∀ l, w130144 p K (m + 1) w c (x l) ∧ ∀ a, w130144 p K (m + 1) w c (v l a)) →
  w147075 p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (w149587 p ρ x) g →
  (∀ I' : v174850 fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (w800910 p m x g Q).coeff I' ∈ 𝔅 * w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : v174850 fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, w731930 p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (w800910 p m x g Q).coeff I' ∈
      w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)) * w714333 p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, w731930 p I a + 3 * p ^ m ≤ t * p ^ m →
      (w578634 p m x v Q).coeff I ∈
    (𝔅 ⊔ w712334 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (w092630 p K x (ρ i.1)) fun a => ∑ l, w092630 p K x (pderiv l (ρ i.1)) * v l a) *
      w714333 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def w960165 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : w007973 K (m + 1) (σ ⊕ ν)) (x : w300491 p (σ ⊕ ν) S),
  k < t → w648973 p m ρ t k Q → IsUnit (w092630 p K x (v882934 ρ)) → Q = 0

def w475466 : Prop := v748001.w800262 → w693050 → w430635
def w650876 : Prop := v748001.w800262 → v697191 → w876615
def w275460 : Prop := v748001.w800262 → v697191 → w716879
def w085168 : Prop := v748001.w800262 → v697191 → w901800 → w559869

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def w356242 (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : w300491 p (σ ⊕ ν) (v129527 S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * w317477 p (fun _ : κ => m + 1) S a

def w161160 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : w300491 p (σ ⊕ ν) (v129527 S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (w356242 p m v) (w149587 p ρ x l)

def w978851 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : w300491 p (ν × A) S :=
  fun i => ∑ l, w092630 p K x (pderiv l (ρ i.1)) * v l i.2

def w538327 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (w978851 p ρ x v A)).toLinearMap
    (w360719 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      w271546 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def w284011 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : w007973 K (m + 1) (σ ⊕ ν))
  (x : w300491 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : v174850 fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ w271546 p _ K 1 k →
  (∀ l, w130144 p K (m + 1) w c (x l)) →
  w147075 p m K w ((c + k + 2) ^ 4) T (w149587 p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (w800910 p m x g Q).coeff I' ∈ w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def w508449 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : w007973 K (m + 1) (σ ⊕ ν)) (x : w300491 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : v174850 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ w271546 p _ K 1 k → w147075 p m K w d ((θ + k + 1) * p ^ m) (w149587 p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (w578634 p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (w161160 p m ρ x v)
        (w800910 p m x g Q)).coeff I

def w157119 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : v174850 fun _ : σ ⊕ ν => m + 1) (I : v174850 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, w130144 p K (m + 1) w c (x l) ∧ ∀ a, w130144 p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (w161160 p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, w731930 p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, w731930 p I a + U ∧ U ≤ ∑ a ∈ A, w731930 p I a),
        w538327 p m ρ x v A U * w714333 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def w063572 : Prop := v748001.w800262 → v697191 → w284011
def w636311 : Prop := v748001.w800262 → v697191 → w508449
def w240619 : Prop := v748001.w800262 → v697191 → w157119
def w214532 : Prop :=
  v748001.w800262 → w284011 → w508449 → w157119 →
    w559869

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def w700826 {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def w811749 (x : w300491 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    w300491 p ι (v129527 S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    w700826 p ((δ : WittVector p _) * WittVector.map C u₁ *
      w317477 p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + w317477 p (fun _ : Option ι => m + 1) S (some l))

def w504028 {K : Type} [Field K] [Algebra K S] (Q : w007973 K (m + 1) ι) (x : w300491 p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : v129527 S fun _ : Option ι => m + 1 :=
  ev K _ (w811749 p m x u₁ e δ n) Q

def w705243 {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : w007973 K (m + 1) ι) (e : ι → ℤ) (x u' t : w300491 p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ w271546 p _ K 1 k ∧
    w529072 p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ w575651 p m K w c u ∧
    (∀ l, w575651 p m K w c (x l)) ∧ ∀ i, w130144 p K (m + 1) w c (y i)
end Defs

def w966617 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ)
    (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : w007973 K (m + 1) ι) (e : ι → ℤ)
      (x u' t : w300491 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  w705243 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (v174850 fun _ : Option ι => m + 1) → (v174850 fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (w578634 p m x v Q).coeff I =
      ∑ J ∈ (w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support,
          (w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ w714333 p K (m + 1) w
        ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      w714333 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 5 : ℕ)

def w331467 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : w007973 K (m + 1) ι) (e : ι → ℤ)
      (x u' t : w300491 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  w705243 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → w135607 p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (w504028 p m Q x u₁ e δ
        ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * w714333 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def w596013 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : w007973 K (m + 1) ι) (e : ι → ℤ)
      (x u' t : w300491 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  w705243 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (w504028 p m Q x u₁ e δ
      ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * w714333 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) *
        (w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * w714333 p K (m + 1)
          (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
              ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def w145112 : Prop := v748001.w800262 → v697191 → w901800 →
    w966617
def w894257 : Prop := v748001.w800262 → v697191 → w331467
def w598534 : Prop := v748001.w800262 → v697191 → w596013

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def w611353 [DecidableEq ι] (x : w300491 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l =
      l' then x l else 0

def w192397 (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    w300491 p (Option ι) (v129527 S fun _ : Option ι => m + 1) :=
  let Y := w317477 p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * w700826 p
      h (-e l) n - 1
end Defs

def w810442 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : w007973 K (m + 1) ι) (e : ι → ℤ) (x : w300491 p ι S)
      (u₁ : WittVector p S)
  (I : v174850 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (w578634 p m x (w611353 p x u₁ e δ) Q).coeff I =
        ∑ J ∈ (w504028 p m Q x u₁ e δ n).support,
      (w504028 p m Q x u₁ e δ n).coeff J *
          (ev K _ (w192397 p m u₁ e δ n) (monomial J 1)).coeff I

def w341593 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    w714333 p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def w250204 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : v174850 fun _ : Option ι => m + 1),
      2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (w192397 p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ w714333 p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def w924676 : Prop := v697191 → w810442
def w392437 : Prop := v748001.w800262 → v697191 → w341593
def w004678 : Prop := v748001.w800262 → v697191 → w341593 → w250204
def w677243 : Prop :=
  v748001.w800262 → w901800 → w810442 → w250204 → w966617

end w439130.w078010

end
