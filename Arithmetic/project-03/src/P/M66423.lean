module
public import P.M01815

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial

def w357467 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m N : ℕ) :
    w300491 p (Fin N) (v129527 K fun _ : Fin (N + 1) => m + 1) :=
  fun i => w229949 p (m + 1) (w317477 p (fun _ : Fin (N + 1) => m + 1) K 0) *
    w317477 p (fun _ : Fin (N + 1) => m + 1) K i.succ

def w772955 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ) (β : Type) [Fintype β]
    (c : β → WittVector p K) (l : β → ι), ∀ j < n,
    ∀ a ∈ ((∑ b, WittVector.map (C : K →+* v129527 K fun _ : ι => n) (c b) *
        w317477 p (fun _ : ι => n) K (l b)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 ∈ Set.range l) ∧ v957260 p 1 a = (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n

def w348946 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (i : Fin N), ∀ j < m + 1,
    ∀ a ∈ ((w357467 p K m N i).coeff j).support,
      w731930 p a 0 = m * p ^ j ∧ w731930 p a i.succ = p ^ j ∧ ∀ k : Fin N, k ≠ i → w731930 p a k.succ = 0

def w970549 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι] (n N : ℕ) (c : Fin N → WittVector p K)
    (u e : ι) (y : Fin N → ι), u ≠ e → (∀ k, y k ≠ u ∧ y k ≠ e) → Function.Injective y → ∀ j < n,
    ∀ a ∈ ((w317477 p (fun _ : ι => n) K u - w317477 p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* v129527 K fun _ : ι => n) (c k) * w317477 p (fun _ : ι => n) K (y k)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) ∧
      w731930 p a u + w731930 p a e = p ^ j ∧ w731930 p a u + ∑ k, w731930 p a (y k) = p ^ j

def w094305 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (P : v129527 K fun _ : Fin N => m + 1) (γ : ℝ),
    P ∈ w548977 p (fun _ : Fin N => m + 1) K 1 γ → ∃ W : ℕ, (P ≠ 0 → (W : ℝ) = γ * (p : ℝ) ^ m) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : w300491 p (Fin N) S) (x : S),
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) P =
          x ^ W * ev K (fun _ : Fin N => m + 1) z P

def w172714 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (w139207 : Matrix (Fin N) (Fin N) (WittVector p K)),
    w139207.det.coeff 0 ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] (z : w300491 p (Fin N) S)
      (P : v129527 K fun _ : Fin N => m + 1),
      ev K (fun _ : Fin N => m + 1) (fun i => ∑ j, WittVector.map (algebraMap K S) (w139207 i j) * z j)
          (ev K (fun _ : Fin N => m + 1) (w258180 p K m N w139207⁻¹) P) = ev K (fun _ : Fin N => m + 1) z P

end w439130.v447140.v804606
