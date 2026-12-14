import P.M08226

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def w611353 [DecidableEq ι] (x : w300491 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l = l' then x l else 0

def w192397 (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : w300491 p (Option ι) (v129527 S fun _ : Option ι => m + 1) :=
  let Y := w317477 p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * w700826 p h (-e l) n - 1
end Defs

def w810442 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : w007973 K (m + 1) ι) (e : ι → ℤ) (x : w300491 p ι S) (u₁ : WittVector p S)
  (I : v174850 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (w578634 p m x (w611353 p x u₁ e δ) Q).coeff I = ∑ J ∈ (w504028 p m Q x u₁ e δ n).support,
      (w504028 p m Q x u₁ e δ n).coeff J * (ev K _ (w192397 p m u₁ e δ n) (monomial J 1)).coeff I

def w341593 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    w714333 p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def w250204 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : v174850 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (w192397 p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ w714333 p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def w924676 : Prop := v697191 → w810442
def w392437 : Prop := v748001.w800262 → v697191 → w341593
def w004678 : Prop := v748001.w800262 → v697191 → w341593 → w250204
def w677243 : Prop :=
  v748001.w800262 → w901800 → w810442 → w250204 → w966617

end w439130.w078010
