module

public import P.M63302
public import P.M82434
public import P.M68071
public import P.M12358

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w080701

variable {A : v746865} {Γ Δ : Type}

theorem w070629 (hI : w595660 A) (ℓ : Nat.Primes) {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : Indep Z Z')
    {p : w142571 v642603} (hp : p.v818032) (hu : v050344 Z (A.F p)) {x : A.M.F} (hx : v050344 Z' x) (hx0 : x.v463997 = 0) :
    w316019 (A.pl ℓ) (A.F p) x = 0 := by
  have hu0 : (A.F p).v463997 = 0 := (A.tow058570.w292090 hp).1
  have hip : w530770 (A.F p) x = 0 := w145035 w512847 (w090610 hp) hu hx
  have hnn := w992500 (A.pl ℓ) hu0 hx0
  have hb := w612642 hI ℓ w512847 hp hu hx hx0
  unfold w316019 at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem w849867 (hI : w595660 A) (ℓ : Nat.Primes) {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : Indep Z Z')
    {p : w142571 v642603} (hp : p.v818032) (hu : v050344 Z (A.F p)) {x : A.M.F} (hx : v050344 Z' x) (hx0 : x.v463997 = 0)
    {y : A.M.F} (hy : y.v463997 = 0) :
    (A.pl ℓ).b y ((A.pl ℓ).v885041 x) + w530770 y (A.F p) ≤ (A.pl ℓ).b y ((A.pl ℓ).v885041 (x ⊞₂ A.F p)) := by
  have hd := w070629 hI ℓ w512847 hp hu hx hx0
  have h := w639156 (A.pl ℓ) hy hx0 (A.tow058570.w292090 hp).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end w883580
