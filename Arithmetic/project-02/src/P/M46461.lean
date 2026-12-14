import Mathlib

noncomputable section

namespace w439130.w902588.w647378.w671421

open Filter Polynomial

abbrev w116702 (β : Type) : Type := Germ ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) β

variable {A B : Type}

def w369126 [Semiring A] [Semiring B] (φ : ℕ → A →+* B) : w116702 A →+* w116702 B where
  toFun g := Germ.map₂ (fun (ψ : A →+* B) a => ψ a) (φ : w116702 (A →+* B)) g
  map_one' := congrArg (fun g : ℕ → B => (g : w116702 B)) (funext fun n => map_one (φ n))
  map_mul' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : w116702 B)) (funext fun n => map_mul (φ n) (a n) (b n))
  map_zero' := congrArg (fun g : ℕ → B => (g : w116702 B)) (funext fun n => map_zero (φ n))
  map_add' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : w116702 B)) (funext fun n => map_add (φ n) (a n) (b n))

theorem w344204 [Semiring A] [Semiring B] (φ : ℕ → A →+* B) (a : ℕ → A) :
    w369126 φ (a : w116702 A) = ((fun n => φ n (a n) : ℕ → B) : w116702 B) := rfl

def v930599 (A : Type) [Semiring A] : A →+* w116702 A :=
  (Germ.coeRingHom _).comp (Pi.constRingHom ℕ A)

theorem v028236 [Semiring A] (a : A) : v930599 A a = ((fun _ => a : ℕ → A) : w116702 A) := rfl

theorem w181188 [Semiring A] [Semiring B] (φ : ℕ → A →+* B)
    (h : ∀ n, Function.Injective (φ n)) : Function.Injective (w369126 φ) := by
  intro a b
  refine Germ.inductionOn₂ a b fun a b hab => ?_
  rw [w344204, w344204, Germ.coe_eq] at hab
  exact Germ.coe_eq.mpr (hab.mono fun n hn => h n hn)

theorem w262212 {F : Type} [Field F] (a b : ℕ → F) :
    ((fun n => a n / b n : ℕ → F) : w116702 F) = (a : w116702 F) / b := rfl

theorem w393495 {a b : ℕ → A} (h : (a : w116702 A) = b) : {n | a n = b n}.Infinite :=
  fun hf => hf.notMem_hyperfilter (Germ.coe_eq.mp h)

def w992653 (A : Type) [CommSemiring A] : (w116702 A)[X] →+* w116702 A[X] :=
  eval₂RingHom (w369126 fun _ => C) (v930599 _ X)

theorem w253496 [CommSemiring A] (p : (w116702 A)[X]) (k : ℕ) :
    Germ.map (fun q : A[X] => q.coeff k) (w992653 A p) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, ← hp, ← hq]
    refine Germ.inductionOn₂ (w992653 A p) (w992653 A q) fun a b => ?_
    exact congrArg (fun g : ℕ → A => (g : w116702 A)) (funext fun n => coeff_add _ _ _)
  | monomial m a =>
    refine Germ.inductionOn a fun a => ?_
    rw [w992653, coe_eval₂RingHom, eval₂_monomial, w344204, v028236, ← Germ.coe_pow,
      ← Germ.coe_mul, Germ.map_coe, coeff_monomial]
    by_cases hk : m = k
    · subst hk
      simp only [↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : w116702 A)) (funext fun n => by simp)
    · simp only [hk, ↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : w116702 A)) (funext fun n => by simp [coeff_X_pow, Ne.symm hk])

theorem w921357 [CommRing A] : Function.Injective (w992653 A) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext k
  rw [← w253496, hp, Polynomial.coeff_zero]
  exact congrArg (fun g : ℕ → A => (g : w116702 A)) (funext fun _ => Polynomial.coeff_zero k)

theorem w947862 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (t : ℕ → F)
    (ht : ∀ n, Transcendental Ω (t n)) :
    Function.Injective (eval₂RingHom (w369126 fun _ => algebraMap Ω F) (t : w116702 F)) := by
  have he : eval₂RingHom (w369126 fun _ => algebraMap Ω F) (t : w116702 F) =
      (w369126 fun n => eval₂RingHom (algebraMap Ω F) (t n)).comp (w992653 Ω) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · refine Germ.inductionOn a fun a => ?_
      simp [w992653, w344204]
    · simp [w992653, v028236, w344204]
  rw [he]
  refine (w181188 _ fun n => ?_).comp w921357
  have := transcendental_iff_injective.mp (ht n)
  exact fun a b h => this (by simpa [aeval_def] using h)

end w439130.w902588.w647378.w671421
