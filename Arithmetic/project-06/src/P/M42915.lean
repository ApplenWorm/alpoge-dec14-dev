module
public import P.M69096

public section

noncomputable section

namespace w439130.v875870

namespace w640785

variable {R : Type} [CommRing R] (I : Ideal R) (d : Derivation ℤ R R)

theorem w549806 (n : ℕ) (a : R) :
    a ∈ (I ^ n • ⊤ : Submodule R R) ↔ a ∈ I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem w207734 (n : ℕ) : ∀ a ∈ I ^ (n + 1), d a ∈ I ^ n := by
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ hx) ?_
      rw [pow_succ, mul_comm y]
      exact Ideal.mul_mem_mul (ih x hx) hy
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

theorem w673014 {n : ℕ} {a b : R}
    (h : (Submodule.Quotient.mk a : R ⧸ (I ^ (n + 1) • ⊤ : Submodule R R)) = Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk (d a) : R ⧸ (I ^ n • ⊤ : Submodule R R)) = Submodule.Quotient.mk (d b) := by
  rw [Submodule.Quotient.eq, w549806] at h ⊢
  rw [← map_sub]
  exact w207734 I d n _ h

def w064466 {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) : R :=
  (Submodule.Quotient.mk_surjective _ q).choose

theorem w295622 {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) :
    Submodule.Quotient.mk (w064466 I q) = q :=
  (Submodule.Quotient.mk_surjective _ q).choose_spec

def v538031 (x : AdicCompletion I R) (n : ℕ) : R ⧸ (I ^ n • ⊤ : Submodule R R) :=
  Submodule.Quotient.mk (d (w064466 I (x.val (n + 1))))

theorem w748756 (x : AdicCompletion I R) (n : ℕ) (a : R) (ha : Submodule.Quotient.mk a = x.val (n + 1)) :
    v538031 I d x n = Submodule.Quotient.mk (d a) :=
  w673014 I d ((w295622 I _).trans ha.symm)

theorem w655145 (x : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) :
    AdicCompletion.transitionMap I R hmn (v538031 I d x n) = v538031 I d x m := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  rw [w748756 I d x n a ha, w748756 I d x m a ?_]
  · rfl
  · rw [← x.2 (Nat.succ_le_succ hmn), ← ha]
    rfl

def v973109 (x : AdicCompletion I R) : AdicCompletion I R :=
  ⟨v538031 I d x, fun hmn => w655145 I d x hmn⟩

theorem w854687 (x : AdicCompletion I R) (n : ℕ) (a : R)
    (ha : Submodule.Quotient.mk a = x.val (n + 1)) : x.val n = Submodule.Quotient.mk a := by
  rw [← x.2 (Nat.le_succ n), ← ha]
  rfl

theorem w357288 (x y : AdicCompletion I R) : v973109 I d (x + y) = v973109 I d x + v973109 I d y := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show v538031 I d (x + y) n = v538031 I d x n + v538031 I d y n
  rw [w748756 I d (x + y) n (a + b) ?_, w748756 I d x n a ha, w748756 I d y n b hb, map_add,
    Submodule.Quotient.mk_add]
  rw [Submodule.Quotient.mk_add, ha, hb]
  rfl

theorem w399593 (x y : AdicCompletion I R) :
    v973109 I d (x * y) = x • v973109 I d y + y • v973109 I d x := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show v538031 I d (x * y) n = x.val n * v538031 I d y n + y.val n * v538031 I d x n
  rw [w748756 I d (x * y) n (a * b) ?_, w748756 I d x n a ha, w748756 I d y n b hb,
    w854687 I x n a ha, w854687 I y n b hb, Derivation.leibniz]
  · rfl
  · rw [AdicCompletion.val_mul, ← ha, ← hb]
    rfl

def w459871 : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R) :=
  Derivation.mk' (AddMonoidHom.mk' (v973109 I d) (w357288 I d)).toIntLinearMap (w399593 I d)

theorem w761359 (a : R) :
    w459871 I d (algebraMap R _ a) = algebraMap R _ (d a) := by
  refine AdicCompletion.ext fun n => ?_
  show v538031 I d (algebraMap R _ a) n = _
  rw [w748756 I d _ n a rfl]
  rfl

end w640785

theorem w155768 : w640785 := by
  intro R _ I d
  exact ⟨w640785.w459871 I d, w640785.w761359 I d⟩

end w439130.v875870
