import P.M56032

noncomputable section

open MvPolynomial

namespace w439130.w772194.w967689

open w439130.w772194

inductive v696134 (n M : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | zeta
  | w683702
  | w172235
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M : ℕ}

def w087580 (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (ζ v : K) :
    v696134 n M → K
  | .frame a i => w540563 x D a i
  | .coord j => ξ j
  | .zeta => ζ
  | .w683702 => ζ⁻¹
  | .w172235 => v⁻¹

variable (k) in
def w976284 (α : Fin (n + 1) → Fin (M + 1)) : MvPolynomial (v696134 n M) k :=
  v015178 (fun a i => X (v696134.frame a i)) α

def w824052 (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) : MvPolynomial (v696134 n M) k :=
  v137121 (fun i α => C (c i α)) (fun i => X (v696134.frame 0 i)) fun a i => X (v696134.frame a i)

variable (k) in
def w118867 : Fin (n + 1) → MvPolynomial (v696134 n M) k :=
  Fin.cons 1 fun j => X (v696134.coord j)

variable {A : Type} [CommRing A] [Algebra k A]

theorem w295146 (w : v696134 n M → A) (α : Fin (n + 1) → Fin (M + 1)) :
    aeval w (w976284 k α) = v015178 (fun a i => w (v696134.frame a i)) α := by
  simp only [w976284, v015178, AlgHom.map_det]
  congr 1
  ext a b
  simp [AlgHom.mapMatrix_apply]

theorem w796005 (w : v696134 n M → A) (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) :
    aeval w (w824052 c) =
      v137121 (fun i α => algebraMap k A (c i α)) (fun i => w (v696134.frame 0 i)) fun a i => w
          (v696134.frame a i) := by
  simp only [w824052, v137121, map_sum, map_mul, aeval_C, aeval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [show v015178 (fun a i => (X (v696134.frame a i) : MvPolynomial (v696134 n M) k)) α = w976284 k
      α from rfl,
    w295146]

theorem w488603 (w : v696134 n M → A) (i : Fin (n + 1)) :
    aeval w (w118867 k i) = (Fin.cons 1 fun j => w (v696134.coord j) : Fin (n + 1) → A) i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [w118867]

end w439130.w772194.w967689
