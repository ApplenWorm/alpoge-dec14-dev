import P.M91906

noncomputable section

open MvPolynomial

namespace w439130.w772194.v795747.w967689

inductive v696134 (n M R : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | lift (j : Fin n) (r : Fin R)
  | zeta
  | w683702
  | w172235
  | w793990
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M R P : ℕ}

def w087580 (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (c : Fin n → Fin R → K) (ζ v m : K) : v696134 n M R → K
  | .frame a i => w540563 x D a i
  | .coord j => ξ j
  | .lift j r => c j r
  | .zeta => ζ
  | .w683702 => ζ⁻¹
  | .w172235 => v⁻¹
  | .w793990 => m⁻¹

def w137665 (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    Fin (n + 1) → Fin P → MvPolynomial (v696134 n M R) k :=
  Fin.cons (fun a => rename (v696134.frame 0) (u a)) fun j a =>
    ∑ r, X (v696134.lift j r) * rename (v696134.frame 0) (θ r a)

variable (k) in
def w118867 : Fin (n + 1) → MvPolynomial (v696134 n M R) k :=
  Fin.cons 1 fun j => X (v696134.coord j)

theorem w447835 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N : ℕ}
    (V : Fin r → Fin N → A) (α : Fin r → Fin N) :
    f (v015178 V α) = v015178 (fun a b => f (V a b)) α := by
  simp only [v015178, RingHom.map_det]
  congr 1

theorem w895545 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → A) (y : Fin N → A) (V : Fin r → Fin Q → A) :
    f (v137121 l y V) = v137121 (fun i α => f (l i α)) (fun i => f (y i)) fun a b => f (V a b) := by
  simp only [v137121, map_sum, map_mul, w447835]

variable {A : Type} [CommRing A] [Algebra k A]

theorem w389597 {ι : Type} (w : ι → A) {r N : ℕ} (V : Fin r → Fin N → MvPolynomial ι k)
    (α : Fin r → Fin N) : aeval w (v015178 V α) = v015178 (fun a b => aeval w (V a b)) α :=
  w447835 (aeval w).toRingHom V α

theorem w505649 {ι : Type} (w : ι → A) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → MvPolynomial ι k)
    (y : Fin N → MvPolynomial ι k) (V : Fin r → Fin Q → MvPolynomial ι k) :
    aeval w (v137121 l y V) =
      v137121 (fun i α => aeval w (l i α)) (fun i => aeval w (y i)) fun a b => aeval w (V a b) :=
  w895545 (aeval w).toRingHom l y V

theorem w074301 (w : v696134 n M R → A) (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    (fun b a => aeval w (w137665 θ u b a)) =
      Fin.cons (fun a => aeval (fun i => w (.frame 0 i)) (u a)) fun j a =>
        ∑ r, w (.lift j r) * aeval (fun i => w (.frame 0 i)) (θ r a) := by
  funext b a
  cases b using Fin.cases with
  | zero => simp [w137665, aeval_rename, Function.comp_def]
  | succ j => simp [w137665, aeval_rename, Function.comp_def]

theorem w488603 (w : v696134 n M R → A) (i : Fin (n + 1)) :
    aeval w (w118867 k i) = (Fin.cons 1 fun j => w (v696134.coord j) : Fin (n + 1) → A) i := by
  cases i using Fin.cases with
  | zero => simp [w118867]
  | succ j => simp [w118867]

theorem w794514 [Algebra k ℂ] {N : ℕ} (y : v506607 N) (G : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) G) = aeval y G := by
  rw [eval_map, aeval_def]

end w439130.w772194.v795747.w967689
