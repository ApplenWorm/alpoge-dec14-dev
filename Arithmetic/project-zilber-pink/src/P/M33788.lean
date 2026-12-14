import P.M67198
import P.M21928

open scoped ENNReal
namespace w439130.w906888
open w357961 v747052

section w562682
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem w123822 (t : Matrix κ ι R) : w499643 n t = w869914 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [w499643, w869914, h]
  · simp [w499643, w869914, h, Ne.symm h]

omit [Fintype n] in
theorem w623961 (t : Matrix κ ι R) :
    w869914 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [w869914, Matrix.kroneckerMap_apply]
  · simp [w869914, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem w798654 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    w869914 n (s * t) = w869914 n s * w869914 n t := by
  rw [w623961, w623961, w623961, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype n] in
theorem w972361 [DecidableEq ι] : w869914 n (1 : Matrix ι ι R) = 1 := by
  rw [w623961, Matrix.one_kronecker_one]

theorem w429442 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R} (h : s * t = 1) :
    w869914 n s * w869914 n t = 1 := by
  rw [← w798654, h, w972361]
end w562682

section Flat
variable {R : Type} [CommRing R] {M : v747052 R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι] [Fintype κ]

def w917783 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.v440608 n).Sub Unit := flat.symm (U.pow (Unit × n))

theorem w724418 (U : M.Sub Unit) : flat ((w917783 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => w799330.trans <| (Sub.v998217 (M := M.v440608 n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (w542783 (B := U.pow (Unit × n))).trans Sub.v998217).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩ Sub.v998217.symm

theorem w046031 (A : (M.v440608 n).Sub ι) (B : (M.v440608 n).Sub κ) :
    flat (A.w530411 B) = ((flat A).w530411 (flat B)).v663963 (w996693 R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => w799330.trans <| (Sub.w509559 (M := M.v440608 n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.w336600.trans Sub.w509559)

omit [Fintype ι] in
theorem w057119 [DecidableEq ι] (e : κ ≃ ι) : w996693 R e.symm * w996693 R e = 1 := by
  rw [w970506, e.self_comp_symm, w382120]
end Flat

end w439130.w906888
