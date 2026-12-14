import P.M31363
import P.M92289

set_option autoImplicit false
noncomputable section
namespace w399838.w060607
open MvPolynomial

theorem w325292 {k R : ℕ} (h : 4 * k ≤ R) : w857491^[k] R ≤ A 1 R := (w844177 h).trans (ack_le_ack (by omega) le_rfl)
theorem w461592 {k R : ℕ} (b : w524132 R) (h : k ≤ 16384 := by omega) : w857491^[k] R ≤ A 1 R := w325292 (by unfold w524132 at b; omega)
section
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {x y : K} {P Q : MvPolynomial σ K} {s : Finset α}
theorem w758391 (h : w123946 R x) (l : R ≤ R') : w123946 R' x := w943200.mono h l
theorem w008539 (h : w123946 R x) : 1 ≤ R := w943200.v585129 h
theorem w511838 {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : w123946 R (c : K) := w196173 h p
theorem w031921 (p : 1 ≤ R) : w123946 R (0 : K) := w552403 p
theorem w467931 (h : w123946 R x) (h' : w123946 R y) (l : 2 ≤ R) : w123946 (w857491^[4] R) (x + y) := w943200.add h h' l
theorem w722621 (h : w123946 R x) (h' : w123946 R y) (l : 2 ≤ R) : w123946 (w857491^[4] R) (x * y) := w943200.mul h h' l
theorem w430289 {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, w123946 R (f a)) : w123946 (w857491^[4] R) (∑ a ∈ s, f a) := w464795 c h
theorem w924825 {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, w123946 R (f a)) : w123946 (w857491^[4] R) (∏ a ∈ s, f a) := w602807 c h
theorem w172116 (h : v071449 R P) (l : R ≤ R') : v071449 R' P := w467740.mono h l
theorem w907492 (h : w123946 R x) : v071449 R (C x : MvPolynomial σ K) := w016089 h
theorem w913296 (l : 1 ≤ R) (i : σ) : v071449 R (X i : MvPolynomial σ K) := w278956 l i
theorem w530893 {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, v071449 R (f a)) : v071449 (w857491^[4] R) (∑ a ∈ s, f a) := w895108 c h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem w791833 {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, v071449 R (f a)) : v071449 (w857491^[8] R) (∏ a ∈ s, f a) :=
  w041659 n c h
theorem w234773 (h : v071449 R P) (h' : v071449 R Q) (l : 2 ≤ R) : v071449 (w857491^[8] R) (P * Q) := w467740.mul n h h' l
theorem w012922 [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, v071449 R (f i)) (t : v071449 R T) : v071449 (w857491^[28] R) (bind₁ f T) := w590329 n n' l h t
end
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem w128281 (h : w123946 R z) : w123946 R z⁻¹ := w943200.v308409 h
theorem w084747 {p : Polynomial K} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i, w123946 R (p.coeff i)) (e : p.eval z = 0) :
    w123946 (w857491^[8] R) z := w208141 l p0 d h e

end w399838.w060607
