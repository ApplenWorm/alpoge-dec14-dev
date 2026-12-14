import P.M94097
import P.M63081
import P.M89814

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432 w242173.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ v790910.w300491 B (e.comp (algebraMap M w340002))} {σ : RingAut ℂ}
namespace w521204

open w242173.K.w561525
variable {τ : RingAut ℂ} {a a' a'' b b' : V (Fin g)} {n : ℕ}

theorem w803498 : a ∈ w433119 g ↔ ∃ l, w502884 l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' w502884 fun _ _ => w240570 _ _).range.closure_eq a :)

noncomputable def v381367 (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem w757262 (i) : v381367 g i ∈ w433119 g := by
  rcases i with i | i
  · exact w803498.2 ⟨(Pi.single i 1, 0), by rw [w047407]; ext j <;> simp [v381367]⟩
  · exact w803498.2 ⟨(0, Pi.single i 1), by rw [w547102]; ext j <;> simp [v381367]⟩

theorem w151758 {G : AddSubgroup (V (Fin g))} (h : ∀ i, v381367 g i ∈ G) : w433119 g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := w803498.1 ha
  rw [← (v381367 g).sum_repr (w502884 l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [v381367, w502884, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [v381367, w502884, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem w775124 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    w988684 j σ a a' ↔ v790910.w300491.map B _ (w509223 hσ) (j a) = j a' :=
  ⟨fun k => v790910.w300491.ext k, fun k => congrArg v790910.w300491.v207258 k⟩

variable (j) in
def Int (A : LinearMap.BilinForm ℝ (V (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n

noncomputable def w582664 (g : ℕ) : LinearMap.BilinForm ℝ (V (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * sym a b) (fun _ _ _ => by rw [w728276, mul_add])
    (fun _ _ _ => by rw [w370283, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [w668331, mul_add])
    fun _ _ _ => by rw [w542873, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (V (Fin g))}

theorem w937746 {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • v381367 g i) (m • v381367 g i') = A' (m • v381367 g i) (m • v381367 g i')) : A = A' :=
  LinearMap.ext_basis (v381367 g) (v381367 g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end w521204

end w239205.T
