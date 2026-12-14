import P.M03104
import P.M86607
import P.M02182
import P.M13554
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w662836
open Matrix w581521.L w581521.w476069
open w692049 (w555103)
open v011509 (w112899)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
variable {O} {E E' E'' : Matrix (Fin n) b F}
variable {A A' g g' : w427199 n F}
variable {H : w555103 n l} {μ : Fin l → ℤ}
def w481969 : Prop := w380013.w453426 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → w161820 H O.toSubring ∧ ∀ A A' : w427199 n F, w954675 H.L A → A * A' = 1 →
    w231743 O (A * w071842 F H μ 1 * A') → w231743 O (A * w071842 F H (-μ) 1 * A') →
    ∃ m m', w954675 H.L m' ∧ m' * m = 1 ∧ m' ∈ w681938 H F (w095070 ⊤ μ) ∧ w231743 O (A * m) ∧ w231743 O (m' * A')
theorem w289932 : w481969 := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := w110075 n l H σ
  obtain ⟨c', h'⟩ := v011509.w656754 σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := v011509.w684264 (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.tow161820, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact w454723 γ w a e (w749008 (γ.map O.toSubring.subtype).two ▸ hk) (w231743.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
end w581521.w556393.w662836
