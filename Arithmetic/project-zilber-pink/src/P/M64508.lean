import P.M43018
import P.M02019
import P.M34357

set_option autoImplicit false
namespace w399838.w693945
open w581521
variable {D : w063846} {R j k : ℕ} {z : ℂ}
theorem v687841 {P : ℕ → Prop} (h : ∃ c ≤ A j (A k R), P c) {i : ℕ} (e : j + k ≤ i := by decide) : ∃ c ≤ A i R, P c :=
  h.imp fun _ h => ⟨up (h.1.trans_eq w400815) e, h.2⟩
theorem w384715 {P : ℕ → Prop} (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨up h.1 e, h.2⟩
theorem w702372 {P : ℕ → Prop} (h : ∃ c ≤ R, P c) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨v381367 h.1, h.2⟩
theorem w658188 {R' : ℕ} (h : w123946 R z) (e : R ≤ R') : w123946 R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans e, fun i => (h.2.2.1 i).trans (by exact_mod_cast e), h.2.2.2⟩
theorem w957665 (B : w524132 R) (h : w117227 D R) : (w825663 D.L ℤ).det.natAbs ≤ A 6 R := (w959759 h.2).trans
  (v665522 B (w249014 B (v381367 h.1)) (w857491 B (v665522 B (v381367 h.1) (v665522 B (v381367 h.1) (v665522 B (v381367 le_rfl) (v381367 le_rfl)))) (v381367 h.1)))
end w399838.w693945
