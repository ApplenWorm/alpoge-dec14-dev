import P.M31363
import P.M14512

set_option autoImplicit false
namespace w399838.N
variable {F : ℕ → ℕ} {α : Type} [w646213 α] {c : α} {j R a : ℕ} {x : ℝ}
theorem w163551 (g : w265480 F) (b : ℕ) : ack 6 b ≤ F b :=
  (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (g.le b)
theorem v081207 (g : w265480 F) : Sc F := ⟨g.mono, fun b => (w641148 b).trans (w163551 g b)⟩
theorem w215507 (g : w265480 F) : w736679 F := ⟨w163551 g⟩
set_option synthInstance.checkSynthOrder false in
instance [h : w901829 F 99 R c] : w536022 (w733626 F) R c := ⟨h.le⟩
instance [Sc F] : Sc (w733626 F) := inferInstanceAs (Sc (v858917 F (98 + 1)))
theorem w671028 [Sc F] (R : ℕ) : F R ≤ w733626 F R := w214441 98 _
instance [Sc F] [s : w736679 F] : w736679 (w733626 F) := ⟨fun b => (s.le b).trans (w671028 b)⟩
theorem w308532 (g : w265480 F) : w265480 (w733626 F) := have := v081207 g; ⟨g.mono.iterate 99, fun R => (g.le R).trans (w671028 R)⟩
theorem w603612 (g : w265480 F) : w265480 (v023688 F) := by
  have s := v081207 g
  have m : ∀ {a b}, a ≤ b → ∀ R, F^[a] R ≤ F^[b] R := fun h => Function.monotone_iterate_of_id_le (w214441 (F := F) 1) h
  exact ⟨fun a b h => (w894628 _ h).trans (m (g.mono h) b), fun R => (g.le R).trans (m (Nat.one_le_two_pow.trans (s.le R)) R)⟩
theorem w620359 (a : ℕ) [h : w536022 (w733626 F) R a] : a ≤ w733626 F R := Nat.cast_le.1 h.le
def Le (F : ℕ → ℕ) (j R a : ℕ) : Prop := a ≤ F^[j] R
def w090616 (F : ℕ → ℕ) (j R : ℕ) (x : ℝ) : Prop := |x| ≤ (F^[j] R : ℕ)
theorem Le.v376620 [h : w901829 F j R a] : Le F j R a := Nat.cast_le.1 h.le
theorem w090616.v376620 [h : w901829 F j R x] : w090616 F j R x := h.le
theorem Le.v558972 (h : Le F j R a) : w536022 (v858917 F j) R a := w539718 h
theorem w090616.v558972 (h : w090616 F j R x) : w536022 (v858917 F j) R x := ⟨h⟩
theorem w175105 (R : ℕ) : w524132 (R + 65536) := le_add_self

end w399838.N
