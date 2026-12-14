import P.M79665

section
open w403962.v227629 w403962.w732699
namespace w403962.v050459.v475981

open NumberField Matrix Complex

def w836743 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

end w403962.v050459.v475981

end

namespace w403962.v050459.w079161

open NumberField Polynomial Module IntermediateField

theorem w686120 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := w748767.w252459.to_comp.comp hf hg

theorem w046258 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem w082780 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end w403962.v050459.w079161

section
open w403962.v227629
namespace w403962.v050459.v475981

open NumberField Matrix Complex

def w967184 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem w836743.w713668 (h : w836743 f) : w967184 f := ⟨h.1, h.2.1⟩

theorem w356407 (k : ℕ) : w967184 fun _ => k :=
  ⟨.const _, monotone_const⟩

theorem w459202 : w967184 fun n => n := ⟨.id, monotone_id⟩

theorem w967184.add (h : w967184 f) (k : w967184 g) :
    w967184 fun n => f n + g n :=
    ⟨w079161.w046258 h.1 k.1, h.2.add k.2⟩

theorem w967184.mul (h : w967184 f) (k : w967184 g) :
    w967184 fun n => f n * g n :=
  ⟨w079161.w082780 h.1 k.1, fun _ _ e =>
    Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem w967184.pow (h : w967184 f) (k : w967184 g) :
    w967184 fun n => (f n + 1) ^ g n :=
  ⟨w079161.w686120 (w079161.w046258 h.1
    (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (k.2 e))⟩

end w403962.v050459.v475981

end

namespace w403962.v050459.v475981

open NumberField Matrix Complex

theorem w762437 {Φ : ℕ → ℕ} (h : Computable Φ) :
    ∃ Ψ, w836743 Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

end w403962.v050459.v475981
