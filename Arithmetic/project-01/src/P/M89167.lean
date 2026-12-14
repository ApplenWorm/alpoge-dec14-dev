import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M72952
import P.M59202
import P.M06476

namespace w217432.w686899

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem w196189 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    w288997 (r := fun (x : α × ℕ) b => r x.1 b) (w536098 hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class w064767 [Primcodable w340002] : Prop where
  add : Computable₂ fun a b : w340002 => a + b
  mul : Computable₂ fun a b : w340002 => a * b

variable [Primcodable w340002]

structure _root_.w217432.w052514 (e : w262670) : Prop where
  add : Computable₂ fun a b : w340002 => a + b
  mul : Computable₂ fun a b : w340002 => a * b
  sat : ComputablePred fun x : (ℕ × ℕ) × List w340002 => ∃ (_ : Fact x.1.1.Prime) (φ : w651995),
    φ.v775217 = x.1.2 ∧ φ.v795985 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

theorem _root_.w217432.w052514.w692093 {e : w262670} (he : w052514 e) : w064767 := ⟨he.add, he.mul⟩

variable [w064767] {f g : α → w340002}

@[fun_prop] theorem w873618 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  w064767.add.comp hf hg

@[fun_prop] theorem w307261 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  w064767.mul.comp hf hg

@[fun_prop] theorem w389306 (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := w196189 (r := fun a b : w340002 => a * b = 1 ∨ a = 0 ∧ b = 0)
    (w639121 (w432057 (by fun_prop) (by fun_prop))
      (w912576 (w432057 (by fun_prop) (by fun_prop)) (w432057 (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem w446065 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem w408437 {l : α → List w340002} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

end w217432.w686899
