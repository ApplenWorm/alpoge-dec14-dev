import P.M01526
import P.M76620

private theorem w819967 (t : w823596.v425721) : ∃ s : w217432.v425721, s.v775217 = t.v775217 ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [w823596.v425721.v775217, w217432.v425721.v775217, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [w823596.v425721.v775217, w217432.v425721.v775217, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [w823596.v425721.v775217, w217432.v425721.v775217, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [w823596.v425721.v775217, w217432.v425721.v775217, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem w220891 (φ : w823596.w651995) : ∃ ψ : w217432.w651995, ψ.v775217 = φ.v775217 ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.v795985 p v ↔ φ.v795985 p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (w819967 a) (w819967 b)
    exact ⟨.eq a b, by simp only [w823596.w651995.v775217, w217432.w651995.v775217, h, k],
      fun _ _ _ => by simp only [w823596.w651995.v795985, w217432.w651995.v795985, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := w819967 a
    exact ⟨.base a, by simp only [w823596.w651995.v775217, w217432.w651995.v775217, h],
      fun _ _ _ => by simp only [w823596.w651995.v795985, w217432.w651995.v795985, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := w819967 a
    exact ⟨.int a, by simp only [w823596.w651995.v775217, w217432.w651995.v775217, h],
      fun _ _ _ => by simp only [w823596.w651995.v795985, w217432.w651995.v795985, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [w823596.w651995.v775217, w217432.w651995.v775217, h],
      fun _ _ _ => by simp only [w823596.w651995.v795985, w217432.w651995.v795985, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [w823596.w651995.v775217, w217432.w651995.v775217, h, k],
      fun _ _ _ => by simp only [w823596.w651995.v795985, w217432.w651995.v795985, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [w823596.w651995.v775217, w217432.w651995.v775217, h],
      fun _ _ _ => by simp only [w823596.w651995.v795985, w217432.w651995.v795985, h']⟩
  | w876644 l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.w876644 l a, by simp only [w823596.w651995.v775217, w217432.w651995.v775217, h],
      fun _ _ _ => by simp only [w823596.w651995.v795985, w217432.w651995.v795985, h']⟩

private theorem w824299 (t : w217432.v425721) : ∃ s : w823596.v425721, s.v775217 = t.v775217 ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [w217432.v425721.v775217, w823596.v425721.v775217, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [w217432.v425721.v775217, w823596.v425721.v775217, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [w217432.v425721.v775217, w823596.v425721.v775217, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [w217432.v425721.v775217, w823596.v425721.v775217, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem w483582 (φ : w217432.w651995) : ∃ ψ : w823596.w651995, ψ.v775217 = φ.v775217 ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.v795985 p v ↔ φ.v795985 p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (w824299 a) (w824299 b)
    exact ⟨.eq a b, by simp only [w217432.w651995.v775217, w823596.w651995.v775217, h, k],
      fun _ _ _ => by simp only [w217432.w651995.v795985, w823596.w651995.v795985, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := w824299 a
    exact ⟨.base a, by simp only [w217432.w651995.v775217, w823596.w651995.v775217, h],
      fun _ _ _ => by simp only [w217432.w651995.v795985, w823596.w651995.v795985, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := w824299 a
    exact ⟨.int a, by simp only [w217432.w651995.v775217, w823596.w651995.v775217, h],
      fun _ _ _ => by simp only [w217432.w651995.v795985, w823596.w651995.v795985, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [w217432.w651995.v775217, w823596.w651995.v775217, h],
      fun _ _ _ => by simp only [w217432.w651995.v795985, w823596.w651995.v795985, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [w217432.w651995.v775217, w823596.w651995.v775217, h, k],
      fun _ _ _ => by simp only [w217432.w651995.v795985, w823596.w651995.v795985, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [w217432.w651995.v775217, w823596.w651995.v775217, h],
      fun _ _ _ => by simp only [w217432.w651995.v795985, w823596.w651995.v795985, h']⟩
  | w876644 l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.w876644 l a, by simp only [w217432.w651995.v775217, w823596.w651995.v775217, h],
      fun _ _ _ => by simp only [w217432.w651995.v795985, w823596.w651995.v795985, h']⟩

theorem w823596.w618655.w567113 [Primcodable w217432.w340002] {e : w217432.w262670} (h : w823596.w618655 e) : w217432.w052514 e :=
  ⟨h.add, h.mul, h.sat.of_eq fun _ => exists_congr fun _ =>
    ⟨fun ⟨φ, a, b⟩ => (w220891 φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩,
      fun ⟨φ, a, b⟩ => (w483582 φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩⟩⟩
