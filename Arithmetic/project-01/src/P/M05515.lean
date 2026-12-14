import P.M06176

namespace w595962.v240081.w991617

open w595962.v556251

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [v752461 H s x i] [v752461 H s y j]
  [v752461 H s z k] [v752461 H s u l] [v752461 H s v m] [w175802 H E] [v295377 H C]

theorem w025207 : v752461 H s (w505802 E C x y (z, u, v)).1 (max i (max j (max k (max l m))) + 1000) ∧
    v752461 H s (w505802 E C x y (z, u, v)).2.1 (max i (max j (max k (max l m))) + 1000) ∧
    v752461 H s (w505802 E C x y (z, u, v)).2.2 (max i (max j (max k (max l m))) + 1000) := by
  unfold w505802
  exact ⟨.w195344 x y z u v fun _ => .v558824 inferInstance (by decide),
    .w195344 x y z u v fun _ => .v558824 inferInstance (by decide),
    .w195344 x y z u v fun _ => .v558824 inferInstance (by decide)⟩

omit [v752461 H s x i] [v752461 H s y j] [v752461 H s z k] [v752461 H s u l] [v752461 H s v m] in
theorem w676060 (hH : w767388 H) (a d : ℕ) : w011735 E C a d ≤ w126701 H (a + d) := by
  have ⟨_, _⟩ : v752461 H (a + d) a 0 ∧ v752461 H (a + d) d 0 := ⟨.v929462 le_self_add, .v929462 le_add_self⟩
  unfold w011735 w527032
  have o : v752461 H (a + d) (8 * a) 10 := .v558824 inferInstance (by decide)
  have one : v752461 H (a + d) 1 10 := .v558824 inferInstance (by decide)
  have it := (v752461.iterate (F := w505802 E C d (8 * a)) (a := (1, 1, 1)) (i := 10)
    (P := fun j (p : ℕ × ℕ × ℕ) => v752461 H (a + d) p.1 j ∧ v752461 H (a + d) p.2.1 j ∧ v752461 H (a + d) p.2.2 j)
    1000 ⟨one, one, one⟩ (fun j p l ⟨_, _, _⟩ => ?_) (8 * a + 1)).2.2
  · have : v752461 H (a + d) (128 * (d + 1) * ((w505802 E C d (8 * a))^[8 * a + 1] (1, 1, 1)).2.2)
        (10 + (8 * a + 1) * 1000 + 10) := .v558824 inferInstance (by omega)
    exact this.w464388 hH inferInstance (by decide)
  · have := o.v558824 l
    obtain ⟨p₁, p₂, p₃⟩ := w025207 (H := H) (E := E) (C := C) (s := a + d) (x := d) (y := 8 * a)
      (z := p.1) (u := p.2.1) (v := p.2.2)
    exact ⟨p₁.v558824 (by omega), p₂.v558824 (by omega), p₃.v558824 (by omega)⟩

end w595962.v240081.w991617
