import P.M09621
import P.M78046

set_option autoImplicit false
namespace w419881.w814175
open w419881.w688233 w419881.w688233.w707904

theorem w329752 (t u : ℕ → ℂ) (n : ℕ) : w392675 t u (2 * n + 1) = u n := by
  have a : ¬ (2 * n + 1) % 2 = 0 := by omega
  have b : (2 * n + 1) / 2 = n := by omega
  simp only [w392675, a, b, ite_false]
variable {Γ : w632472} {P Q : Γ.α → Prop}
theorem w469891 (h : w418122 Γ P) (e : ∀ a, Q a ↔ P a) : w418122 Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem w759100 (h : w418122 Γ P) : w418122 Γ fun a => ¬ P a := let ⟨_, g, e⟩ := h; ⟨_, Γ.L.not _ g, fun a => not_congr (e a)⟩
theorem w593184 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a ∧ Q a :=
  let ⟨_, g, e⟩ := h; let ⟨_, g', e'⟩ := h'; ⟨_, Γ.L.and _ _ g g', fun a => and_congr (e a) (e' a)⟩
variable {ι : Γ.α → Type} [∀ a, w707904 (ι a)] (T : w568236 Γ ι)
include T
theorem w868816 (P : ∀ a, ι a → Prop) (h : w418122 (Γ.w899098 ι) fun z => P z.1 z.2) : w418122 Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.w375114 _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.nat _ (hm.comp w646311 w065627)) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2]
  exact ⟨fun h n _ ⟨⟨i, z⟩, r⟩ => r (z ▸ (e ⟨a, i⟩).1 (h i)), fun h i => (e ⟨a, i⟩).2 (not_not.1 fun r => h _ ((H a).1 i) ⟨⟨i, rfl⟩, r⟩)⟩
theorem w076202 (P : ∀ a, (ι a → ℂ) → Prop) (h : w418122 (Γ.w427383 ι) fun z => P z.1 z.2) : w418122 Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.w375114 _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.not _ (Γ.L.nat _ (hm.comp w646311 w065627)))
    (Γ.L.not _ (Γ.L.w876644 _ id _ Γ.L.add Primrec.id w562486)))) hb) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2, Function.comp_apply, w329752, left_eq_add]
  refine ⟨fun h u z ⟨z', r⟩ => r ?_, fun h x => (e ⟨a, x⟩).2 (not_not.1 fun r => h (Function.extend cd x 0) (fun n l => Function.extend_apply' _ _ _ ?_)
    ⟨fun n _ q => q.2 (Function.extend_apply' _ _ _ q.1), r⟩)⟩
  · rw [← w286000 (inj (T := ι a)) u fun n q => (lt_or_ge n _).elim (fun l => not_not.1 fun y => z' n l ⟨q, y⟩) (z n)]
    exact (e ⟨a, _⟩).1 (h _)
  · rintro ⟨i, rfl⟩
    exact ((H a).1 i).not_ge l
theorem subst (P : ∀ a, (ι a → ℂ) → Prop) (h : w418122 (Γ.w427383 ι) fun z => P z.1 z.2) (x : ∀ a, ι a → ℂ) (hx : w295602 Γ x) : w418122 Γ fun a => P a (x a) := by
  have T' := T
  obtain ⟨b, m, hb, hm, H⟩ := T'
  obtain ⟨R, g, e⟩ := hx
  have q : w418122 ((Γ.w427383 ι).w899098 fun z => ι z.1) fun w => w.1.2 w.2 = x w.1.1 w.2 := by
    refine ⟨_, Γ.L.w876644 _ id _ g Primrec.id (w039165 hb), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (iff_of_eq (congrArg (R _) (funext fun j => ?_)))⟩
    show w392675 (Γ.arr a) (Function.extend cd (fun _ : Unit => y i) 0) j = w392675 (Γ.arr a) (Function.extend cd y 0) (w057762 b ((Γ.enc a).pair (cd i)) j)
    rw [w057762, Nat.unpair_pair]
    split_ifs with h1 h2
    · simp only [w392675, h1, ite_true]
    · rw [w329752, inj.extend_apply]
      simp only [w392675, h1, h2, ite_false]
      exact (inj (T := Unit)).extend_apply _ _ ()
    · rw [w329752, Function.extend_apply' _ _ _ fun ⟨i, z⟩ => ((H a).1 i).ne z]
      simp only [w392675, h1, ite_false]
      exact Function.extend_apply' _ _ _ fun ⟨_, z⟩ => h2 z.symm
  have s := w868816 (Γ := Γ.w427383 ι) (ι := fun z => ι z.1) ⟨b, m, hb, hm, fun z => H z.1⟩ (fun z i => z.2 i = x z.1 i) q
  exact w469891 (w076202 T (fun a y => ¬ ((∀ i, y i = x a i) ∧ ¬ P a y)) (w759100 (w593184 s (w759100 h)))) fun a =>
    ⟨fun p y r => r.2 ((funext r.1 : y = x a).symm ▸ p), fun p => not_not.1 fun r => p _ ⟨fun _ => rfl, r⟩⟩
omit T

theorem w710044 : w419881.w688233.w109268 := ⟨fun _ _ _ h => ⟨w759100 h, w593184 h⟩, fun Γ _ ⟨q, hq, e⟩ => ⟨_, Γ.L.nat q hq, e⟩,
  fun _ _ _ _ T => ⟨w868816 T, fun P h => ⟨w076202 T P h, subst T P h⟩⟩⟩
end w419881.w814175
