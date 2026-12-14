import P.M57821

namespace w439130.E.w541061.w727035
open w357961
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

theorem w863855 {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : w439130.w667447 ι V), a.v364617 k → a.v364617 k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))

theorem w242211 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (w242211 l x hx).trans (Nat.le_add_left _ _)

theorem w727713 {α : Type} : ∀ (x : w689164 α), 1 ≤ w756867 x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ w756867 x + w756867 y
    have := w727713 x
    omega
  | .inf x y => by
    show 1 ≤ w756867 x + w756867 y
    have := w727713 x
    omega

theorem w980292 {α : Type} (x₀ : w689164 α) : ∀ (l : List (w689164 α)), ∀ x ∈ l, w756867 x ≤ w756867 (w689164.v350108 x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show w756867 x ≤ w756867 y + w756867 (w689164.v350108 x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (w980292 x₀ l x hx).trans (Nat.le_add_left _ _)

theorem w537283 {α : Type} (x₀ : w689164 α) : ∀ (l : List (w689164 α)), l.length ≤ w756867 (w689164.v350108 x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ w756867 y + w756867 (w689164.v350108 x₀ l)
    have h1 := w537283 x₀ l
    have h2 := w727713 y
    omega

theorem w826203 : w746893 := by
  intro T hT k' hk r hr
  have w942730 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have w753760 : (r.K T.o).v783589 (w439130.w667447.v364617 T.k) := w689164.v783589.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have w725314 : (w689164.v350108 (w689164.atom (w439130.w667447.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ w689164.atom (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ)))).v783589 (w439130.w667447.v364617 T.k) := w753760
  have hKs := (w689164.w103885 _ _ _).1 w725314
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have w240261 : w756867 (r.K T.o) ≤ T.k :=
    (w242211 _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : w756867 (w689164.v350108 (w689164.atom (w439130.w667447.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ w689164.atom (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := w240261
  refine ⟨w689164.v783589.mono (w863855 hk) hS, w689164.v783589.mono (w863855 hk) w753760, w240261, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := w537283 (w689164.atom (w439130.w667447.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ w689164.atom (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ w689164.atom (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ w689164.atom (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.v783589 (w439130.w667447.v364617 T.k) ∧
        (w689164.atom (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ)) : w689164 (w439130.w667447 T.ι T.V)).v783589 (w439130.w667447.v364617 T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], w689164.v783589.mono (w863855 hk) hw'.1, ?_, ?_⟩
    · have h1 := w980292 (w689164.atom (w439130.w667447.c r.ω r.γ)) _ _ hmem
      have h2 : w756867 f.P ≤ w756867 (f.P ⊓ w689164.atom (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (w756867 f.P) (w756867 (w689164.atom (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans w942730⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))

end w439130.E.w541061.w727035
