import P.M86570
import P.M60607
import P.M82381
import P.M32229

namespace w595962.v240081

open w242173.K w123946 Matrix

namespace w397907

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : w544855 g k Γ)

def w662105 (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ w811617 (Fin g) :=
  .mk' w647555 fun a b => by ext <;> simp [w647555]

def w430283 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := X.lattice.comap (w662105 g)

theorem w833114 (l : (Fin g → ℤ) × (Fin g → ℤ)) : k • l ∈ w430283 X := by
  show w647555 (k • l) ∈ X.lattice
  have e : w647555 (k • l) = k • w647555 l := by ext <;> simp [w647555]
  rw [e]
  exact X.exponent _ (w361434 l)

noncomputable def v738330 : v748001 g k (V (Fin g) ⧸ (w430283 X).map (w089635 g)) ⊥ :=
  w457869 X.w499241 X.ne_zero (w833114 X)

theorem w678138 {a : V (Fin g)} : (v738330 X).map a = 0 ↔ a ∈ X.v610481 := by
  show (QuotientAddGroup.mk' _ a : V (Fin g) ⧸ (w430283 X).map (w089635 g)) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, w544855.w030019]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, hl, w135044 l⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨l, rfl⟩ := w441890.1 (X.le hb)
    exact ⟨l, hb, (w135044 l).symm⟩

theorem w248539 (G : V (Fin g) → ℂ) : (fun x : V (Fin g) => G (16 • x)) = fun x => G (((16 : ℕ) : ℝ) • x) :=
  funext fun x => by rw [Nat.cast_smul_eq_nsmul]

theorem w096803 {G : V (Fin g) → ℂ} (h : (v738330 X).v907411 G) :
    w463289 X.Ω X.lattice (16 ^ 2) fun x => G (16 • x) := by
  rw [w248539]
  refine ⟨?_, fun l hl => ?_⟩
  · have e := w040034 h.1 ((16 : ℕ) : ℝ)
    rwa [mul_one, ← Nat.cast_pow] at e
  · rw [w886775, w882731, Nat.cast_smul_eq_nsmul, h.2 (v382633 l) ((w678138 X).2 (w544855.w030019.2 ⟨l, hl, rfl⟩))]

theorem w629478 {F : V (Fin g) → ℂ} (hF : F ∈ w168773 X.Ω X.lattice (16 ^ 2)) :
    ∃ G, (v738330 X).v907411 G ∧ F = fun x => G (16 • x) := by
  have hF' : w463289 X.Ω X.lattice (16 ^ 2) F := hF
  obtain ⟨G, hG, rfl⟩ := w207475 (r := 16) (by norm_num) hF'.1
  refine ⟨G, ⟨hG, fun l hl => ?_⟩, (w248539 G).symm⟩
  obtain ⟨b, hb, rfl⟩ := (w678138 X).1 hl
  have e := hF'.2 b hb
  rw [w886775] at e
  have e' := w368155 (by norm_num) e
  rwa [w882731, Nat.cast_smul_eq_nsmul] at e'

end w397907

theorem w401481 : w397907 := by
  intro g k Γ X
  classical
  let Y := w397907.v738330 X
  let e := Fintype.equivFin (w529675 (Fin g) (16 * k))
  let w490485 : Fin (Fintype.card (w529675 (Fin g) (16 * k))) → V (Fin g) → ℂ := fun i => Y.v414582 (e.symm i)
  have sub : Set.range Y.v414582 ⊆ Set.range w490485 := by
    rintro _ ⟨b, rfl⟩
    exact ⟨e b, by simp [w490485]⟩
  have sys : Y.w528823 w490485 := ⟨fun i => v748001.w415959 (X := Y) _,
    fun σ i => (v748001.w415959 (X := Y) _).w192247 σ, fun b => Submodule.subset_span (sub ⟨b, rfl⟩)⟩
  obtain ⟨f, Λ, M⟩ := sys.w039242
  refine ⟨_, fun i a => w490485 i (16 • a), f, Λ, le_antisymm ?_ fun F hF => ?_, M.embeds,
    fun a => (M.mem_iff a).trans (w397907.w678138 X), fun a => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact w397907.w096803 X (v748001.w415959 (X := Y) _)
  · obtain ⟨G, hG, rfl⟩ := w397907.w629478 X hF
    have m := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun x : V (Fin g) => 16 • x)
      (Submodule.span_mono sub (w348252 _ _ _ _ Y G hG))
    rwa [Submodule.map_span, ← Set.range_comp] at m
  · obtain ⟨c, c₀, hc⟩ := M.value a
    exact ⟨c⁻¹, inv_ne_zero c₀, by rw [show f (w443008 X.Ω a) = _ from hc, inv_smul_smul₀ c₀]⟩

end w595962.v240081
