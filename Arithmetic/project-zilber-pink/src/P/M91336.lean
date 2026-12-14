module

public import P.M77223

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961.w534253.w357961.w560388.v362312
open _root_.w357961
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem w489698 {Z : w131897 → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, v050344 Z (y v)) (s) : v050344 Z (v812354 p C y s) :=
  (w296129 Z).fib C y s hy

def w284285 (x y : w583508 W n) (s : OnePoint (ZMod p)) (E : w131897 → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  w501155 x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem v074849 (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : w583508 W n, w284285 x y s = fun E => v224196 x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe t =>
    let c : ZMod (p ^ n) := t.val
    refine ⟨⟨⟨fun a => (a.1 + c * a.2, a.2), fun a => (a.1 - c * a.2, a.2), fun a => by simp,
      fun a => by simp⟩, fun a b => by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring⟩,
      fun _ _ => rfl⟩

variable {x y x' y' : w583508 W n}
theorem w502972 (hx : Eqv x) (hy : Eqv y) (s) : Eqv (w284285 x y s) := fun g E hE => by
  obtain ⟨e, he⟩ := v074849 (W := W) n s
  rw [he]
  exact w455288 hx hy g _ (hE.comp (w546029 e.toEquiv))

variable [W.IsDense]
theorem w029709 (hx : w762319 x) (hy : w762319 y) (s) {E} (hE : w369767 E) : w521195 (w284285 x y s E) := by
  obtain ⟨e, he⟩ := v074849 (W := W) n s
  rw [he]
  exact (w285264 hx hy).w252960 _ (hE.comp (w546029 e.toEquiv))

theorem w568863 (hx : w762319 x) (hy : w762319 y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') (s) : Le (w284285 x y s) (w284285 x' y' s) := by
  obtain ⟨e, he⟩ := v074849 (W := W) n s
  rw [he, he]
  exact w250391 e (w117118 hx hy hx' hy' h₁ h₂)

theorem w049305 (hx : w762319 x) (hy : w762319 y) (hx' : Eqv x') (hy' : w762319 y') {s}
    (h : Le (w284285 x y s) (w284285 x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := v074849 (W := W) n s
  rw [he, he] at h
  exact w900100 hx hy hx' hy' (w198076 e h)

theorem w610237 [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (w131897 → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', w369767 (v908891 E E') →
      v812354 p C (fun v => X v E ⊞₂ Y v E') s = v812354 p C (fun v => X v E) s ⊞₂ v812354 p C (fun v => Y v E') s)
    {Φ Ψ : (w131897 → Γ) → W.M.F} (w524383 : ∀ E, w369767 E → w521195 (Φ E)) (w952618 : ∀ E, w369767 E → w521195 (Ψ E))
    (w766565 : ∀ E, w369767 E → w521195 (v812354 p C (fun v => X v E) s) ∧ v036057 W θ (v812354 p C (fun v => X v E) s) = Φ E)
    (w234395 : ∀ E, w369767 E → v036057 W θ (v812354 p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) :
    Le Φ Ψ := by
  have key : ∀ A B, w369767 (v908891 A B) →
      v036057 W θ (v812354 p C (fun v => X v A ⊞₂ Y v B) s) = Φ A ⊞₂ Ψ B := by
    intro A B h
    obtain ⟨n₁, c₁⟩ := w766565 A h.v206528
    have sq := w610286 h.v206528 h.v255836 (w489698 (C := C) (fun v _ => (hX v).v062926 h.v206528) s)
      (w489698 (C := C) (fun v _ => (hY v).v062926 h.snd) s) θ n₁ (c₁ ▸ w524383 A h.v206528)
    rw [w234395 B h.snd, (w999140 _).1 (w952618 B h.snd), w986523, mul_zero] at sq
    rw [add A B h, ← c₁]
    exact dist_le_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sq (sq_nonneg _))).le
  intro E E' hE
  rw [← key E E' hE, ← key (fun ω => E ω + E' ω) E' (hE.w153800 id)]
  exact congrArg (fun z => v036057 W θ (v812354 p C z s)) (funext fun v => le v E E' hE)

end w357961.w534253.w357961.w560388.v362312
