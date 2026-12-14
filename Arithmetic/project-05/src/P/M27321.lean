module
public import P.M14854
import P.M56140
import P.M13932

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655 w291663

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section w289150

private lemma w059127 (o : Fin (r + 1)) :
    (w421540.v384309 : w421540 r B) ∉ w005433 o := by
  simp [w005433, w421540.v384309, w421540.v724479]

private lemma w245714 (o l : Fin (r + 1)) :
    (w421540.v724479 l : w421540 r B) ∈ w005433 o ↔ l ≠ o := by
  simp [w005433, w421540.v724479]

private lemma w602051 (o l : Fin (r + 1)) (b : B) :
    w421540.v687809 l b ∉ w005433 o := by
  simp [w005433, w421540.v687809, w421540.v724479]

private lemma w488987 (o l : Fin (r + 1)) (b : B) :
    w421540.shift l b ∉ w005433 o := by
  simp [w005433, w421540.shift, w421540.v724479]

private lemma w588348 (o : Fin (r + 1)) (b : B) :
    w421540.v589447 b ∉ w005433 o := by
  simp [w005433, w421540.v589447, w421540.v724479]

end w289150

theorem w989361 {G : ℕ → ℕ} (hG : w767388 G) {k : Type} [Field k] [NumberField k]
    {θ : k} {g : ℕ} (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ v992012 g μ ∧ aeval (fun _ => θ) μ = 0)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : v992012 g qs) {e : ℕ} (he : e ≤ g)
    (hr : r + 1 ≤ g) {F : Type} [Field F] [NumberField F] [Algebra k F] (ζ : Fin (r + 1) → F)
    (o : Fin (r + 1)) (ho : ζ o = 1) (hB : ∀ b ∈ B, ζ b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, v992012 (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      w991101 (w005433 o) (w363168 (B := B) μ' qs e o)
        (w553900 (algebraMap k F θ) ζ e (aeval ζ (w809924 θ qs))) ∧
      (∀ i ∉ w005433 o, v992012 (G g) (w363168 (B := B) μ' qs e o i)) ∧
      Fintype.card (w421540 r B) ≤ G g := by
  obtain ⟨μ, hμ0, w611074, w741145⟩ := hμ
  obtain ⟨μ', ⟨⟩, w275561, h0, h1⟩ := w611074.w180678 hμ0 w741145 (g' := G g)
    ((by nlinarith : g * (g + 1) ≤ (g + 2) ^ 2).trans
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)))
  have hg : 1 ≤ g := by omega
  have w048693 : g + 2 ≤ G g := (Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g)
  set x : w421540 r B → F := w553900 (algebraMap k F θ) ζ e (aeval ζ (w809924 θ qs))
    with hx
  have w551663 : aeval x (rename (fun _ : Unit => (w421540.v384309 : w421540 r B)) μ') = 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) μ' = 0
    rw [aeval_algebraMap_apply, h0, map_zero]
  have w794449 : aeval x (rename (fun _ : Unit => (w421540.v384309 : w421540 r B))
      (pderiv () μ')) ≠ 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) (pderiv () μ') ≠ 0
    rw [aeval_algebraMap_apply]
    exact (map_ne_zero _).mpr h1
  have hb : ∀ b : B, ζ b ≠ 0 := fun b => hB b b.2
  refine ⟨μ', w275561, h0, ⟨fun i _ => ?_, fun v w573381 w441061 => ?_⟩, fun i _ => ?_, ?_⟩
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact w551663
    · change aeval x (if l = o then X (w421540.v724479 l) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change ζ l - 1 = 0
        rw [hl, ho, sub_self]
      · exact map_zero _
    · change aeval x (X (w421540.v687809 l b) * X (w421540.v724479 b.1) - X (w421540.v724479 l)) = 0
      simp only [map_sub, map_mul, aeval_X]
      change ζ l / ζ b * ζ b - ζ l = 0
      rw [div_mul_cancel₀ _ (hb b), sub_self]
    · change aeval x (X (w421540.shift l b) - 1 - X (w421540.v687809 l b)) = 0
      simp only [map_sub, map_one, aeval_X]
      change 1 + ζ l / ζ b - 1 - ζ l / ζ b = 0
      ring
    · change aeval x (X (w421540.v589447 b) * X (w421540.v724479 b.1) ^ e - w821796 qs) = 0
      have hs : aeval x (w821796 (B := B) qs) = aeval ζ (w809924 θ qs) := by
        rw [w806740, w904455]
        rfl
      rw [map_sub, map_mul, map_pow, aeval_X, aeval_X, hs]
      change aeval ζ (w809924 θ qs) / ζ b ^ e * ζ b ^ e - aeval ζ (w809924 θ qs) = 0
      rw [div_mul_cancel₀ _ (pow_ne_zero e (hb b)), sub_self]
  · have key : ∀ i ∉ w005433 o, w287860 x v (w363168 (B := B) μ' qs e o i) = 0 := w441061
    have hc : ∀ l, v (w421540.v724479 l) = 0 := by
      intro l
      by_cases hl : l = o
      · have h := key (w421540.v724479 o) fun h => (w245714 o o).mp h rfl
        have hrel : w363168 (B := B) μ' qs e o (w421540.v724479 o) = X (w421540.v724479 o) - 1 := by
          simp [w363168, w421540.v724479]
        rw [hrel, w332166, w090464, w963557, sub_zero] at h
        rw [hl]
        exact h
      · exact w573381 _ ((w245714 o l).mpr hl)
    have hθ : v w421540.v384309 = 0 := by
      have h := key _ (w059127 o)
      have hrel : w363168 (B := B) μ' qs e o w421540.v384309 =
          rename (fun _ : Unit => (w421540.v384309 : w421540 r B)) μ' := rfl
      rw [hrel, w913840] at h
      exact (mul_eq_zero.mp h).resolve_right w794449
    have w660186 : w287860 x v (w821796 qs) = 0 := w101932 x v fun l hl => by
      obtain ⟨i, -, rfl⟩ :=
        mem_vars_rename (fun o : Option (Fin (r + 1)) => o.elim w421540.v384309 w421540.v724479) qs hl
      cases i with
      | none => exact hθ
      | some l => exact hc l
    have hq : ∀ l (b : B), v (w421540.v687809 l b) = 0 := by
      intro l b
      have h := key _ (w602051 o l b)
      have hrel : w363168 (B := B) μ' qs e o (w421540.v687809 l b) =
          X (w421540.v687809 l b) * X (w421540.v724479 b.1) - X (w421540.v724479 l) := rfl
      simp only [hrel, w332166, w654518, w090464, hc, mul_zero, add_zero,
        sub_zero, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (hb b)
    have hs : ∀ l (b : B), v (w421540.shift l b) = 0 := by
      intro l b
      have h := key _ (w488987 o l b)
      have hrel : w363168 (B := B) μ' qs e o (w421540.shift l b) =
          X (w421540.shift l b) - 1 - X (w421540.v687809 l b) := rfl
      simpa only [hrel, w332166, w090464, w963557, hq, sub_zero] using h
    have hd : ∀ b : B, v (w421540.v589447 b) = 0 := by
      intro b
      have h := key _ (w588348 o b)
      have hrel : w363168 (B := B) μ' qs e o (w421540.v589447 b) =
          X (w421540.v589447 b) * X (w421540.v724479 b.1) ^ e - w821796 qs := rfl
      have w462571 : w287860 x v (X (w421540.v724479 (B := B) b.1) ^ e) = 0 :=
        w101932 x v fun l hl => by
          have h' := vars_pow (X (w421540.v724479 (B := B) b.1) : MvPolynomial (w421540 r B) ℤ) e hl
          rw [vars_X, Finset.mem_singleton] at h'
          rw [h']
          exact hc _
      simp only [hrel, w332166, w654518, w090464, w462571, w660186, mul_zero,
        add_zero, sub_zero, map_pow, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero e (hb b))
    funext w
    rcases w with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact hθ
    · exact hc l
    · exact hq l b
    · exact hs l b
    · exact hd b
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact v992012.rename _ w275561
    · change v992012 (G g) (if l = o then X (w421540.v724479 l) - 1 else 0)
      split_ifs
      · exact v992012.mono (by omega) (v992012.v121055 (w721313 _) (w002415 1))
      · exact w231464 _
    · change v992012 (G g) (X (w421540.v687809 l b) * X (w421540.v724479 b.1) - X (w421540.v724479 l))
      exact v992012.mono (by omega) (v992012.v121055 (v992012.mul (w721313 _) (w721313 _))
        (v992012.mono (by norm_num) (w721313 _)))
    · change v992012 (G g) (X (w421540.shift l b) - 1 - X (w421540.v687809 l b))
      exact v992012.mono (by omega) (v992012.v121055 (v992012.v121055 (w721313 _)
        (w002415 1)) (v992012.mono (by norm_num) (w721313 _)))
    · change v992012 (G g) (X (w421540.v589447 b) * X (w421540.v724479 b.1) ^ e - w821796 qs)
      have h1 := v992012.mul (w721313 (w421540.v589447 b))
        (w766518 (w421540.v724479 (B := B) b.1) e)
      have h2 : v992012 g (w821796 (B := B) qs) := v992012.rename _ hq
      exact v992012.mono (by omega)
        (v992012.v121055 (v992012.mono (by omega) h1) (v992012.mono (Nat.le_succ g) h2))
  · exact w807436 hG hr

end w618655

end w387988.w607049
