import P.M82119
import P.M12919

namespace w595962.v240081.w695760

open w242173.K w123946 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem w064569 (he : w780547 Ω e) (a b : V (Fin g)) :
    sym (a - e a) (b - e b) + sym (e a) (e b) = sym a b := by
  have h₁ : sym (e a) (e b) = sym a (e b) := by rw [he.adjoint, he.idempotent]
  have h₂ : sym (e a) b = sym a (e b) := he.adjoint a b
  simp only [sym, Prod.fst_sub, Prod.snd_sub, sub_dotProduct, dotProduct_sub] at h₁ h₂ ⊢
  linarith

theorem w613592 (w976298 : w421579 Ω) (he : w780547 Ω e) {L : AddSubgroup (w811617 (Fin g))}
    {F₁ F₂ : V (Fin g) → ℂ} (c : ℕ) (h₁ : w463289 Ω (w829584 (Fin g)) (2 ^ 2) F₁)
    (h₂ : w463289 Ω (w829584 (Fin g)) (2 ^ 2) F₂)
    (int : ∀ l ∈ L, (∃ m, (c : ℝ) • (v382633 l - e (v382633 l)) = w502884 m) ∧ ∃ m, (c : ℝ) • e (v382633 l) = w502884 m) :
    w463289 Ω L ((2 * c) ^ 2) fun x => F₁ ((c : ℝ) • (x - e x)) * F₂ ((c : ℝ) • e x) := by
  obtain ⟨N, hN⟩ := he.linear
  obtain ⟨N', hN'⟩ := he.v777765.linear
  have scale (a b : V (Fin g)) : ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • (a - e a)) ((c : ℝ) • (b - e b)) +
      ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • e a) ((c : ℝ) • e b) = (((2 * c) ^ 2 : ℕ) : ℝ) * sym a b := by
    rw [w561525.w370283, w561525.w542873, w561525.w370283, w561525.w542873, ← w064569 he a b]
    push_cast
    ring
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · have := w750543.v227210 w976298 (α := Fin 2) (W := fun _ => Ω) (fun _ => w976298) (l := fun _ => (c : ℝ) ^ 2 * ((2 ^ 2 : ℕ) : ℝ))
      (G := ![fun y => F₁ ((c : ℝ) • y), fun y => F₂ ((c : ℝ) • y)])
      (Fin.forall_fin_two.2 ⟨w040034 h₁.1 _, w040034 h₂.1 _⟩) ![LinearMap.id - e, e] ![N', N]
      (Fin.forall_fin_two.2 ⟨hN', hN⟩) (k := (((2 * c) ^ 2 : ℕ) : ℝ)) (fun a b => by
        rw [Fin.sum_univ_two, ← scale]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply, LinearMap.id_apply,
          w561525.w370283, w561525.w542873]
        ring)
    convert this using 1
    funext x
    simp [Fin.prod_univ_two]
  · obtain ⟨⟨m₁, hm₁⟩, m₂, hm₂⟩ := int l hl
    have e₁ := congrFun (h₁.2 _ (w361434 m₁)) ((c : ℝ) • (x - e x))
    have e₂ := congrFun (h₂.2 _ (w361434 m₂)) ((c : ℝ) • e x)
    simp only [v159054, w135044] at e₁ e₂ ⊢
    have s₁ : (c : ℝ) • (x + v382633 l - e (x + v382633 l)) = (c : ℝ) • (x - e x) + w502884 m₁ := by
      rw [← hm₁, map_add, ← smul_add]
      congr 1
      abel
    have s₂ : (c : ℝ) • e (x + v382633 l) = (c : ℝ) • e x + w502884 m₂ := by rw [← hm₂, map_add, smul_add]
    have hex : ex (((((2 * c) ^ 2 : ℕ) : ℝ) : ℂ) * (sym (v382633 l) x : ℂ)) =
        ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (w502884 m₁) ((c : ℝ) • (x - e x)) : ℂ)) *
          ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (w502884 m₂) ((c : ℝ) • e x) : ℂ)) := by
      rw [← w561525.w958366, ← hm₁, ← hm₂]
      congr 1
      exact_mod_cast (scale (v382633 l) x).symm
    rw [s₁, s₂, ← e₁, ← e₂, hex]
    ring

end w595962.v240081.w695760
