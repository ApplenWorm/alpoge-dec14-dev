import P.M86899
import P.M21286

set_option autoImplicit false
namespace w258468.w654792
open MvPolynomial w341306.w618655

theorem v228444 (w292559 : w341306.w618655.w087046) (wd : w341306.w618655.w903617) (ch : w341306.w618655.w181619) (grw : w258468.w659161) : w258468.w805600 := by
  obtain ⟨E₀, p0, k, w794211, H⟩ := ch
  refine ⟨fun b => E₀ b + 3 ^ 2 ^ k b, ((w292559 _ _).2 p0.to_comp ((w292559 _ _).2 (Computable.const 3) ((w292559 _ _).2 (Computable.const 2) w794211).2.2.1).2.2.1).1, ?_⟩
  rintro b m p c τ u f ⟨p1, pb, w246440, w841755, fr, w085608, t0, v, w573381, w321856⟩
  have w747348 : 1 ≤ b := le_trans p1 pb
  obtain ⟨q, w087246, w105579, w358612, w862949⟩ : ∃ q : Bool ⊕ Fin p ⊕ Fin c × Fin p → ℚ, q (.inl true) = f ∧ q (.inl false) = 1 ∧ (∀ a, q (.inr (.inl a)) = τ a) ∧
      ∀ j i, q (.inr (.inr (j, i))) = u j i := ⟨Sum.elim (cond · f 1) (Sum.elim τ fun x => u x.1 x.2), rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨y, w223984, y2⟩ : ∃ y : (Bool ⊕ Fin p ⊕ Fin c × Fin p) × Bool → ℤ, (∀ t, y (t, true) = (q t).num) ∧ ∀ t, y (t, false) = (q t).den :=
    ⟨fun x => cond x.2 (q x.1).num (q x.1).den, fun _ => rfl, fun _ => rfl⟩
  have w944199 : ∀ x, Val b (fun x => (y x : ℚ)) (y x) := fun x => ⟨X x, (wd _ _ b).1 (w986635 x w747348).1 (w986635 x w747348).2, aeval_X _ x⟩
  have w705934 : ∀ t, w787591 b (fun x => (y x : ℚ)) (q t) := fun t => by
    refine ⟨_, ?_, w944199 (t, false), ?_⟩
    · rw [y2]
      exact Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 (q t).den_nz)
    · rw [y2, Int.cast_natCast, Rat.den_mul_eq_num, ← w223984]
      exact w944199 _
  have w249014 : w138718 (E₀ b) b (fun x => (y x : ℚ)) τ := by
    refine ⟨c, w246440, m, w841755, u, v, fun _ => 1, f, fun P w => fr P (((wd _ P _).2.2 w).1 _ (Nat.le_add_right _ _)), w085608, w087246 ▸ w705934 _,
      fun a => ⟨t0 a, w358612 a ▸ w705934 _⟩, fun j => ⟨one_ne_zero, (w573381 j).1, w105579 ▸ w705934 _, fun i => ⟨w862949 j i ▸ w705934 _, (w573381 j).2 i⟩⟩,
      fun k => w321856 fun j => .inl (k j), fun k => ?_⟩
    obtain ⟨N, n1, w570428, Q, h1, h2⟩ := w321856 k
    simp only [mul_one]
    refine ⟨N, n1, w570428, Q, fun j => ?_, h2⟩
    obtain ⟨_, ⟨a, a1, rfl⟩, e⟩ := h1 j
    refine ((grw ℚ (Fin c) (fun j => w641148 (v511422 (u j) (v j) ^ m / f) τ (u j) 1 (k j)) (Q j)).1 _ _
      (Function.Embedding.inl.trans Function.Embedding.inr) b b le_rfl rfl).1 ⟨_, ⟨fun w => a (Option.map
        (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c) ∘ w), fun _ => a1 _, rfl⟩, Eq.trans ?_ e⟩
    refine v407508 (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c)
      (Sum.elim (fun _ => 0) (Sum.elim (fun j => w641148 (v511422 (u j) (v j) ^ m / f) τ (u j) 1 (k j)) fun _ => 0)) ?_ a
    rintro (_ | i | _) n
    exacts [rfl, absurd ⟨i, rfl⟩ n, rfl]
  obtain ⟨P, d1, d2, z, n⟩ := rel τ ⟨0, p1⟩ (H b b p 1 _ ℚ _ τ le_rfl pb one_pos w249014 (fun O _ i => intCast_mem O _) ⟨0, p1⟩)
    (Nat.le_add_left _ (E₀ b))
  exact n (fr P ((wd _ P _).1 d1 d2) z)

end w258468.w654792
