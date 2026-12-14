import P.M73817
import P.M93685
import P.M55939

namespace w823596

theorem w369048 (p : ℕ) [Fact p.Prime] (φ : w651995) (v : ℕ → PadicAlgCl p) :
    φ.v795985 p v ↔ φ.w165908 (Set.range (algebraMap ℚ_[p] (PadicAlgCl p)))
      (Set.range fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) x) v := by
  induction φ generalizing v with
  | eq a b => rfl
  | base a => rfl
  | int a => rfl
  | not φ ih => exact not_congr (ih v)
  | and φ ψ ih ih' => exact and_congr (ih v) (ih' v)
  | ex φ ih => exact exists_congr fun x => ih _
  | w876644 l φ ih => exact ih _

theorem w597271 : w122581 := by
  classical
  obtain ⟨w273546, h1, h2⟩ := w042564
  have key : ∀ (p : ℕ) [Fact p.Prime] (φ : w651995), (∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (w273546 (p, n)).w165908 P O v) → φ.w165908 P O fun _ => 0) ↔ φ.v795985 p fun _ => 0 := by
    intro p _ φ
    rw [w369048]
    refine ⟨fun h => h _ _ _ ((h2 p _ _ _).2 (w078563 p)), fun h Ω _ P O hm => ?_⟩
    obtain ⟨_, _, _, _, a1, a2⟩ := w229239 ((h2 p _ _ _).1 hm)
    obtain ⟨_, _, _, _, w747348, w583709⟩ := w229239 (w078563 p)
    exact (a2 φ).2 ((w645943 w747348 a1 φ).1 ((w583709 φ).1 h))
  have hp : ComputablePred fun x : ℕ × ℕ => x.1.Prime := w686899.w069711 Computable.fst
  have re : REPred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : w651995),
      φ.v775217 = x.2 ∧ φ.v795985 x.1 fun _ => 0 :=
    (w454763.w730882 hp.to_re (w065869 h1)).of_eq fun x =>
      ⟨fun ⟨a, φ, b, c⟩ => have : Fact x.1.Prime := ⟨a⟩; ⟨this, φ, b, (key _ φ).1 c⟩,
        fun ⟨a, φ, b, c⟩ => ⟨a.out, φ, b, (key _ φ).2 c⟩⟩
  refine ComputablePred.computable_iff_re_compl_re.2 ⟨re, ?_⟩
  refine (w454763.w535605 hp.not.to_re (w454763.w535605 (w686899.w536098 w764357 Computable.snd).not.to_re
    (w454763.w813258 re (g := fun x : ℕ × ℕ => (x.1, Nat.pair 3 x.2)) (by fun_prop)))).of_eq fun x => ?_
  constructor
  · rintro (h | h | ⟨_, ψ, b, c⟩) ⟨a, φ, rfl', d⟩
    · exact h a.out
    · exact h ⟨φ, rfl'⟩
    · obtain rfl : ψ = φ.not := w594954 (by rw [b, ← rfl']; rfl)
      exact c d
  · intro h
    by_cases a : x.1.Prime
    · by_cases b : ∃ φ : w651995, φ.v775217 = x.2
      · obtain ⟨φ, b⟩ := b
        exact Or.inr (Or.inr ⟨⟨a⟩, φ.not, by rw [← b]; rfl, fun c => h ⟨⟨a⟩, φ, b, c⟩⟩)
      · exact Or.inr (Or.inl b)
    · exact Or.inl a

end w823596
