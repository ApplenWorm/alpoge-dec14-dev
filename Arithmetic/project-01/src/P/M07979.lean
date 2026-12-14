import P.M07823
import P.M77592

namespace w823596.w454465

theorem w108492 {b t b' t' : ℕ} {e e' : w579524} (h : v602622 b t e = v602622 b' t' e') :
    b = b' ∧ t = t' ∧ e = e' := by
  simp only [v602622, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Encodable.encode_inj] at h
  exact ⟨h.1.1, h.1.2, Prod.ext h.2.1 h.2.2⟩

theorem w893479 (b t : ℕ) (e : w579524) (i : ℕ) : e.1.getD i e.2 < v602622 b t e := by
  refine Nat.lt_succ_of_le (le_trans ?_ (Nat.right_le_pair _ _))
  by_cases h : i < e.1.length
  · refine le_trans ?_ ((w946637.w040889 e.1 i).trans (Nat.left_le_pair _ _))
    rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    exact Nat.right_le_pair _ _

variable {Ω : Type} [Field Ω] (P O : Set Ω)

theorem w491206 : ∃ ι : ℕ → Ω, (∀ (s : v425721) e, ι (v602622 0 s.v775217 e) = s.eval (v888235 ι e)) ∧
    ∀ (φ : w651995) e, (∃ x, φ.w165908 P O fun i => Nat.casesOn i x (v888235 ι e)) →
      φ.w165908 P O fun i => Nat.casesOn i (ι (v602622 1 φ.v775217 e)) (v888235 ι e) := by
  classical
  have : Inhabited Ω := ⟨0⟩
  obtain ⟨ι, h⟩ := w215424 (X := Ω) (fun n f =>
    if h : ∃ y : v425721 × w579524, n = v602622 0 y.1.v775217 y.2 then h.choose.1.eval (v888235 f h.choose.2) else
    if h : ∃ y : w651995 × w579524, n = v602622 1 y.1.v775217 y.2 then Classical.epsilon fun x =>
      h.choose.1.w165908 P O fun i => Nat.casesOn i x (v888235 f h.choose.2) else 0) (by
      intro n f g H
      have key : ∀ b t e, n = v602622 b t e → v888235 f e = v888235 g e := fun b t e hn =>
        funext fun i => H _ (hn ▸ w893479 b t e i)
      split_ifs with h1 h2
      · rw [key _ _ _ h1.choose_spec]
      · rw [key _ _ _ h2.choose_spec]
      · rfl)
  refine ⟨ι, fun s e => ?_, fun φ e H => ?_⟩
  · have h1 : ∃ y : v425721 × w579524, v602622 0 s.v775217 e = v602622 0 y.1.v775217 y.2 := ⟨(s, e), rfl⟩
    obtain ⟨-, a, b⟩ := w108492 h1.choose_spec
    rw [h, dif_pos h1, ← b, ← v425721.w626759 a]
  · have h1 : ∃ y : w651995 × w579524, v602622 1 φ.v775217 e = v602622 1 y.1.v775217 y.2 := ⟨(φ, e), rfl⟩
    obtain ⟨-, a, b⟩ := w108492 h1.choose_spec
    rw [h (v602622 1 φ.v775217 e), dif_neg fun ⟨_, h2⟩ => one_ne_zero (w108492 h2).1, dif_pos h1, ← b,
      ← w651995.w626759 a]
    exact Classical.epsilon_spec H

set_option linter.unusedSimpArgs false in
theorem sound {w273546 : ℕ → w651995} {φ : w651995} (h1 : ∀ n v, (w273546 n).w165908 P O v)
    (h2 : ¬ φ.w165908 P O fun _ => 0) :
    ∃ τ, ∀ k, w056596 (fun n => (w273546 n).v775217) φ.v775217 k → v795985 τ k := by
  obtain ⟨ι, a, b⟩ := w491206 P O
  let τ : U → Prop := fun u => ∃ ψ : w651995, ψ.v775217 = u.1 ∧ ψ.w165908 P O (v888235 ι u.2)
  have t : ∀ (ψ : w651995) e, τ (ψ.v775217, e) ↔ ψ.w165908 P O (v888235 ι e) := fun ψ e =>
    ⟨fun ⟨_, h, h'⟩ => w651995.w626759 h ▸ h', fun h => ⟨ψ, rfl, h⟩⟩
  have q : ∀ x y, τ (Q x y) ↔ ι x = ι y := fun x y => t _ _
  have p : ∀ x, τ (w419489 x) ↔ ι x ∈ P := fun x => t _ _
  have o : ∀ x, τ (w118437 x) ↔ ι x ∈ O := fun x => t _ _
  have a1 : ∀ x y, ι (A x y) = ι x + ι y := fun x y => a _ _
  have a2 : ∀ x y, ι (M x y) = ι x * ι y := fun x y => a _ _
  have a3 : ∀ x, ι (N x) = -ι x := fun x => a _ _
  have w560602 : ∀ x, ι (I x) = (ι x)⁻¹ := fun x => a _ _
  have w531508 : ι Z = 0 := (a _ _).trans Nat.cast_zero
  have w142267 : ι E = 1 := (a _ _).trans Nat.cast_one
  refine ⟨τ, w844588.2 ⟨fun x y z w => ?_, fun s s' x e => ?_, fun ψ χ x l e => ?_,
    fun n e => (t _ _).2 (h1 n _), fun h => h2 ?_⟩⟩
  · simp only [w800122, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      w860897, w402842, w605748, w686988, w450000, w456038, w475049, w303567, w824431, w353047, w085608, v414535, v725549, w207706, w816711, w337210, w182488, q, p, o, a1, a2, a3, w560602, w531508, w142267]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [w975265, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      w860897, w402842, w605748, w686988, w450000, w456038, w475049, w303567, w824431, w353047, w085608, v414535, v725549, w207706, w816711, w337210, w182488, q, p, o, a1, a2, a3, w560602, w531508, w142267, a, t,
      v425721.eval, w651995.w165908]
    simp [v888235]
  · simp only [w461880, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      w860897, w402842, w605748, w686988, w450000, w456038, w475049, w303567, w824431, w353047, w085608, v414535, v725549, w207706, w816711, w337210, w182488, t, w651995.w165908, w094851, w443361]
    exact ⟨fun h h' => h h', fun h => h, fun h => h.1, fun h => h.2, fun h h' => ⟨h, h'⟩,
      fun h => ⟨_, h⟩, b ψ e, id, id⟩
  · have : v888235 ι ([], Z) = fun _ => 0 := funext fun _ => w531508
    rwa [t, this] at h

end w823596.w454465
