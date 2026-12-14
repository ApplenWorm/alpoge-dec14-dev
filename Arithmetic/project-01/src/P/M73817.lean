import P.M07979

namespace w823596.w454465

set_option linter.unusedSimpArgs false in
theorem v452909 {w273546 : ℕ → w651995} {φ : w651995} {τ : U → Prop}
    (h : ∀ k, w056596 (fun n => (w273546 n).v775217) φ.v775217 k → v795985 τ k) :
    ∃ (Ω : Type) (_ : Field Ω) (P O : Set Ω), (∀ n v, (w273546 n).w165908 P O v) ∧
      ¬ φ.w165908 P O fun _ => 0 := by
  have : Nonempty v425721 := ⟨.nat 0⟩
  have : Nonempty w651995 := ⟨φ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := w844588.1 h
  simp only [w800122, w975265, w461880, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      w860897, w402842, w605748, w686988, w450000, w456038, w475049, w303567, w824431, w353047, w085608, v414535, v725549, w207706, w816711, w337210, w182488, forall_and, forall_const] at h1 h2 h3
  obtain ⟨e1, e2, w694113, c1, c2, w915672, w905775, w383179, w550517, r1, r2, w080042, w773159, w126696, w884570, w597132, w969214, w841389, w460757⟩ := h1
  obtain ⟨t1, t2, w823203, w748634, w874698, w673434, w105799, w747348, w583709, w462446, w810668, w623347, w355749⟩ := h2
  obtain ⟨g1, g2, w731638, w969539, w120277, w393090, w002667, w817409, w029795⟩ := h3
  let S : Setoid ℕ := ⟨fun x y => τ (Q x y), e1, e2 _ _, w694113 _ _ _⟩
  let Ω := Quotient S
  let ι : ℕ → Ω := Quotient.mk S
  have q : ∀ x y, ι x = ι y ↔ τ (Q x y) := fun x y => Quotient.eq
  let _ : Add Ω := ⟨Quotient.map₂ A fun _ _ h _ _ h' => c1 _ _ _ _ h h'⟩
  let _ : Mul Ω := ⟨Quotient.map₂ M fun _ _ h _ _ h' => c2 _ _ _ _ h h'⟩
  let _ : Neg Ω := ⟨Quotient.map N fun _ _ h => w915672 _ _ h⟩
  let _ : Inv Ω := ⟨Quotient.map I fun _ _ h => w905775 _ _ h⟩
  let _ : Zero Ω := ⟨ι Z⟩
  let _ : One Ω := ⟨ι E⟩
  let _ : Field Ω := Field.ofMinimalAxioms Ω
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (r1 a b c))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (r2 a))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (w080042 a))
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (w773159 a b c))
    (fun a b => Quotient.inductionOn₂ a b fun a b => (q _ _).2 (w126696 a b))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (w884570 a))
    (fun a => Quotient.inductionOn a fun a h => (q _ _).2 (w597132 a fun h' => h ((q _ _).2 h')))
    ((q _ _).2 w969214)
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (w841389 a b c))
    ⟨ι Z, ι E, fun h => w460757 ((q _ _).1 h)⟩
  have hn : ∀ n e, ι (v602622 0 (v425721.nat n).v775217 e) = (n : Ω) := by
    intro n e
    induction n with
    | zero => exact ((q _ _).2 (t2 e)).trans Nat.cast_zero.symm
    | succ n ih =>
      rw [Nat.cast_succ, ← ih]
      exact (q _ _).2 (w823203 n e)
  have ht : ∀ (s : v425721) e, ι (v602622 0 s.v775217 e) = s.eval (v888235 ι e) := by
    intro s e
    induction s with
    | var i => exact (q _ _).2 (t1 i e)
    | nat n => exact hn n e
    | add a b ha hb =>
      rw [v425721.eval, ← ha, ← hb]
      exact (q _ _).2 (w748634 a b e)
    | mul a b ha hb =>
      rw [v425721.eval, ← ha, ← hb]
      exact (q _ _).2 (w874698 a b e)
    | neg a ha =>
      rw [v425721.eval, ← ha]
      exact (q _ _).2 (w673434 a e)
    | inv a ha =>
      rw [v425721.eval, ← ha]
      exact (q _ _).2 (w105799 a e)
  let P : Set Ω := ι '' {x | τ (w419489 x)}
  let O : Set Ω := ι '' {x | τ (w118437 x)}
  have p : ∀ x, ι x ∈ P ↔ τ (w419489 x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => w383179 y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have o : ∀ x, ι x ∈ O ↔ τ (w118437 x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => w550517 y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have hf : ∀ (ψ : w651995) e, τ (ψ.v775217, e) ↔ ψ.w165908 P O (v888235 ι e) := by
    intro ψ
    induction ψ with
    | eq a b =>
      intro e
      rw [w651995.w165908, ← ht, ← ht, q]
      exact ⟨w747348 a b e, w583709 a b e⟩
    | base a =>
      intro e
      rw [w651995.w165908, ← ht, p]
      exact ⟨w462446 a e, w810668 a e⟩
    | int a =>
      intro e
      rw [w651995.w165908, ← ht, o]
      exact ⟨w623347 a e, w355749 a e⟩
    | not a ha =>
      intro e
      rw [w651995.w165908, ← ha]
      exact ⟨g1 a e, g2 a e⟩
    | and a b ha hb =>
      intro e
      rw [w651995.w165908, ← ha, ← hb]
      exact ⟨fun h => ⟨w731638 a b e h, w969539 a b e h⟩, fun h => w120277 a b e h.1 h.2⟩
    | ex a ha =>
      intro e
      refine ⟨fun h => ⟨_, w094851 ι _ e ▸ (ha _).1 (w002667 a e h)⟩, fun ⟨x, hx⟩ => ?_⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep x
      exact w393090 a x e ((ha (x :: e.1, e.2)).2 (w094851 ι x e ▸ hx))
    | w876644 l a ha =>
      intro e
      rw [w651995.w165908, ← w443361, ← ha]
      exact ⟨w817409 a l e, w029795 a l e⟩
  refine ⟨Ω, inferInstance, P, O, fun n v => ?_, fun h => h5 ((hf φ _).2 h)⟩
  choose u hu using fun i => Quotient.exists_rep (v i)
  refine (w727958 _ fun i hi => ?_).1
    ((hf _ _).1 (h4 n ((List.range ((w273546 n).v775217 + 1)).map u, 0)))
  rw [v888235, List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simpa using hu i

theorem valid {w273546 : ℕ × ℕ → w651995} (h : Computable fun x => (w273546 x).v775217) :
    REPred fun x : ℕ × ℕ => ∃ φ : w651995, φ.v775217 = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (w273546 (x.1, n)).w165908 P O v) → φ.w165908 P O fun _ => 0 := by
  refine (w454763.w730882 (w686899.w536098 w362254 Computable.snd).to_re (w608413
    (C := fun x : ℕ × ℕ => w056596 (fun n => (w273546 (x.1, n)).v775217) x.2) (w196065 h))).of_eq fun x => ?_
  constructor
  · rintro ⟨⟨φ, e⟩, h1⟩
    refine ⟨φ, e, fun Ω _ P O h2 => by_contra fun h3 => h1 ?_⟩
    rw [← e]
    exact sound P O h2 h3
  · rintro ⟨φ, e, h1⟩
    refine ⟨⟨φ, e⟩, ?_⟩
    rw [← e]
    rintro ⟨τ, h2⟩
    obtain ⟨Ω, _, P, O, h3, h4⟩ := v452909 h2
    exact h4 (h1 Ω P O h3)

end w823596.w454465

namespace w823596

theorem w764357 : ComputablePred fun c : ℕ => ∃ φ : w651995, φ.v775217 = c := by
  exact w454465.w362254

theorem w594954 : Function.Injective w651995.v775217 := by
  exact fun _ _ => w651995.w626759

theorem w065869 {w273546 : ℕ × ℕ → w651995} (h : Computable fun x => (w273546 x).v775217) :
    REPred fun x : ℕ × ℕ => ∃ φ : w651995, φ.v775217 = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (w273546 (x.1, n)).w165908 P O v) → φ.w165908 P O fun _ => 0 := by
  exact w454465.valid h

end w823596
