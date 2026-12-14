import P.M59240

namespace w823596.w946637

open w686899

theorem w087431 {Ω : Type} [Field Ω] {v w : ℕ → Ω} (t : v425721) :
    (∀ i ≤ t.v775217, v i = w i) → t.eval v = t.eval w := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction t with
  | var i => exact fun h => h i (r _ _)
  | nat n => exact fun _ => rfl
  | add a b ha hb =>
    intro h
    rw [v425721.eval, v425721.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | mul a b ha hb =>
    intro h
    rw [v425721.eval, v425721.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | neg a ha =>
    intro h
    rw [v425721.eval, v425721.eval, ha fun i hi => h i (hi.trans (r _ _))]
  | inv a ha =>
    intro h
    rw [v425721.eval, v425721.eval, ha fun i hi => h i (hi.trans (r _ _))]

theorem w040889 (l : List ℕ) : ∀ i, l.getD i 0 ≤ Encodable.encode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact (ih i).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

theorem w717906 {p : ℕ} [Fact p.Prime] (φ : w651995) : ∀ {v w : ℕ → PadicAlgCl p},
    (∀ i ≤ φ.v775217, v i = w i) → (φ.v795985 p v ↔ φ.v795985 p w) := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction φ with
  | eq a b =>
    intro v w h
    rw [w651995.v795985, w651995.v795985, w087431 a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      w087431 b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a =>
    intro v w h
    rw [w651995.v795985, w651995.v795985, w087431 a fun i hi => h i (hi.trans (r _ _))]
  | int a =>
    intro v w h
    rw [w651995.v795985, w651995.v795985, w087431 a fun i hi => h i (hi.trans (r _ _))]
  | not a ha => exact fun h => not_congr (ha fun i hi => h i (hi.trans (r _ _)))
  | and a b ha hb =>
    exact fun h => and_congr (ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex a ha =>
    intro v w h
    refine exists_congr fun x => ha fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | w876644 k a ha =>
    exact fun h => ha fun i _ => h _ ((w040889 k i).trans ((l _ _).trans (r _ _)))

variable {A : Type} [Primcodable A] {P : w209874 A}

theorem w849968 (h : w122581) (hP : v750849 P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, P x.2 x.1 fun _ => 0 := by
  obtain ⟨φ, hφ, h'⟩ := hP
  refine (w536098 h (g := fun x : ℕ × A => (x.1, (φ x.2).v775217))
    (Computable.fst.pair (hφ.comp Computable.snd))).of_eq fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h' _ _ _).2 (w651995.w626759 e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h' _ _ _).1 hs⟩

theorem w248529 (h : w122581) (hP : v750849 P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ v, P x.2 x.1 v := by
  obtain ⟨φ, hφ, h'⟩ := id hP
  refine (w849968 h (hP.w250460 (v639272 hφ))).of_eq fun x => exists_congr fun hp =>
    ⟨fun ⟨_, _, h1⟩ => ⟨_, h1⟩, fun ⟨v, w573381⟩ => ⟨(List.range (φ x.2).v775217.succ).map v, by simp, ?_⟩⟩
  rw [h'] at w573381 ⊢
  refine (w717906 _ fun i hi => ?_).2 w573381
  rw [w623674 _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

theorem w960936 (h : w122581) :
    v750849 fun (c : ℕ) p _ v => ∃ φ : w651995, φ.v775217 = c ∧ φ.v795985 p v := by
  classical
  have w573381 : ComputablePred fun c : ℕ => ∃ φ : w651995, φ.v775217 = c := by
    refine (w639121 (w536098 h (g := fun c : ℕ => (2, c)) (by fun_prop))
      (w536098 h (g := fun c : ℕ => (2, Nat.pair 3 c)) (by fun_prop))).of_eq fun c => ⟨?_, ?_⟩
    · rintro (⟨_, φ, h1, -⟩ | ⟨_, φ, h1, -⟩)
      · exact ⟨φ, h1⟩
      · cases φ <;> simp [w651995.v775217] at h1
        exact ⟨_, h1⟩
    · rintro ⟨φ, rfl⟩
      by_cases h1 : φ.v795985 2 fun _ => 0
      · exact Or.inl ⟨inferInstance, φ, rfl, h1⟩
      · exact Or.inr ⟨inferInstance, .not φ, rfl, h1⟩
  refine ⟨fun c => if h : ∃ φ : w651995, φ.v775217 = c then h.choose else .eq (.nat 0) (.nat 1),
    (v947633 w573381 id' (const (w651995.eq (.nat 0) (.nat 1)).v775217)).of_eq fun c => ?_, fun c p _ v => ?_⟩
  · beta_reduce
    split_ifs with h1
    · exact h1.choose_spec.symm
    · rfl
  · beta_reduce
    split_ifs with h1
    · exact ⟨fun ⟨φ, h2, h3⟩ => w651995.w626759 (h2.trans h1.choose_spec.symm) ▸ h3,
        fun h2 => ⟨_, h1.choose_spec, h2⟩⟩
    · exact iff_of_false (fun ⟨φ, h2, _⟩ => h1 ⟨φ, h2⟩) (by simp [w651995.v795985, v425721.eval])

noncomputable def v602423 (p : ℕ) [Fact p.Prime] : w340002 →+* PadicAlgCl p :=
  haveI : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  (IsAlgClosed.lift : w340002 →ₐ[ℚ] PadicAlgCl p)

end w823596.w946637
