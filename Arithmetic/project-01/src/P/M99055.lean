import P.M63091

namespace w595962

open Finset w277889 w823596

private theorem w919232 :
    Computable fun p : ℕ × ℕ => w421983 (w563413 p.1 p.2) 8 (4 * (p.1 + 1)) (4 ^ p.1) := by
  have h₁ : Computable w697047 := by
    unfold w697047
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => w563413 (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (w573381 : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold w563413
    generalize w697047 = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => w421983 (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold w421983
    fun_prop
  exact h₃ _ _ (h₂ _ _ .fst .snd) .fst

private theorem w674125 {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map (f g)).sum).sum from
    w686899.w980339 (w686899.map (by fun_prop) (w686899.w980339 (w686899.map (by fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem w064598 (he : Computable e) (hC : Computable₂ C) :
    Computable (w910182 e) ∧ Computable (w039954 e C) := by
  obtain ⟨N, hN, w240417⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * w493923 x.1 :=
    ⟨_, by unfold w493923; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, w644468⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = w933826 x.1 x.2 (N x) :=
    ⟨_, by unfold w933826; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = w311484 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold w311484 w100696; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, w410163⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = w695650 (n x) :=
    ⟨_, by unfold w695650; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, w779527⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = w987445 e (n x) (s x * d x + 1) :=
    ⟨_, (w974679.w931091 he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, w012213⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      w686899.w980339 (w686899.map (w686899.v377363 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, w784294⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = w149822 x.1 (N x) :=
    ⟨_, Computable₂.comp (f := w149822) (w993052.comp w919232) .fst hN, fun _ => rfl⟩
  refine ⟨w686899.mul (.const 2) (w686899.v038148 (w674125 ?_)), w674125 ?_⟩
  · simp only [← w240417, ← w644468, ← en, w931695, ← w410163, ← w779527]
    fun_prop
  · simp only [← w240417, ← w644468, ← en, w660672, w119604, ← w410163, ← w779527, ← w012213, ← w784294]
    fun_prop

attribute [local irreducible] Computable w910182 w039954 in
theorem w980719 (he : Computable e) (hC : Computable₂ C) : Computable₂ (w026530 e C) := by
  obtain ⟨hr, hB⟩ := w064598 he hC
  have hz : Computable w486558 := by
    unfold w486558 w100696
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := w686899.v206528 .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := w686899.add .fst k
  have a := w686899.v038148 (hz.comp (w686899.add t (hr.comp t)))
  have p := w686899.pow (w686899.mul a k) .fst
  have step : Computable fun G => ((w497665 e C G)^[G + 1] (1, 1)).2 := w686899.snd (w686899.iterate (h := w497665 e C)
    ((w686899.mul (w686899.mul k k) a).pair (w686899.mul (w686899.snd .snd) (w686899.add (w686899.add (hB.comp t) (w686899.mul p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * w826592 (x.1 + x.2)) (by unfold w826592; fun_prop)

end w595962
