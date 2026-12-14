import P.M09808
import P.M91644

noncomputable section

namespace w439130.w902588.Pair

open Module IntermediateField w439130.w902588 w913636
open scoped NNReal Classical

theorem w588310 : w030630 := by
  intro hL hA w629235 hG w094007 w072614 hPL hPG L Ω F _ _ _ _ _ _ t hB hg C σ F' _ _ j w248070 hj
  refine ⟨w955102 C σ j, fun n hn r e hli hR hinv =>
    ⟨w312974 C σ j hA w629235 hB hg w248070 hj hn e hli hR hinv, w014646 C hB e hli hinv⟩, ?_⟩
  intro r e U a hli hR hinv hU w888480
  have w498103 := hA.degree L Ω t hB (F × F') (F × F') (F × F')
  have w933680 : Submodule.span Ω (Set.range e) ≤ C.X.R 2 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have w612980 : ∀ p ∈ U, p.1 ∈ C.X.R 2 0 ∧ j.symm p.2 ∈ C.X.R 2 0 := fun p hp => by
    have h := Submodule.mem_prod.mp (hU hp)
    exact ⟨w933680 h.1, w933680 (w888774 σ j hj e h.2)⟩
  have w706548 := w312974 C σ j hA w629235 hB hg w248070 hj le_rfl e hli hR hinv
  have w842379 := w498103.sub _ _ _ (hPG L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e w706548).1 hU
  have key : ∀ n : ℕ, ∀ m : ℤ, m = 2 * ((n : ℤ) + 1) → ∀ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f →
      Submodule.span Ω (Set.range f) = C.X.R m 0 → (∀ γ i, C.ρ γ (f i) = f i) →
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
        w961709 (w103188 C.N σ j.toAddEquiv (C.hat m) (w955102 C σ j m) f) (U ^ (n + 1)) ((n + 1) * a) := by
    intro n
    induction n with
    | zero =>
      intro m hm s f w524954 hs w755566
      obtain rfl : m = 2 := by simpa using hm
      simp only [zero_add, pow_one, Nat.cast_zero, one_mul]
      have w897961 : ∀ i, f i ∈ C.X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have hUf : U ≤ both Ω j.toAddEquiv f := fun p hp => (w986675 C σ j hj f hs p).mpr (w612980 p hp)
      have w286934 := w312974 C σ j hA w629235 hB hg w248070 hj le_rfl f w524954 w897961 w755566
      refine ⟨hUf, (w094007 L Ω t hB (F × F') _ U w842379).2.1 _ a
        (w498103.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f w286934).1 hUf) (fun b v w573381 => ?_) w888480⟩
      have hv' : v ∈ Submodule.span Ω (v772921 C.N σ j.toAddEquiv (C.hat 2) (w955102 C σ j 2) e b) := by
        rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e w706548 b).1]
        exact hU w573381
      exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.1 _
        (w192201 C σ j hB hj e f hR hinv w524954 hs w755566 b) v hv'
    | succ n ih =>
      intro m hm s f'' w188253 hs'' w143529
      obtain rfl : m = 2 * ((n : ℤ) + 1) + 2 := by rw [hm]; push_cast; ring
      have hm0 : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
      obtain ⟨s', f, hs, w524954, w755566, -, -⟩ := (w629235 L Ω F t hB hg C _ hm0).2.2.1
      obtain ⟨ih1, ih2⟩ := ih _ rfl s' f w524954 hs w755566
      have w897961 : ∀ i, f i ∈ C.X.R (2 * ((n : ℤ) + 1)) 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have w631111 : ∀ i, f'' i ∈ C.X.R (2 * ((n : ℤ) + 1) + 2) 0 :=
        fun i => hs'' ▸ Submodule.subset_span ⟨i, rfl⟩
      have w286934 := w312974 C σ j hA w629235 hB hg w248070 hj hm0 f w524954 w897961 w755566
      have w812655 := w312974 C σ j hA w629235 hB hg w248070 hj (by omega) f'' w188253 w631111 w143529
      have hle : U ^ (n + 1 + 1) ≤ both Ω j.toAddEquiv f'' := by
        rw [pow_succ]
        refine Submodule.mul_le.mpr fun p hp p' hp' => ?_
        obtain ⟨x1, w838305⟩ := (w986675 C σ j hj f hs p).mp (ih1 hp)
        obtain ⟨w223984, y2⟩ := w612980 p' hp'
        refine (w986675 C σ j hj f'' hs'' _).mpr ⟨v808235 hL C.X x1 w223984, ?_⟩
        rw [Prod.snd_mul, map_mul]
        exact v808235 hL C.X w838305 y2
      refine ⟨hle, ?_⟩
      have w988679 : w092911 (w103188 C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1) + 2))
          (w955102 C σ j (2 * ((n : ℤ) + 1) + 2)) f'')
          (Submodule.map₂ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U) := by
        rw [← Submodule.mul_eq_map₂, ← pow_succ]
        exact w498103.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f'' w812655).1 hle
      have h := w498103.tensor _ _ _ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U ((n + 1) * a) a
        (w498103.sub _ _ _ (hPG L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f w286934).1 ih1) w842379 w988679
        (fun b v w573381 v' hv' => ?_) ih2 w888480
      · rw [pow_succ, Submodule.mul_eq_map₂]
        convert h using 1
        push_cast
        ring
      · have w291978 : v ∈ Submodule.span Ω
            (v772921 C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1))) (w955102 C σ j (2 * ((n : ℤ) + 1))) f b) := by
          rw [(hPL L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f w286934 b).1]
          exact ih1 w573381
        have w195533 : v' ∈ Submodule.span Ω (v772921 C.N σ j.toAddEquiv (C.hat 2) (w955102 C σ j 2) e b) := by
          rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e w706548 b).1]
          exact hU hv'
        exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.2 _ _ (LinearMap.mul Ω (F × F'))
          (fun w hw w' hw' => w572390 C σ j hL w629235 hB hg hj hm0 le_rfl f e f'' w897961 hR w755566 hinv
            w188253 hs'' w143529 b hw hw') v w291978 v' w195533
  intro n
  have hm : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
  obtain ⟨s, f, hs, w524954, w755566, -, -⟩ := (w629235 L Ω F t hB hg C _ hm).2.2.1
  obtain ⟨h1, h2⟩ := key n _ rfl s f w524954 hs w755566
  exact ⟨s, f, w524954, hs, w755566, h1, h2⟩

end w439130.w902588.Pair
