import P.M86133

noncomputable section

namespace w439130.w893729.v234420

open w902588 Filter

namespace w968306

theorem w483925 {I : Type} {l : Filter I} [l.NeBot] {A : I → Prop} {B : Prop}
    (h : ∀ᶠ i in l, (A i ↔ B)) : (∀ᶠ i in l, A i) ↔ B := by
  refine ⟨fun hA => ?_, fun hB => h.mono fun i hi => hi.2 hB⟩
  obtain ⟨i, h1, h2⟩ := (hA.and h).exists
  exact h2.1 h1

theorem w011494 {I : Type} (U : Ultrafilter I) {A : I → Prop} {B : Prop}
    (h : (∀ᶠ i in U, A i) ↔ B) : ∀ᶠ i in U, (A i ↔ B) := by
  by_cases hB : B
  · exact (h.2 hB).mono fun i hi => iff_of_true hi hB
  · have hn : ∀ᶠ i in U, ¬A i := Ultrafilter.eventually_not.2 (mt h.1 hB)
    exact hn.mono fun i hi => iff_of_false hi hB

theorem w007175 {k F : Type} [Field k] [Field F] [Algebra k F] (P : w877358 k F) {n : ℤ} {a : F}
    (ha : a ∈ P.R) (hn : n ≤ 0) : P.v494659 n a := by
  refine Or.inr ?_
  unfold w877358.v121985
  simp only [ha, ↓reduceIte]
  exact hn.trans (Int.natCast_nonneg _)

theorem w891329 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) : v782116 X b ↔ Function.Injective b ∧ 2 ≤ s ∧
      (∀ y : w877358 k K, y.v494659 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b) ∧
      ∀ y : w877358 k K, y.v494659 (-1) X.x :=
  ⟨fun h => ⟨h.inj, h.two, h.w444202, h.inf⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end w968306

open w968306 in
theorem w497164 : w282798 := by
  intro hL hC I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ w941772 X₀ X sp hx w217862 s b
  obtain ⟨hK, w387760, -⟩ := hC I U k₀ F₀ k F φ Φ w941772 X₀ X sp hx w217862
  have hinj : ∀ᶠ i in U, (Function.Injective (fun j => φ i (b j)) ↔ Function.Injective b) := by
    have h2 : ∀ᶠ i in U, ∀ p : Fin s × Fin s, (φ i (b p.1) = φ i (b p.2) ↔ b p.1 = b p.2) :=
      eventually_all.2 fun p => w941772.const.v453672 (b p.1) (b p.2)
    filter_upwards [h2] with i hi
    exact ⟨fun h j j' e => h ((hi (j, j')).2 e), fun h j j' e => h ((hi (j, j')).1 e)⟩
  have w092302 : (∀ᶠ i in U, ∀ y : w877358 k (F i), y.v494659 0 (X i).x → (X i).K y ≠ 0 →
      y.val (X i).x ∈ Set.range (fun j => φ i (b j))) ↔
      ∀ y : w877358 k₀ F₀, y.v494659 0 X₀.x → X₀.K y ≠ 0 → y.val X₀.x ∈ Set.range b := by
    constructor
    · intro h P hP hKP
      have h1 : ∀ᶠ i in (U : Filter I), P.val X₀.x ∈ Set.range b := by
        filter_upwards [h, hx, w217862.ge P 0 X₀.x, hK P, w217862.val P X₀.x,
          eventually_all.2 fun j => w941772.const.v453672 (P.val X₀.x) (b j)] with i hi hxi w112245 w285144 w573381 heq
        obtain ⟨j, hj⟩ := hi (sp i P) (by rw [hxi]; exact w112245.2 hP) (by rw [w285144]; exact hKP)
        rw [hxi, w573381] at hj
        exact ⟨j, ((heq j).1 hj.symm).symm⟩
      exact h1.exists.elim fun _ h => h
    · intro h0
      filter_upwards [w387760, hx, (eventually_all_finset X₀.K.support).2 fun P _ => w217862.ge P 0 X₀.x,
        (eventually_all_finset X₀.K.support).2 fun P _ => w217862.val P X₀.x] with i h1 hxi h2 h3
      intro y hy w169777
      obtain ⟨P, hP, rfl⟩ := h1 y w169777
      have w572634 : P ∈ X₀.K.support := Finsupp.mem_support_iff.2 hP
      rw [hxi] at hy ⊢
      obtain ⟨j, hj⟩ := h0 P ((h2 P w572634).1 hy) hP
      exact ⟨j, by rw [h3 P w572634, ← hj]⟩
  have hinf : (∀ᶠ i in U, ∀ y : w877358 k (F i), y.v494659 (-1) (X i).x) ↔ ∀ y : w877358 k₀ F₀, y.v494659 (-1) X₀.x := by
    constructor
    · intro h P
      have h1 : ∀ᶠ i in (U : Filter I), P.v494659 (-1) X₀.x := by
        filter_upwards [h, hx, w217862.ge P (-1) X₀.x] with i hi hxi w112245
        exact w112245.1 (hxi ▸ hi (sp i P))
      exact h1.exists.elim fun _ h => h
    · intro h0
      have : ∀ i, Nonempty (w877358 k (F i)) := fun i => @Infinite.nonempty _ (hL.w807625 k (F i))
      refine w027198 U (fun i (y : w877358 k (F i)) => y.v494659 (-1) (X i).x) fun Q => ?_
      rcases w217862.all Q with w559697 | ⟨P, hP⟩
      · filter_upwards [w559697 X₀.x, hx] with i h1 h2
        rw [h2]
        exact w007175 (Q i) h1 (by norm_num)
      · filter_upwards [hP, hx, w217862.ge P (-1) X₀.x] with i h1 h2 h3
        rw [h1, h2]
        exact h3.2 (h0 P)
  refine ⟨w011494 U ?_, fun h => eventually_all.2 fun j => ?_⟩
  · simp only [w891329, eventually_and, eventually_const]
    rw [w483925 hinj, w092302, hinf]
  · rcases h j with ⟨n, hn⟩ | ⟨y, hy0, w275887, hyv⟩
    · filter_upwards [w941772.const.natCast n] with i hi
      exact Or.inl ⟨n, by rw [hn, hi]⟩
    · filter_upwards [hx, w217862.ge y 0 X₀.x, hK y, w217862.val y X₀.x] with i h1 h2 h3 h4
      exact Or.inr ⟨sp i y, by rw [h1]; exact h2.2 hy0, by rw [h3]; exact w275887, by rw [h1, h4, hyv]⟩

end w439130.w893729.v234420
