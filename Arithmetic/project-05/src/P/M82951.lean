module
public import P.M45519
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w525055
open MvPolynomial w439130.V.w618655

variable (S : w192698)

private theorem w459499 {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, v992012 b (f i)) : v992012 (a + a * b) (aeval f P) :=
  (w951798 σ τ a b P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem w586498 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (hP : v992012 a P) :
    v992012 b P :=
  (w951798 σ σ a b P P).1 hab hP

private theorem w721313 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : v992012 b (X i : MvPolynomial σ ℤ) :=
  w586498 hb ((w951798 σ σ b b (X i) (X i)).2.2.1 i)

private theorem w387885 {σ τ B : Type} [CommRing B] (F : σ → MvPolynomial τ ℤ) (y : τ → B)
    (P : MvPolynomial σ ℤ) : aeval y (aeval F P) = aeval (fun i => aeval y (F i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem w120936 {R : Type} [CommRing R] [Algebra S.k R] {θ : S.k} {j : Fin S.G.n} {l : Fin (S.r + 1)}
    {q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ}
    (hq : aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = S.G.law j l)
    (u v : Fin (S.r + 1) → R) :
    aeval (Sum.elim u v) (S.G.law j l) = aeval (fun o => Option.elim o (algebraMap S.k R θ) (Sum.elim u v)) q := by
  rw [← hq]
  have h := congrArg (fun φ : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ →ₐ[ℤ] R => φ q)
    (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X)
      ((aeval (Sum.elim u v) : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k →ₐ[S.k] R).restrictScalars ℤ))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
  rw [h]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  rcases o with _ | o <;> simp

theorem w176672 {g M : ℕ} {θ : S.k} (hS : S.w534570 g θ) (w998494 : g ≤ M) (hM : 1 ≤ M) {κ : Type}
    (c : κ → S.E) (A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hA : ∀ l, v992012 M (A l))
    (j₀ j₁ j₂ : Fin S.G.n) (w959722 e w729349 v : Fin (S.r + 1) → S.E)
    (w173639 : ∀ i, w729349 i = aeval (Sum.elim e w959722) (S.G.law j₀ i))
    (w573381 : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e w729349) (S.G.law j₁ l')) c) (A m))
    (W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E)
    (hW : ∀ p, W p = Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim w959722 e))) :
    ∃ U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ,
      (∀ l, v992012 (5 * M ^ 4) (U l)) ∧
      (∀ l, ∃ w236054 : MvPolynomial (Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ, v992012 (5 * M ^ 4) w236054 ∧
        aeval W w236054 = aeval (Sum.elim e W) (U l)) ∧
      ∀ (R : Type) [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
        (x : Fin (S.r + 1) → R) l,
        aeval (Sum.elim x fun p => algebraMap S.E R (W p)) (U l) =
          aeval (Sum.elim (fun m => aeval (Sum.elim (fun l' =>
            aeval (Sum.elim x fun i => algebraMap S.E R (w729349 i)) (S.G.law j₁ l')) fun i => algebraMap S.E R (c i))
              (A m)) fun m => algebraMap S.E R (v m)) (S.G.law j₂ l) := by
  classical
  obtain ⟨_, -, hL⟩ := hS
  choose q hq w221290 using hL
  let w996845 : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ := fun p => X (Sum.inr p)
  let w000802 : Fin S.G.n → Fin (S.r + 1) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun j l u w => aeval (fun o => Option.elim o (w996845 none) (Sum.elim u w)) (q j l)
  let w094317 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => w996845 (some (Sum.inr (Sum.inr l)))
  let xU : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => w996845 (some (Sum.inr (Sum.inl l)))
  let w268018 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => w000802 j₀ l w094317 xU
  let w714672 : (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun u m => aeval (Sum.elim u fun i => w996845 (some (Sum.inl i))) (A m)
  let w938855 := w714672 fun l => w000802 j₁ l w094317 w268018
  let U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => w000802 j₂ l (w714672 fun l' => w000802 j₁ l' (fun i => X (Sum.inl i)) w268018) w938855
  have hq' : ∀ j l, v992012 M (q j l) := fun j l => w586498 w998494 (hq j l)
  have w451795 : ∀ {b : ℕ}, 1 ≤ b → ∀ j l u w, (∀ i, v992012 b (u i)) → (∀ i, v992012 b (w i)) →
      v992012 (M + M * b) (w000802 j l u w) := by
    intro b hb j l u w hu hw
    refine w459499 (hq' j l) _ fun o => ?_
    rcases o with _ | (i | i)
    · exact w721313 hb _
    · exact hu i
    · exact hw i
  have haU : ∀ {b : ℕ}, 1 ≤ b → ∀ u, (∀ i, v992012 b (u i)) → ∀ m, v992012 (M + M * b) (w714672 u m) := by
    intro b hb u hu m
    refine w459499 (hA m) _ fun o => ?_
    rcases o with i | i
    · exact hu i
    · exact w721313 hb _
  have w508648 : ∀ i, v992012 (M + M * 1) (w268018 i) := fun i =>
    w451795 le_rfl j₀ i w094317 xU (fun _ => w721313 le_rfl _) fun _ => w721313 le_rfl _
  have hb1 : 1 ≤ M + M * 1 := by omega
  have h1 : ∀ i, v992012 (M + M * (M + M * 1)) (w000802 j₁ i w094317 w268018) := fun i =>
    w451795 hb1 j₁ i w094317 w268018 (fun _ => w721313 hb1 _) w508648
  have w860464 : ∀ i, v992012 (M + M * (M + M * 1)) (w000802 j₁ i (fun i => X (Sum.inl i)) w268018) := fun i =>
    w451795 hb1 j₁ i _ w268018 (fun _ => w721313 hb1 _) w508648
  have hb2 : 1 ≤ M + M * (M + M * 1) := by omega
  have h2 : ∀ m, v992012 (M + M * (M + M * (M + M * 1))) (w938855 m) := haU hb2 _ h1
  have h2' : ∀ m, v992012 (M + M * (M + M * (M + M * 1))) (w714672 (fun l' => w000802 j₁ l' (fun i => X (Sum.inl i)) w268018) m) :=
    haU hb2 _ w860464
  have w924906 : 1 ≤ M + M * (M + M * (M + M * 1)) := by omega
  have h3 : ∀ l, v992012 (M + M * (M + M * (M + M * (M + M * 1)))) (U l) := fun l => w451795 w924906 j₂ l _ _ h2' h2
  have hle : M + M * (M + M * (M + M * (M + M * 1))) ≤ 5 * M ^ 4 := by
    have h2 : M ≤ M ^ 2 := by nlinarith
    have h3 : M ^ 2 ≤ M ^ 3 := by nlinarith
    have h4 : M ^ 3 ≤ M ^ 4 := by nlinarith
    nlinarith
  refine ⟨U, fun l => w586498 hle (h3 l), fun l => ?_, fun R _ _ _ _ x l => ?_⟩
  · refine ⟨rename (Sum.elim (fun i => some (Sum.inr (Sum.inr i))) id) (U l),
      (w951798 _ _ _ 0 (U l) (U l)).2.2.2.2.2.2.2.2.2.1 (w586498 hle (h3 l)) _, ?_⟩
    rw [aeval_rename]
    refine congrArg (fun f => aeval f (U l)) (funext fun s => ?_)
    rcases s with i | p
    · simp [hW]
    · rfl
  · set w817523 := (aeval (Sum.elim x fun p => algebraMap S.E R (W p)) :
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ →ₐ[ℤ] R)
    have hθ : w817523 (w996845 none) = algebraMap S.k R θ := by
      simp [w817523, w996845, hW, IsScalarTower.algebraMap_apply S.k S.E R]
    have hF : ∀ j l u w,
        w817523 (w000802 j l u w) = aeval (Sum.elim (fun i => w817523 (u i)) fun i => w817523 (w i)) (S.G.law j l) := by
      intro j l u w
      rw [w120936 S (w221290 j l)]
      change w817523 (aeval _ (q j l)) = _
      rw [w387885]
      refine congrArg (fun f => aeval f (q j l)) (funext fun o => ?_)
      rcases o with _ | (i | i)
      · exact hθ
      · rfl
      · rfl
    have haF : ∀ u m, w817523 (w714672 u m) = aeval (Sum.elim (fun i => w817523 (u i)) fun i => algebraMap S.E R (c i)) (A m) := by
      intro u m
      change w817523 (aeval _ (A m)) = _
      rw [w387885]
      refine congrArg (fun f => aeval f (A m)) (funext fun o => ?_)
      rcases o with i | i
      · rfl
      · simp [w817523, w996845, hW]
    have hE : ∀ j l (u w : Fin (S.r + 1) → S.E), aeval (Sum.elim (fun i => algebraMap S.E R (u i))
        fun i => algebraMap S.E R (w i)) (S.G.law j l) = algebraMap S.E R (aeval (Sum.elim u w) (S.G.law j l)) := by
      intro j l u w
      rw [← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (S.G.law j l)) (funext fun s => ?_)
      rcases s with i | i <;> rfl
    have w294338 : ∀ i, w817523 (w268018 i) = algebraMap S.E R (w729349 i) := by
      intro i
      rw [hF, w173639 i, ← hE]
      refine congrArg (fun f => aeval f (S.G.law j₀ i)) (funext fun s => ?_)
      rcases s with i | i <;> simp [w817523, w094317, xU, w996845, hW]
    have hv' : ∀ m, w817523 (w938855 m) = algebraMap S.E R (v m) := by
      intro m
      rw [haF, w573381 m, ← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl, Function.comp_apply]
        rw [hF, ← hE]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [w817523, w094317, w996845, hW]
        · exact w294338 i
      · rfl
    change w817523 (w000802 j₂ l _ w938855) = _
    rw [hF]
    refine congrArg (fun f => aeval f (S.G.law j₂ l)) (funext fun s => ?_)
    rcases s with m | m
    · simp only [Sum.elim_inl]
      rw [haF]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl]
        rw [hF]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [w817523]
        · exact w294338 i
      · rfl
    · exact hv' m

end w387988.w430892.w525055
