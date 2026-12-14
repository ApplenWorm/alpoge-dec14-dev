module

public import P.M75852

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
open w903466

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : w131897 → ZMod q} {Z : w131897 → Θ}

theorem w899893 (hX : w369767 X) (hi : Indep X Z) (f : Θ → ℤ) :
    w369767 (v156606 X fun ω => f (Z ω)) ∧ Indep (v156606 X fun ω => f (Z ω)) Z :=
  hi.w381272 hX fun c => Equiv.addRight (f c : ZMod q)

omit [NeZero q] in
theorem w013756 (f : Θ → ℤ) : w704569 (v156606 X fun ω => f (Z ω)) (v908891 X Z) := fun _ _ e => by
  simp only [v156606, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem w918754 {A : w131897 → Γ} : w704569 A (v908891 A Z) := fun _ _ e => (Prod.mk.inj e).1
theorem w240671 {A : w131897 → Γ} : w704569 Z (v908891 A Z) := fun _ _ e => (Prod.mk.inj e).2
theorem w656511 : w704569 Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : v298554 W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (w131897 → ZMod q) → W.M.F} {Θ : Type} {X : w131897 → ZMod q} {Z : w131897 → Θ}

theorem w758551 (h : w681938 T j δ yo) (hX : w369767 X) (hi : Indep X Z) {X' : w131897 → ZMod q} (hX' : w369767 X')
    (hi' : Indep X' (v908891 X Z)) {g : w328301} (w315688 : w205776 g X = fun ω => X ω + X' ω) (w007684 : w205776 g X' = X') (w180953 : w205776 g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : v050344 Z y) :
    dist (g • (w999028 η lam • w851296 W X' ⊞₂ (yo (v156606 X fun ω => f (Z ω)) ⊞₂ y)))
      (w999028 η lam • w851296 W X' ⊞₂ (yo (v156606 X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  obtain ⟨hV, -⟩ := w899893 hX hi f
  have w130735 : v050344 X' (w999028 η lam • w851296 W X') := w979112 (w866599 hX'.1) _
  have w043798 : w205776 g (v156606 X fun ω => f (Z ω)) = fun ω => (v156606 X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun w315688 ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun w180953 ω
    simp only [v156606, Function.comp, e₁, e₂, add_right_comm]
  rw [(w408906 hi' ((w386961 hX'.1).smul _) w130735 ((h.eqv.v062926 hV).mono (w013756 f)) (hy.mono w240671)).2,
    w497732, w497732, w130735 g w007684, hy g w180953, h.eqv g _ hV, w043798]
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero, w661912, w661912 _ (yo (v156606 _ _))]
  exact h.up _ _ (w250976.2 ⟨hV, hX', (hi'.mono w656511 (w013756 f)).symm⟩)

theorem w573185 (h : w681938 T j δ yo) (hX : w369767 X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : v050344 Z y) {L : w326873 W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : v050344 (v908891 X Z) u) (hs : v149832 L ν ϑ R τ D (v908891 X Z) (fun i => yo (v156606 X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (w999028 η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : w131897 → ZMod q, w369767 X' → w999028 η lam * dist (w851296 W X') ((w851296 W X').v311397 a) ≤ τ) :
    w838105 (δ + 2 * τ + D) (w963006 X (w831599 X u)) fun X => w999028 η lam • w851296 W X := by
  obtain ⟨X', hX', hi'⟩ := w264918 (ZMod q) (hX.1.v908891 hi.2.1)
  obtain ⟨g, w315688, w180953⟩ := w707265 hX (hi'.v084743 hi).2 fun c => Equiv.addRight c.1
  have w007684 : w205776 g X' = X' := congrArg (Prod.fst ∘ ·) w180953
  set x := w999028 η lam • w851296 W X'
  set w972207 := w999028 η lam • (w851296 W X').v311397 a
  have w252960 : w521195 x := (w386961 hX'.1).smul _
  have fix : v050344 X' x := w979112 (w866599 hX'.1) _
  have range : w032032 w972207 R := ((w199992 a _).smul _).mono ha
  have w305471 : dist w972207 x ≤ τ := by rw [w903466.v039638, dist_comm]; exact clip X' hX'
  have w043798 := hs X' (fun _ => x) (fun _ => w972207) x (L.w291354 w972207) g (δ + 2 * τ) hX' hi' (fun _ => ⟨w252960, fix, range, w305471⟩)
    w252960 fix ((L.w380536 0).1 (by rwa [L.w473201])) (by simp [L.w293956]) (by simp [L.w293956])
    (fun _ => by rw [L.w473201]; linarith) (by rw [L.w473201]; linarith) fun i => by
      have w454467 := w933315 w972207 (yo (v156606 X fun ω => f i (Z ω)) ⊞₂ y) x (yo (v156606 X fun ω => f i (Z ω)) ⊞₂ y)
      rw [dist_self] at w454467
      linarith [w472600 g (w972207 ⊞₂ (yo (v156606 X fun ω => f i (Z ω)) ⊞₂ y)) (x ⊞₂ (yo (v156606 X fun ω => f i (Z ω)) ⊞₂ y)),
        w758551 h hX hi hX' hi' w315688 w007684 (congrArg (Prod.snd ∘ ·) w180953) (f i) hy]
  have w163629 : w205776 g (v908891 X' X) = v908891 X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun w007684 ω) (congrFun w315688 ω)
  have proj := (w555288 (g := g) (Z := v908891 X' X) (w163629 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (w163629 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (x ⊞₂ u)).trans w043798
  obtain ⟨eqv, self⟩ := w621449 hX (w348128 X u)
  rw [w680648 hi' w918754 w252960 fix hu, w497732, fix g w007684, ← self, eqv g X hX, w315688, w661912, w661912 x] at proj
  exact w208704 eqv (fun g E hE => by rw [smul_comm, w700113 g hE.1])
    (w250976.2 ⟨hX, hX', (hi'.mono w656511 w918754).symm⟩) proj

end w357961.w080701.w565168
