module

public import P.M05787

namespace w357961.w534253.w357961.w080701.w565168
export _root_.w357961.w080701.w565168 (w586157 w555288 w348128 w979112 w208704 w948667)
end w357961.w534253.w357961.w080701.w565168
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w199992)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w565168
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w565168
open w903466

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : w131897 → ZMod q} {Z : w131897 → Θ}

theorem w899893 (hX : w369767 X) (hi : Indep X Z) (f : Θ → ℤ) :
    w369767 (v156606 X fun ω => f (Z ω)) ∧ Indep (v156606 X fun ω => f (Z ω)) Z :=
  hi.w381272 hX fun t => Equiv.addRight (f t : ZMod q)

omit [NeZero q] in
theorem w013756 (f : Θ → ℤ) : w704569 (v156606 X fun ω => f (Z ω)) (v908891 X Z) := fun ω ω' e => by
  simp only [v156606, show X ω = X ω' from congrArg Prod.fst e, show Z ω = Z ω' from congrArg Prod.snd e]
theorem w918754 {A : w131897 → Γ} : w704569 A (v908891 A Z) := fun _ _ e => congrArg Prod.fst e
theorem w240671 {A : w131897 → Γ} : w704569 Z (v908891 A Z) := fun _ _ e => congrArg Prod.snd e
theorem w656511 : w704569 Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : v298554 W n lam η} {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (w131897 → ZMod q) → W.M.F} {Θ : Type}
  {X : w131897 → ZMod q} {Z : w131897 → Θ}

theorem w758551 (h : w681938 T j δ yo) (hX : w369767 X) (hi : Indep X Z) {X' : w131897 → ZMod q}
    (hX' : w369767 X') (hi' : Indep X' (v908891 X Z)) {g : w328301} (w315688 : w205776 g X = fun ω => X ω + X' ω)
    (w007684 : w205776 g X' = X') (w180953 : w205776 g Z = Z) (f : Θ → ℤ) {y : W.M.F} (hy : v050344 Z y) :
    dist (g • (w999028 η lam • w851296 W X' ⊞₂ (yo (v156606 X fun ω => f (Z ω)) ⊞₂ y)))
      (w999028 η lam • w851296 W X' ⊞₂ (yo (v156606 X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  have w087680 := (w899893 hX hi f).1
  have w864189 := w013756 (X := X) (Z := Z) f
  have w269027 : w205776 g (v156606 X fun ω => f (Z ω)) = fun ω => v156606 X (fun ω => f (Z ω)) ω + X' ω :=
    funext fun ω => by simp only [w205776, Function.comp_apply, v156606, show X (g.1.symm ω) = _ from
      congrFun w315688 ω, show Z (g.1.symm ω) = _ from congrFun w180953 ω, add_right_comm]
  have fb : v050344 (v908891 X Z) (yo (v156606 X fun ω => f (Z ω))) := fun g' hg => by
    rw [h.eqv g' _ w087680, w948667 w864189 hg]
  have w971534 : v050344 (v908891 X Z) y := fun g' hg => hy g' (w948667 w240671 hg)
  rw [(w408906 hi' ((w386961 hX'.1).smul _) (w979112 (w866599 hX'.1) _) fb w971534).2, w497732,
    w497732, smul_comm, w700113 g hX'.1, w007684, h.eqv g _ w087680, w269027, hy g w180953]
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero, w661912 (w999028 η lam • w851296 W X'), w661912 (w999028 η lam • w851296 W X')]
  exact h.up _ _ (w250976.2 ⟨w087680, hX', (hi'.mono w656511 w864189).symm⟩)

theorem w573185 (h : w681938 T j δ yo) (hX : w369767 X) (hi : Indep X Z) {ι : Type} [Fintype ι]
    (f : ι → Θ → ℤ) {y : W.M.F} (hy : v050344 Z y) {L : w326873 W.M W.mass}
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F} (hu : v050344 (v908891 X Z) u)
    (hs : v149832 L ν ϑ R τ D (v908891 X Z) (fun i => yo (v156606 X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (w999028 η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : w131897 → ZMod q, w369767 X' → w999028 η lam * dist (w851296 W X') ((w851296 W X').v311397 a) ≤ τ) :
    w838105 (δ + 2 * τ + D) (w963006 X (w831599 X u)) fun X => w999028 η lam • w851296 W X := by
  obtain ⟨X', w554119, w512198⟩ := w264918 (ZMod q) (hX.1.v908891 hi.2.1)
  have i₂ : Indep X (v908891 X' Z) := (w512198.v084743 hi).2
  obtain ⟨uS, w609057⟩ := i₂.w381272 hX fun w => Equiv.addRight w.1
  obtain ⟨g, w315688, w974970⟩ := w586157 hX uS i₂ w609057
  have w315688 : w205776 g X = fun ω => X ω + X' ω := w315688
  have w007684 : w205776 g X' = X' := funext fun ω => congrArg Prod.fst (congrFun w974970 ω)
  have w180953 : w205776 g Z = Z := funext fun ω => congrArg Prod.snd (congrFun w974970 ω)
  have w173738 : w521195 (w999028 η lam • w851296 W X') := (w386961 w554119.1).smul _
  have fa : v050344 X' (w999028 η lam • w851296 W X') := w979112 (w866599 w554119.1) _
  have w305471 : dist (w999028 η lam • (w851296 W X').v311397 a) (w999028 η lam • w851296 W X') ≤ τ := by
    rw [w903466.v039638, dist_comm]; exact clip X' w554119
  have rc : w032032 (w999028 η lam • (w851296 W X').v311397 a) R := ((w199992 a _).smul _).mono ha
  generalize w999028 η lam • (w851296 W X').v311397 a = c at w305471 rc
  have mv : ∀ z, dist (g • (w999028 η lam • w851296 W X' ⊞₂ z)) (w999028 η lam • w851296 W X' ⊞₂ z) ≤ δ →
      dist (g • (c ⊞₂ z)) (c ⊞₂ z) ≤ δ + 2 * τ := fun z hz => by
    linarith [w472600 g (c ⊞₂ z) (w999028 η lam • w851296 W X' ⊞₂ z),
      show dist (c ⊞₂ z) (_ ⊞₂ z) ≤ _ by simpa using w933315 c z (w999028 η lam • w851296 W X') z]
  have move := hs X' (fun _ => _) (fun _ => c) _ (L.w291354 c) g
    (δ + 2 * τ) w554119 w512198 (fun _ => ⟨w173738, fa, rc, w305471⟩) w173738 fa
    ((L.w380536 0).1 (by rwa [L.w473201])) (by simp [L.w293956]) (by simp [L.w293956])
    (fun _ => by rw [L.w473201]; linarith) (by rw [L.w473201]; linarith)
    fun i => mv _ (w758551 h hX hi w554119 w512198 w315688 w007684 w180953 (f i) hy)
  have w093123 : w205776 g (v908891 X' X) = v908891 X' fun ω => X ω + X' ω := by
    show v908891 (w205776 g X') (w205776 g X) = _; rw [w007684, w315688]
  have f₁ : w704569 (v908891 X' X) (v908891 X' fun ω => X ω + X' ω) := fun _ _ e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e; beta_reduce at h₂; rw [h₁] at h₂
    exact Prod.ext h₁ (add_right_cancel h₂)
  have pm := w555288 (g := g) (Z := v908891 X' X) (by rw [w093123]; exact f₁)
    (by rw [w093123]; exact fun _ _ e => by simp_all) (w999028 η lam • w851296 W X' ⊞₂ u)
  rw [w680648 w512198 w918754 w173738 fa hu, w497732, smul_comm, w700113 g w554119.1, w007684] at pm
  obtain ⟨eq, w533252⟩ := w621449 hX (w348128 X u)
  refine w208704 eq (fun g' E hE => by rw [smul_comm, w700113 g' hE.1])
    (w250976.2 ⟨hX, w554119, i₂.mono w656511 w918754⟩) ?_
  rw [← w315688, w470654 (w348128 X u), w533252, w661912 _ (w999028 η lam • w851296 W X'), w661912 (w831599 X u)]
  exact pm.trans move

end w357961.w534253.w357961.w080701.w565168
