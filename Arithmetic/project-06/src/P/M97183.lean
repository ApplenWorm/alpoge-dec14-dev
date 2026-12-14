import P.M74285
import P.M80197

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466 w181844

namespace w579417

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {j : ℕ} {l θ R : ℝ≥0} {t π : ℝ}
  {x q y y₄ : w583508 W (j + 1)} {x' y' : w583508 W j}

omit [NeZero p] in
theorem w371889 (θ : ℝ≥0) (y : w583508 W (j + 1)) (y' : w583508 W j) (E₁ E₂ : w131897 → ZMod (p ^ (j + 1))) :
    w480704 θ y y' (v642264 E₁ E₂ 6) E₂ = w136360 θ fun v => y (v642264 E₁ E₂ (w074350 v)) ⊞₂ y'.up (j + 1) E₂ := by
  unfold w480704
  congr 1
  funext v
  congr 2
  funext ω
  simp only [v642264]
  push_cast
  ring

theorem w290393 {z : w583508 W j} (hz : Eqv z) : Eqv (z.up (j + 1)) := hz.comp (w884073 (Nat.le_succ j))

theorem w724594 (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E₁ E₂)) (v : ℤ) :
    v050344 (v908891 E₁ E₂) (y (v642264 E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  w005887 ((hy.v062926 (w250976.1 (w926828 hE v)).1).mono (w373903 (w918754 _ _) (w240671 _ _) v))
    (((w290393 hy').v062926 (w250976.1 hE).2.1).mono (w240671 _ _))

variable [W.IsDense]

theorem w735753 (hd : w914024 l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    {A₁ A₂ E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hA : w369767 (v908891 A₁ A₂)) (hE : w369767 (v908891 E₁ E₂))
    (hi : Indep (v908891 A₁ A₂) (v908891 E₁ E₂)) (v : ℤ) :
    (l • x (v642264 A₁ A₂ v) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (v642264 E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) =
      (l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (v642264 A₁ A₂ v) ⊞₂ y (v642264 E₁ E₂ v)) := by
  obtain ⟨w977210, w874199, iL⟩ := w250976.1 (w926828 hA v)
  have hx' := w551233.w990687 (Nat.le_succ j) hd.w228972.2.1
  refine w867783 iL (w147689 hi v) ((hd.w228972.1.w252960 _ w977210).smul _) (w979112 (hd.w228972.1.eqv.v062926 w977210) _)
    ((hx'.w252960 _ w874199).smul _) (w979112 (hx'.eqv.v062926 w874199) _)
    ((hy.v062926 (w250976.1 (w926828 hE v)).1).mono (w373903 (w918754 _ _) (w240671 _ _) v))
    (((w290393 hy').v062926 (w250976.1 hE).2.1).mono (w240671 _ _))

theorem w012465 (hp : 7 ≤ p) (hd : w914024 l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (ht : 0 ≤ t)
    (hπ : ∀ E E₂, w369767 (v908891 E E₂) → w225675 (w962033 (w480704 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hA : w369767 (v908891 A₁ A₂)) (hE : w369767 (v908891 E₁ E₂))
    (hi : Indep (v908891 A₁ A₂) (v908891 E₁ E₂)) (σ : w328301) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))) ≤ δ) :
    dist (σ • ((q (v642264 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ w480704 θ y y' (v642264 E₁ E₂ 6) E₂))
      ((q (v642264 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ w480704 θ y y' (v642264 E₁ E₂ 6) E₂) ≤
        3 * δ + 2 * √(20 * l * t * π) := by
  have hx' := w551233.w990687 (Nat.le_succ j) hd.w228972.2.1
  have split := hd.split A₁ A₂ (v908891 E₁ E₂) (fun v => y (v642264 E₁ E₂ (w074350 v)) ⊞₂ y'.up (j + 1) E₂) hA hi
    fun v => w724594 hy hy' hE _
  have hπ' := hπ _ _ (w926828 hE 6)
  rw [w371889] at hπ' ⊢
  set u := (q (v642264 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂
    w136360 θ fun v => y (v642264 E₁ E₂ (w074350 v)) ⊞₂ y'.up (j + 1) E₂
  set w := w136360 θ fun v => (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (v642264 E₁ E₂ (w074350 v)) ⊞₂ y'.up (j + 1) E₂)
  have w305471 : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have w512847 : Loc (v908891 (v908891 A₁ A₂) (v908891 E₁ E₂)) := hA.1.v908891 hE.1
  have fl : ∀ v : Fin 3, v050344 (v908891 (v908891 A₁ A₂) (v908891 E₁ E₂))
      ((l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (v642264 E₁ E₂ (w074350 v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨w977210, w874199, -⟩ := w250976.1 (w926828 hA (w074350 v))
    refine w005887 (w005887 ?_ ?_) ((w724594 hy hy' hE _).mono (w240671 _ _))
    · exact ((w979112 (hd.w228972.1.eqv.v062926 w977210) _).mono (w373903 (w918754 _ _) (w240671 _ _) _)).mono
        (w918754 _ _)
    · exact ((w979112 (hx'.eqv.v062926 w874199) _).mono (w240671 _ _)).mono (w918754 _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (w357080 hp w512847 fl θ σ).trans ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [w735753 hd hy hy' hA hE hi]
    exact hσ v
  have w881442 := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at w881442
  linarith

theorem w801352 (hp : 7 ≤ p) (hd : w914024 l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (hr : w122050 θ y y' y₄)
    {A₁ A₂ E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hA : w369767 (v908891 A₁ A₂)) (hE : w369767 (v908891 E₁ E₂))
    (hi : Indep (v908891 A₁ A₂) (v908891 E₁ E₂)) :
    w831599 (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) ((q (v642264 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ w480704 θ y y' (v642264 E₁ E₂ 6) E₂) =
      q (v642264 A₁ A₂ 6) ⊞₂ y₄ (v642264 E₁ E₂ 6) := by
  obtain ⟨w977210, w874199, iL⟩ := w250976.1 (w926828 hA 6)
  have hx' := w551233.w990687 (Nat.le_succ j) hd.w228972.2.1
  rw [hr.2 _ _ (w926828 hE 6)]
  refine w639424 iL (w147689 hi 6) (w373903 (w918754 _ _) (w240671 _ _) 6) (hd.w228972.2.2.w252960 _ w977210)
    (hd.w228972.2.2.eqv.v062926 w977210) ((hx'.w252960 _ w874199).smul _) (w979112 (hx'.eqv.v062926 w874199) _) ?_
  rw [w371889]
  exact w604824 hp hE.1 (fun v => w724594 hy hy' hE _) θ

theorem w255047 (hp : 7 ≤ p) (hd : w914024 l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : w122050 θ y y' y₄) (ht : 0 ≤ t) (hπ : ∀ E E₂, w369767 (v908891 E E₂) → w225675 (w962033 (w480704 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hA : w369767 (v908891 A₁ A₂)) (hE : w369767 (v908891 E₁ E₂))
    (hi : Indep (v908891 A₁ A₂) (v908891 E₁ E₂)) (σ : w328301) {δ : ℝ}
    (keep : w704569 (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))) (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)))
    (w987625 : w704569 (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))) ≤ δ) :
    dist (σ • (q (v642264 A₁ A₂ 6) ⊞₂ y₄ (v642264 E₁ E₂ 6))) (q (v642264 A₁ A₂ 6) ⊞₂ y₄ (v642264 E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← w801352 hp hd hy hy' hr hA hE hi]
  exact (w283960 keep w987625 _).trans (w012465 hp hd hy hy' ht hπ hA hE hi σ hσ)

end w579417

open w579417 in
theorem w674525 : w579417 := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := w264918 (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : w131897 => ())
  set E₁ : w131897 → ZMod (p ^ (j + 1)) := fun ω => (E ω).1
  set E₂ : w131897 → ZMod (p ^ (j + 1)) := fun ω => (E ω).2
  replace hE : w369767 (v908891 E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := w264918 (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) hE.1
  set A₁ : w131897 → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : w131897 → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : w369767 (v908891 A₁ A₂) := hA
  replace hi : Indep (v908891 A₁ A₂) (v908891 E₁ E₂) := hi
  have hx := hd.w228972.1
  have hx' := w551233.w990687 (Nat.le_succ j) hd.w228972.2.1
  have hq := hd.w228972.2.2
  have w874199 := (w250976.1 hA).2.1
  have w823843 := (w250976.1 hE).2.1
  have w977210 : ∀ s, w369767 (v642264 A₁ A₂ s) := fun s => (w250976.1 (w926828 hA s)).1
  have w066745 : ∀ s, w369767 (v642264 E₁ E₂ s) := fun s => (w250976.1 (w926828 hE s)).1
  have fL : ∀ s, w704569 (v642264 A₁ A₂ s) (v908891 A₁ A₂) := w373903 (w918754 _ _) (w240671 _ _)
  have fL' : ∀ s, w704569 (v642264 E₁ E₂ s) (v908891 E₁ E₂) := w373903 (w918754 _ _) (w240671 _ _)
  have w591834 : ∀ s, w369767 (v908891 (v642264 A₁ A₂ s) (v642264 E₁ E₂ s)) := fun s => w291054 (w977210 s) (w066745 s) (hi.mono (fL s) (fL' s))
  have w722628 : ∀ s, w369767 (v908891 (v642264 E₁ E₂ s) (v642264 A₁ A₂ s)) := fun s =>
    w291054 (w066745 s) (w977210 s) (hi.symm.mono (fL' s) (fL s))
  have w188269 : w369767 (v908891 (v040221 p j ∘ A₂) (v040221 p j ∘ E₂)) := w551233.w289219 (Nat.le_succ j) (Nat.le_succ j)
    (w291054 w874199 w823843 (hi.mono (w240671 _ _) (w240671 _ _)))
  have u₂' : w369767 (v908891 (v040221 p j ∘ E₂) (v040221 p j ∘ A₂)) := w551233.w289219 (Nat.le_succ j) (Nat.le_succ j)
    (w291054 w823843 w874199 (hi.symm.mono (w240671 _ _) (w240671 _ _)))
  have w106113 : ∀ z : w583508 W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω => (v040221 p j ∘ A₂) ω + (v040221 p j ∘ E₂) ω :=
    fun z => congrArg z (w551233.w002336 (Nat.le_succ j) _ _)
  have w828051 : ∀ z : w583508 W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω => (v040221 p j ∘ E₂) ω + (v040221 p j ∘ A₂) ω :=
    fun z => congrArg z (w551233.w002336 (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, w216729⟩ := w696137 hA hi (w918754 E₁ E₂) (w240671 E₁ E₂)
    have w653596 : ∀ s, w205776 σ (v642264 A₁ A₂ s) = fun ω => v642264 A₁ A₂ s ω + v642264 E₁ E₂ s ω := fun s => by
      rw [w705439, σ₁, σ₂, w043069]
    have w511952 : ∀ s, w205776 σ (v642264 E₁ E₂ s) = v642264 E₁ E₂ s := fun s => w999899 w216729 (fL' s)
    have w621467 : w205776 σ E₂ = E₂ := w999899 w216729 (w240671 _ _)
    have part : w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) =
        v908891 (fun ω => v642264 A₁ A₂ 6 ω + v642264 E₁ E₂ 6 ω) (v642264 E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (w653596 6) ω) (congrFun (w511952 6) ω)
    have keep : w704569 (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))) (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have w987625 : w704569 (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))) ≤ 2 * d := by
      intro v
      rw [w497732, w497732, w497732, smul_comm σ l, smul_comm σ l, (w290393 hd.w228972.2.1.eqv) σ _ w874199, hx.eqv σ _ (w977210 _),
        w653596, σ₂, (w290393 hy').v062926 w823843 σ w621467, hy.v062926 (w066745 _) σ (w511952 _), w106113]
      exact (w933315 _ _ _ _).trans ((add_le_add (h₂ _ _ w188269) (h₁ _ _ (w591834 _))).trans_eq (by ring))
    have main := w255047 hp hd hy hy' hr ht hπ hA hE hi σ keep w987625 hσ
    rw [w497732, hq.eqv σ _ (w977210 6), w653596, hr.1.v062926 (w066745 6) σ (w511952 6)] at main
    exact w208704 hq.eqv hr.1 (w591834 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := w696137 hE hi.symm (w918754 A₁ A₂) (w240671 A₁ A₂)
    have w511952 : ∀ s, w205776 σ (v642264 E₁ E₂ s) = fun ω => v642264 E₁ E₂ s ω + v642264 A₁ A₂ s ω := fun s => by
      rw [w705439, σ₁, σ₂, w043069]
    have w653596 : ∀ s, w205776 σ (v642264 A₁ A₂ s) = v642264 A₁ A₂ s := fun s => w999899 σA (fL s)
    have w158955 : w205776 σ A₂ = A₂ := w999899 σA (w240671 _ _)
    have part : w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) =
        v908891 (v642264 A₁ A₂ 6) (fun ω => v642264 E₁ E₂ 6 ω + v642264 A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (w653596 6) ω) (congrFun (w511952 6) ω)
    have keep : w704569 (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))) (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have w987625 : w704569 (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))) ≤ 2 * d := by
      intro v
      rw [w497732, w497732, w497732, smul_comm σ l, smul_comm σ l, (w290393 hd.w228972.2.1.eqv).v062926 w874199 σ w158955,
        hx.eqv.v062926 (w977210 _) σ (w653596 _), (w290393 hy') σ _ w823843, hy σ _ (w066745 _), σ₂, w511952, w828051]
      refine (w933315 _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [w661912 (l • _), w661912 (l • _)]
        exact h₂ _ _ u₂'
      · rw [w661912 (l • _), w661912 (l • _)]
        exact h₁ _ _ (w722628 _)
    have main := w255047 hp hd hy hy' hr ht hπ hA hE hi σ keep w987625 hσ
    rw [w497732, hq.eqv.v062926 (w977210 6) σ (w653596 6), hr.1 σ _ (w066745 6), w511952, w661912 (q _), w661912 (q _)] at main
    exact w208704 hr.1 hq.eqv (w722628 6) (main.trans_eq (by ring))


end w439130.E.w999802
