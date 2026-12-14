import P.M74285
import P.M80197

section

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

theorem w290393 {z : w583508 W j} (hz : Eqv z) : Eqv (z.up (j + 1)) :=
  hz.comp (w884073 (Nat.le_succ j))

theorem w724594 (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))}
    (hE : w369767 (v908891 E₁ E₂)) (v : ℤ) :
    v050344 (v908891 E₁ E₂) (y (v642264 E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  w005887 ((hy.v062926 (w250976.1 (w926828 hE v)).1).mono
      (w373903 (w918754 _ _) (w240671 _ _) v))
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

theorem w012465 (hp : 7 ≤ p) (hd : w914024 l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (ht : 0 ≤ t)
    (hπ : ∀ E E₂, w369767 (v908891 E E₂) → w225675 (w962033 (w480704 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hA : w369767 (v908891 A₁ A₂)) (hE : w369767 (v908891 E₁ E₂))
    (hi : Indep (v908891 A₁ A₂) (v908891 E₁ E₂)) (σ : w328301) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
          (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))) ≤ δ) :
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
  set w := w136360 θ fun v => (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂
      (y (v642264 E₁ E₂ (w074350 v)) ⊞₂ y'.up (j + 1) E₂)
  have w305471 : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have w512847 : Loc (v908891 (v908891 A₁ A₂) (v908891 E₁ E₂)) := hA.1.v908891 hE.1
  have fl : ∀ v : Fin 3, v050344 (v908891 (v908891 A₁ A₂) (v908891 E₁ E₂))
      ((l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂
          (y (v642264 E₁ E₂ (w074350 v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨w977210, w874199, -⟩ := w250976.1 (w926828 hA (w074350 v))
    refine w005887 (w005887 ?_ ?_) ((w724594 hy hy' hE _).mono (w240671 _ _))
    · exact ((w979112 (hd.w228972.1.eqv.v062926 w977210) _).mono
          (w373903 (w918754 _ _) (w240671 _ _) _)).mono
        (w918754 _ _)
    · exact ((w979112 (hx'.eqv.v062926 w874199) _).mono (w240671 _ _)).mono (w918754 _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (w357080 hp w512847 fl θ σ).trans
        ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [w735753 hd hy hy' hA hE hi]
    exact hσ v
  have w881442 := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at w881442
  linarith

theorem w801352 (hp : 7 ≤ p) (hd : w914024 l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : w122050 θ y y' y₄)
    {A₁ A₂ E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hA : w369767 (v908891 A₁ A₂)) (hE : w369767 (v908891 E₁ E₂))
    (hi : Indep (v908891 A₁ A₂) (v908891 E₁ E₂)) :
    w831599 (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))
            ((q (v642264 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ w480704 θ y y' (v642264 E₁ E₂ 6) E₂) =
      q (v642264 A₁ A₂ 6) ⊞₂ y₄ (v642264 E₁ E₂ 6) := by
  obtain ⟨w977210, w874199, iL⟩ := w250976.1 (w926828 hA 6)
  have hx' := w551233.w990687 (Nat.le_succ j) hd.w228972.2.1
  rw [hr.2 _ _ (w926828 hE 6)]
  refine w639424 iL (w147689 hi 6) (w373903 (w918754 _ _) (w240671 _ _) 6)
      (hd.w228972.2.2.w252960 _ w977210)
    (hd.w228972.2.2.eqv.v062926 w977210) ((hx'.w252960 _ w874199).smul _) (w979112 (hx'.eqv.v062926 w874199) _) ?_
  rw [w371889]
  exact w604824 hp hE.1 (fun v => w724594 hy hy' hE _) θ

theorem w255047 (hp : 7 ≤ p) (hd : w914024 l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : w122050 θ y y' y₄) (ht : 0 ≤ t)
    (hπ : ∀ E E₂, w369767 (v908891 E E₂) → w225675 (w962033 (w480704 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hA : w369767 (v908891 A₁ A₂)) (hE : w369767 (v908891 E₁ E₂))
    (hi : Indep (v908891 A₁ A₂) (v908891 E₁ E₂)) (σ : w328301) {δ : ℝ}
    (keep : w704569 (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))) (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)))
    (w987625 : w704569 (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
          (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))) ≤ δ) :
    dist (σ • (q (v642264 A₁ A₂ 6) ⊞₂ y₄ (v642264 E₁ E₂ 6))) (q (v642264 A₁ A₂ 6) ⊞₂ y₄ (v642264 E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← w801352 hp hd hy hy' hr hA hE hi]
  exact (w283960 keep w987625 _).trans (w012465 hp hd hy hy' ht hπ hA hE hi σ hσ)

end w579417

open w579417 in
theorem w674525 : w579417 := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := w264918 (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
      (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : w131897 => ())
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
  have w591834 : ∀ s, w369767 (v908891 (v642264 A₁ A₂ s) (v642264 E₁ E₂ s)) :=
      fun s => w291054 (w977210 s) (w066745 s) (hi.mono (fL s) (fL' s))
  have w722628 : ∀ s, w369767 (v908891 (v642264 E₁ E₂ s) (v642264 A₁ A₂ s)) := fun s =>
    w291054 (w066745 s) (w977210 s) (hi.symm.mono (fL' s) (fL s))
  have w188269 : w369767 (v908891 (v040221 p j ∘ A₂) (v040221 p j ∘ E₂)) :=
      w551233.w289219 (Nat.le_succ j) (Nat.le_succ j)
    (w291054 w874199 w823843 (hi.mono (w240671 _ _) (w240671 _ _)))
  have u₂' : w369767 (v908891 (v040221 p j ∘ E₂) (v040221 p j ∘ A₂)) :=
      w551233.w289219 (Nat.le_succ j) (Nat.le_succ j)
    (w291054 w823843 w874199 (hi.symm.mono (w240671 _ _) (w240671 _ _)))
  have w106113 : ∀ z : w583508 W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω =>
      (v040221 p j ∘ A₂) ω + (v040221 p j ∘ E₂) ω :=
    fun z => congrArg z (w551233.w002336 (Nat.le_succ j) _ _)
  have w828051 : ∀ z : w583508 W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω =>
      (v040221 p j ∘ E₂) ω + (v040221 p j ∘ A₂) ω :=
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
    have keep : w704569 (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)))
        (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have w987625 : w704569 (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))
        (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
              (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))) ≤ 2 * d := by
      intro v
      rw [w497732, w497732, w497732, smul_comm σ l, smul_comm σ l, (w290393 hd.w228972.2.1.eqv) σ _ w874199,
          hx.eqv σ _ (w977210 _),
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
    have keep : w704569 (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)))
        (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have w987625 : w704569 (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))
        (w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
              (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ y (v642264 E₁ E₂ (w074350 v)))) ≤ 2 * d := by
      intro v
      rw [w497732, w497732, w497732, smul_comm σ l, smul_comm σ l, (w290393 hd.w228972.2.1.eqv).v062926 w874199 σ w158955,
        hx.eqv.v062926 (w977210 _) σ (w653596 _), (w290393 hy') σ _ w823843, hy σ _ (w066745 _), σ₂, w511952, w828051]
      refine (w933315 _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [w661912 (l • _), w661912 (l • _)]
        exact h₂ _ _ u₂'
      · rw [w661912 (l • _), w661912 (l • _)]
        exact h₁ _ _ (w722628 _)
    have main := w255047 hp hd hy hy' hr ht hπ hA hE hi σ keep w987625 hσ
    rw [w497732, hq.eqv.v062926 (w977210 6) σ (w653596 6), hr.1 σ _ (w066745 6), w511952, w661912 (q _),
        w661912 (q _)] at main
    exact w208704 hr.1 hq.eqv (w722628 6) (main.trans_eq (by ring))

end w439130.E.w999802

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w827872

theorem w999721 {K : Type} [Field K] {W : w058570 K} {u v : W.M.F} {d : ℝ}
    (h : w225675 v ^ 2 - d * w225675 v ≤ w530770 v u) : dist u v ^ 2 ≤
        w225675 u ^ 2 - w225675 v ^ 2 + 2 * d * w225675 v := by
  rw [w530770, dist_comm] at h
  linarith

end w827872

open w827872 in
theorem w599500 : w827872 := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo w974735 hν E hE
  set a := w225675 (L.G j E)
  set b := w225675 (L'.G j E)
  have ha : a ^ 2 = j * v489123 η := (L.good j).w803044 h hE
  have hb : b ^ 2 = j * v489123 η' := (L'.good j).w803044 h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have w055743 : 0 ≤ b := dist_nonneg
  have w350689 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := w647718 hy (w352282.w238697 (L.good j).w228972 l) w974735 hE
  rw [w889675] at hn
  have hp0 : w225675 (w962033 (y E)) ≤ ν := hν E hE
  have w143865 : 0 ≤ w225675 (y E) := dist_nonneg
  have hp1 : 0 ≤ w225675 (w962033 (y E)) := dist_nonneg
  have hip := w504155 (w352282.w238697 (L'.good j).w228972 l)
      (((L'.good j).w963061 h').smul l) hE.1
    (f := id) hE (hy.v062926 hE) (w405072.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ w225675 (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, w889675] using w999721 hip
  obtain ⟨E', w745764, ind⟩ := w264918 (ZMod (p ^ j)) hE.1
  have w579870 : 0 ≤ d := dist_nonneg.trans (hlo E' E (w250976.2 ⟨w745764, hE, ind⟩))
  have hsq : w225675 (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ w143865 (by linarith) 2
  have w456038 : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have w475049 : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl w579870) (by linarith)
  have w303567 : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end w439130.E.w999802

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w357961.w080701.w368836 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

private theorem w233095 {L L' : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 (v908891 L L')) :
    w369767 (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ∧ w369767 (v908891 (w467582 p j ∘ L) (w467582 p j ∘ L')) ∧
      Indep (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) (v908891 (w467582 p j ∘ L) (w467582 p j ∘ L')) :=
  w250976.1 ((w879404 hL ((w660867 j).prodMap (w660867 j))).comp
    (w546029 (Equiv.prodProdProdComm _ _ _ _)))

private theorem w210900 [W.IsDense] (c : ℝ≥0) {L L' : w131897 → ZMod (p ^ (j + 1))}
    (hL : w369767 (v908891 L L'))
    {x y : W.M.F} (hx : v050344 (w467582 p j ∘ L) x) (hy : v050344 (w467582 p j ∘ L') y) :
    (c • w851296 W (w117678 p 0 ∘ L) ⊞₂ x) ⊞₂ (c • w851296 W (w117678 p 0 ∘ L') ⊞₂ y) =
      c • w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := w233095 hL
  obtain ⟨e, e', w545244⟩ := w250976.1 low
  have hx := hx.mono (w918754 _ (w467582 p j ∘ L'))
  have hy := hy.mono (w240671 (w467582 p j ∘ L) _)
  have w942729 : c • w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) =
      c • w851296 W (w117678 p 0 ∘ L) ⊞₂ c • w851296 W (w117678 p 0 ∘ L') := by
    rw [(w878789 w545244).1, w658576]
  refine ⟨?_, (w408906 ind ((w386961 low.1).smul c) (w979112 (w866599 low.1) c) hx hy).2⟩
  rw [w942729]
  exact (w986775 ind ((w386961 e.1).smul c) ((w386961 e'.1).smul c) (w942729 ▸ (w386961 low.1).smul c)
    (w979112 ((w866599 e.1).mono (w918754 _ _)) c)
        (w979112 ((w866599 e'.1).mono (w240671 _ _)) c) hx hy).2.2

private theorem w786273 (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    w467582 p j (x + (s : ZMod (p ^ (j + 1))) * y) =
            w467582 p j x + (s : ZMod (p ^ j)) * w467582 p j y + κ (w117678 p 0 x, w117678 p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := w055889 (p := p) j
  obtain ⟨κ₂, h₂⟩ := w632204 (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (w117678 p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, w197875, w659106 (Nat.le_succ j), map_intCast]
  ring

private theorem w887503 (A₁ A₂ : w131897 → ZMod (p ^ (j + 1))) (s : ℤ) :
    w851296 W (v908891 (w117678 p 0 ∘ v642264 A₁ A₂ s) (w117678 p 0 ∘ A₂)) =
        w851296 W (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)) := by
  refine w715882 (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [v908891, v642264, Prod.mk.injEq, Function.comp, w142077, w197875] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem w247105 : w566130 := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := w926828 hA s
  obtain ⟨-, w704560, -⟩ := w233095 hL
  obtain ⟨w977210, w188269, -⟩ := w250976.1 w704560
  obtain ⟨low, high, ind⟩ := w233095 hA
  obtain ⟨-, w874199, -⟩ := w250976.1 high
  obtain ⟨s₁, s₂⟩ := w210900 c hL (hx.eqv.v062926 w977210) (hx'.eqv.v062926 w188269)
  obtain ⟨κ, hκ⟩ := w786273 (p := p) (j := j) s
  set w447730 := v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)
  set H := v642264 (w467582 p j ∘ A₁) (w467582 p j ∘ A₂) s
  have uH : w369767 H := (w250976.1 (w926828 high s)).1
  have w279730 : w704569 H (v908891 (w467582 p j ∘ A₁) (w467582 p j ∘ A₂)) :=
      w373903 (w918754 _ _) (w240671 _ _) s
  have w239445 : w467582 p j ∘ v642264 A₁ A₂ s = fun ω => H ω + κ (w447730 ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • w851296 W w447730 ⊞₂ x (fun ω => H ω + κ (w447730 ω)) = c • w851296 W w447730 ⊞₂ x H := by
    rw [w661912, w548543 hx.eqv hxF uH (ind.symm.mono w279730 fun _ _ e => e) κ, w661912]
  show (c • w851296 W (w117678 p 0 ∘ v642264 A₁ A₂ s) ⊞₂ x (w467582 p j ∘ v642264 A₁ A₂ s)) ⊞₂
      (c • w851296 W (w117678 p 0 ∘ A₂) ⊞₂ x' (w467582 p j ∘ A₂)) = _
  rw [s₁, s₂, w887503, w239445, carry]
  exact (w408906 ind ((w386961 low.1).smul c) (w979112 (w866599 low.1) c)
      ((hx.eqv.v062926 uH).mono w279730)
    ((hx'.eqv.v062926 w874199).mono (w240671 _ _))).2.symm

end w439130.E.w999802

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466 w357961.w080701.w368836

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}

private theorem w686977 {m : ℕ} (E₁ E₂ : w131897 → ZMod m) : v642264 E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [v642264]

private theorem w348571 {m : ℕ} (E₁ E₂ : w131897 → ZMod m) : v642264 E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [v642264]

private theorem w246462 {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w369767 (w117678 p 0 ∘ L) ∧ w369767 (w467582 p j ∘ L) ∧ Indep (w117678 p 0 ∘ L) (w467582 p j ∘ L) :=
  w250976.1 (w879404 hL (w660867 j))

private theorem w716200 {c : ℝ≥0} {x : w583508 W j} (hx : w762319 x) : w762319 (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := w246462 hL
  · simp only [pre]
    rw [w497732, smul_comm, w700113 g e.1, hx.eqv g _ L₁]
    rfl
  · exact (w025576 ind ((w386961 e.1).smul c) ((w140289 _).1.smul c _ (w866599 e.1))
        (hx.eqv.v062926 L₁)).2
      (hx.w252960 _ L₁)

omit [W.IsDense] in
private theorem w680354 (c : ℝ≥0) : w762319 fun E : w131897 → ZMod (p ^ j) => c • w851296 W E :=
  ⟨fun g E hE => by rw [smul_comm, w700113 g hE.1], fun _ hE => (w386961 hE.1).smul c⟩

omit [W.IsDense] in
private theorem w432465 (c : ℝ≥0) {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    pre c (fun E : w131897 → ZMod (p ^ j) => c • w851296 W E) L = c • w851296 W L := by
  have split : w851296 W L = w851296 W (w117678 p 0 ∘ L) ⊞₂ w851296 W (w467582 p j ∘ L) :=
    (w715882 (fun _ _ e => (w660867 j).1 e)
        (w733382 (fun y => (w117678 p 0 y, w467582 p j y)) L)).trans
      (w878789 (w246462 hL).2.2).1
  simp only [pre]
  rw [split, w658576]

private theorem w496294 (w460165 : w566130) {c : ℝ≥0} {x x' : w583508 W j} (hx : w762319 x)
    (hF : Le x fun E => c • w851296 W E)
    (hx' : w762319 x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := w460165 hx hF hx' L L' hL 1
  have zero := w460165 hx hF hx' L L' hL 0
  rw [w686977, w686977, h _ _ (w536229 hL (w628907 j) (w628907 j))] at one
  rw [w348571, w348571] at zero
  rw [one, zero]

theorem w369580 (w569152 : w566130) : w561869 := by
  intro p _ _ W _ j c x hx hF
  refine ⟨w716200 hx, fun L L' hL => ?_, fun x' hx' h => w496294 w569152 hx hF hx' h⟩
  have := w496294 w569152 hx hF (w680354 c) hF L L' hL
  rwa [w432465 c (w250976.1 hL).2.1] at this

end w439130.E.w999802

end

end
