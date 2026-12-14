import P.M97351
import P.M86999

open scoped NNReal
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)

private theorem w094724 {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit ((q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
  (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right n <|
    (Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)

private theorem w032415 {Γ : Type} (g h : w354531) (X : w131897 → Γ) :
    w205776 (g * h * g⁻¹) (w205776 g X) = w205776 g (w205776 h X) := by
  funext ω
  change X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

section w065918
variable {ι : Type} {dep : ι → ℕ} {N q : ℕ}

private def w546329 (u c : ι → ZMod N) : (w536022 dep → ZMod N) →+ (w536022 dep → ZMod N) where
  toFun v
    | (β, false) => v (β, false) + c (G.w036615.v153197 β) * v (β, true)
    | (β, true) => u (G.w036615.v153197 β) * v (β, true)
  map_zero' := by funext ⟨β, b⟩; cases b <;> simp
  map_add' v w := by funext ⟨β, b⟩; cases b <;> simp <;> ring

private theorem w495318 (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (w546329 (dep := dep) u c) := by
  intro w
  let x : w036615 dep → ZMod N := fun β => ((hu (G.w036615.v153197 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.w036615.v153197 β) * x β
    | (β, true) => x β, ?_⟩
  funext ⟨β, b⟩; cases b
  · change w (β, false) - c (G.w036615.v153197 β) * x β + c (G.w036615.v153197 β) * x β = w (β, false)
    ring
  · change u (G.w036615.v153197 β) * (_ * w (β, true)) = w (β, true)
    rw [← mul_assoc, (hu _).mul_val_inv, one_mul]

private theorem w308129 (w892880 : ι → ℕ) (z : ι → ℤ)
    (E : w536022 dep → w131897 → ZMod N) (ω : w131897) :
    (fun α => w900112 q w892880 z E α ω) =
      w546329 (fun l => (q : ZMod N) ^ w892880 l) (fun l => (z l : ZMod N)) (E · ω) := by
  funext ⟨β, b⟩; cases b <;> rfl

end w065918

theorem w131692 {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (S : w361980 d n) {dep : ι → ℕ} {F : w536022 dep → w226370} {z : ι → ℤ}
    {g : w354531} {y : A.M.F} {e p p' m : ℝ} (hF : ∀ α, Loc (F α))
    (hoff : w587580 (w982874 g F) (G.v099498 dep z F) p')
    (hy : v288354.w836350 S F y e (p + p') m) : v288354.w836350 S F (g⁻¹ • y) e p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w217514, w457309, w977626, -⟩ :=
      w776761
  obtain ⟨B, hB, hP⟩ := hy
  refine ⟨B, hB, fun P w755951 w982678 E hE => ?_⟩
  let N := (P : ℕ) ^ n
  have w090448 := w217514 _ (w982874 g F) (G.v099498 dep z F) _ p p' (w457309 _ F E p hE hF g) hoff
  let Φ := w546329 (dep := dep) (N := N) (fun _ => 1) fun l => ((-z l : ℤ) : ZMod N)
  have hcast : ∀ ω, Φ (fun α => ((G.v099498 dep z F α ω : ℤ) : ZMod N)) =
      fun α => ((F α ω : ℤ) : ZMod N) := by
    intro ω
    funext ⟨β, b⟩
    cases b
    · change (((F (β, false) + z (G.w036615.v153197 β) • F (β, true)) ω : ℤ) : ZMod N) +
          ((-z (G.w036615.v153197 β) : ℤ) : ZMod N) * ((F (β, true) ω : ℤ) : ZMod N) =
        ((F (β, false) ω : ℤ) : ZMod N)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P w755951 w982678 _ <|
    w977626 _ (G.v099498 dep z F) (fun α => w205776 g (E α)) (p + p') F Φ w090448
      (w495318 _ _ fun _ => isUnit_one) hcast
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := hw _ fun β => funext fun ω =>
      congrArg (fun v => Φ v β) <| funext fun α =>
        congrFun ((w032415 g h (E α)).trans (congrArg (w205776 g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rwa [show A.w420401 P (g⁻¹ • y) = g⁻¹ • A.w420401 P y from v746865.w925127 P g⁻¹ y,
      _root_.dist_smul]

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N q : ℕ} [NeZero N]

theorem w564372 (w892880 : ι → ℕ) (z : ι → ℤ) (E : w536022 dep → w131897 → ZMod N)
    (hq : IsUnit (q : ZMod N)) (hE : w369767 fun ω α => E α ω) :
    w369767 fun ω α => w900112 q w892880 z E α ω := by
  have hs := w495318 (dep := dep) (fun l => (q : ZMod N) ^ w892880 l)
    (fun l => (z l : ZMod N)) fun l => hq.pow _
  convert hE.comp (w080701.w904530 _ hs) using 1
  funext ω
  exact w308129 w892880 z E ω

omit [DecidableEq ι] [Fintype ι] in
theorem w826137 (w892880 : ι → ℕ) (z : ι → ℤ) (E : w536022 dep → w131897 → ZMod N)
    (hq : IsUnit (q : ZMod N)) (y : ι → ZMod N) (hy : ∀ l, (q : ZMod N) ^ w892880 l * y l = z l) :
    G.v099498 dep y (w900112 q w892880 0 E) = w900112 q w892880 z E := by
  funext ⟨β, b⟩
  cases b
  · funext ω
    change E (β, false) ω + ((0 : ι → ℤ) (G.w036615.v153197 β) : ZMod N) * E (β, true) ω +
        y (G.w036615.v153197 β) * ((q : ZMod N) ^ w892880 (G.w036615.v153197 β) * E (β, true) ω) =
      E (β, false) ω + (z (G.w036615.v153197 β) : ZMod N) * E (β, true) ω
    rw [← hy]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    ring
  · rfl

end Frame

namespace v235887
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ)

theorem w172871 (z : ι → ℤ) (s t : w036615 dep → ℝ≥0) (b : ℝ) :
    a.w454658 (a.w696550 z s t b) := by
  intro P hP w158248 E hE h hh
  have hF := w564372 a.w734448 z E (w094724 w158248 n) hE
  obtain ⟨_, _, hz⟩ := (K.level.isExact P hP).zeta
  have hfix : (fun α => w205776 h (w900112 a.q a.w734448 z E α)) =
      w900112 a.q a.w734448 z E := by
    funext ⟨β, b⟩ ω
    cases b
    · change w205776 h (E (β, false)) ω + _ * w205776 h (E (β, true)) ω =
        E (β, false) ω + _ * E (β, true) ω
      rw [hh, hh]
    · change _ * w205776 h (E (β, true)) ω = _ * E (β, true) ω
      rw [hh]
  change ((A.res P).act.hom h).app Unit
      ((K.level.w530544 P (w900112 a.q a.w734448 z E) (G.wt dep s t)).step b) =
    (K.level.w530544 P (w900112 a.q a.w734448 z E) (G.wt dep s t)).step b
  rw [← w058570.w372066, ← w058570.v050755, hz.w163620 _ _ h hF, hfix]

theorem w208569 {α : Type} (U : α → w539527 A n (w536022 dep)) (x : w689164 α)
    (hU : ∀ i, a.w454658 (U i)) :
    a.w454658 fun P E => x.eval fun i => U i P E := by
  intro P hP w158248 E hE h hh
  induction x with
  | atom i => exact hU i P hP w158248 E hE h hh
  | sup x y ihx ihy => exact (v747052.Hom.w107827 _ _ _).trans (congrArg₂ (· ⊔ ·) ihx ihy)
  | inf x y ihx ihy => exact (v747052.Hom.w102243 _ _ _).trans (congrArg₂ (· ⊓ ·) ihx ihy)

end v235887

end w403962.w816080
