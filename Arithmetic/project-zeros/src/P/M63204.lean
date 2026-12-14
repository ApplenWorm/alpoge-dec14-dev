module

public import P.M08298
public import P.M21759

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

namespace w983403

open Classical in
theorem w866735 {Ω : Type} [Fintype Ω] {E : w131897 → Ω} (hE : w369767 E) (P : Ω → Prop) {τ : ℝ} (w242663 : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Ω) : v780494 (fun o => P (E o)) ≤ τ := by
  classical
  rw [w063112.w134808 hE P, w932335.v780494]
  by_cases hc : (Fintype.card Ω : ℝ) = 0
  · rw [hc, div_zero]
    exact w242663
  · rw [div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc))]
    convert h using 3

theorem w460177 {Ω T : Type} [Fintype Ω] [Fintype T] {E : w131897 → Ω} (hE : w369767 E) {f : Ω → T}
    (hf : Function.Bijective f) : w369767 fun o => f (E o) :=
  w369767.comp hE (w546029 (Equiv.ofBijective f hf))

theorem w005887 {Ω : Type} {Z : w131897 → Ω} {x y : w.A.M.F} (hx : v050344 Z x) (hy : v050344 Z y) : v050344 Z (x ⊞₂ y) := by
  intro g hg
  rw [w497732, hx g hg, hy g hg]

theorem w184614 {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {Z : w131897 → Ω} {Z' : w131897 → Ω'} (w518767 : Indep Z Z') {x y y' : w.A.M.F}
    (hx0 : x.v463997 = 0) (hx : v050344 Z x) (hy : v050344 Z' y) (hy' : v050344 Z' y') :
    x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  have hN := w755866 w.A.prod hx0
  have h0 : w521195 (0 : w.A.M.F) := w755866 w.A.prod w560912.w745794
  have hN' : w521195 (x ⊞₂ 0) := by rw [w360789]; exact hN
  have h := (w986775 w518767 hN h0 hN' hx (w549490 Z) hy hy').2.2
  rw [w305512, w360789] at h
  exact h.symm

theorem w814744 {Ω T : Type} [Fintype Ω] [Fintype T] {f : Ω → T} (hf : Function.Injective f)
    (hc : Fintype.card Ω = Fintype.card T) : Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩

theorem w812984 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : w131897 → Γ} {X : w131897 → Δ}
    (h : w369767 fun o => (A o, X o)) : w369767 A :=
  (w250976.1 h).1

theorem w688170 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : w131897 → Γ} {X : w131897 → Δ}
    (h : w369767 fun o => (A o, X o)) : w369767 fun o => act (A o) (X o) := by
  have hu := w460177 (f := fun p : Γ × Δ => (act p.1 p.2, p.2)) h (w814744 (by
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩) rfl)
  exact w812984 hu

end w983403

variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]

open Classical in
theorem w629013 {act act' : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ S Λ e τ : ℝ} (h : Le act ξ y δ)
    (w640850 : ∀ d, Function.Bijective fun a => act' a d) (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hM : v974137 ξ S Λ e) : Le act' ξ y (δ + e + Λ * w001460 τ S) := by
  refine ⟨w640850, fun A X w611673 => ?_⟩
  have hU := w983403.w688170 h.1 w611673
  have hU' := w983403.w688170 w640850 w611673
  have hpr : v780494 (fun o => act (A o) (X o) ≠ act' (A o) (X o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      exact hτ
    have hp : v780494 (fun o => act' (A o) (X o) ≠ act (A o) (X o)) ≤ τ :=
      w983403.w866735 w611673 (fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2) w242663 (by convert hc)
    exact le_trans (le_of_eq (w063112.w262259 fun o => ne_comm)) hp
  have hm := hM _ _ hU hU' τ w242663 hτ₁ hpr
  have h1 := h.2 A X w611673
  have h2 := w933315 (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act' (A o) (X o)) (y.Y X)
  rw [dist_self, add_zero] at h2
  calc _ ≤ dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (ξ.Y (fun o => act' (A o) (X o)) ⊞₂ y.Y X) :=
        dist_triangle _ _ _
    _ ≤ δ + e + Λ * w001460 τ S := by linarith

open Classical in
theorem w544287 [Nonempty Δ] {act : Γ → Δ → Γ} {w840240 : Δ → Θ → Δ} {w647265 : Γ → Θ → Γ} {ξ : w889322 w Γ}
    {η : w889322 w Δ} {y : w889322 w Θ} {α β S Λ e τ : ℝ} (h₁ : Le act ξ η α) (h₂ : Le w840240 η y β)
    (w294764 : ∀ c, Function.Bijective fun a => w647265 a c) (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (w647265 p.1 p.2.2) p.2.1 ≠ act p.1 (w840240 p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ * Fintype.card Θ))
    (hM : v974137 ξ S Λ e) : Le w647265 ξ y (2 * α + 2 * β + e + Λ * w001460 τ S) := by
  refine ⟨w294764, fun A X w611673 => ?_⟩
  obtain ⟨D, hD, w793388⟩ := w264918 Δ w611673.1
  have hB0 : w369767 fun o => (D o, (A o, X o)) := w250976.2 ⟨hD, w611673, w793388⟩
  have hcard : Fintype.card (Δ × Γ × Θ) = Fintype.card (Γ × Δ × Θ) := by
    simp only [Fintype.card_prod]; ring
  have w439582 : Fintype.card (Δ × Γ × Θ) = Fintype.card ((Γ × Δ) × Θ) := by
    simp only [Fintype.card_prod]; ring
  have i₁ := fun d => (h₁.1 d).1
  have i₂ := fun c => (h₂.1 c).1
  have i₃ := fun c => (w294764 c).1
  have u₀ : w369767 fun o => (A o, (D o, X o)) :=
    w983403.w460177 (f := fun p : Δ × Γ × Θ => (p.2.1, (p.1, p.2.2))) hB0
      (w983403.w814744 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        exact ⟨hh.2.1, hh.1, hh.2.2⟩) hcard)
  have u₁ : w369767 fun o => ((A o, w840240 (D o) (X o)), X o) :=
    w983403.w460177 (f := fun p : Δ × Γ × Θ => ((p.2.1, w840240 p.1 p.2.2), p.2.2)) hB0
      (w983403.w814744 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨ha, hd⟩, hc⟩ := hh
        subst hc
        exact ⟨i₂ c hd, ha, rfl⟩) w439582)
  have w188269 : w369767 fun o => (act (A o) (w840240 (D o) (X o)), (w840240 (D o) (X o), X o)) :=
    w983403.w460177 (f := fun p : Δ × Γ × Θ => (act p.2.1 (w840240 p.1 p.2.2), (w840240 p.1 p.2.2, p.2.2))) hB0
      (w983403.w814744 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc
        rw [hd] at hb
        exact ⟨i₂ c hd, i₁ _ hb, rfl⟩) hcard)
  have u₃ : w369767 fun o => (act (w647265 (A o) (X o)) (D o), (D o, X o)) :=
    w983403.w460177 (f := fun p : Δ × Γ × Θ => (act (w647265 p.2.1 p.2.2) p.1, (p.1, p.2.2))) hB0
      (w983403.w814744 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c (i₁ d hb), rfl⟩) hcard)
  have u₄ : w369767 fun o => (w647265 (A o) (X o), (D o, X o)) :=
    w983403.w460177 (f := fun p : Δ × Γ × Θ => (w647265 p.2.1 p.2.2, (p.1, p.2.2))) hB0
      (w983403.w814744 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) hcard)
  have u₅ : w369767 fun o => ((w647265 (A o) (X o), D o), X o) :=
    w983403.w460177 (f := fun p : Δ × Γ × Θ => ((w647265 p.2.1 p.2.2, p.1), p.2.2)) hB0
      (w983403.w814744 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨hb, hd⟩, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) w439582)
  obtain ⟨hA, hX, -⟩ := w250976.1 w611673
  obtain ⟨-, hDX, iA⟩ := w250976.1 u₀
  have w956976 := (w250976.1 u₁).1
  obtain ⟨w955620, w289761, w571457⟩ := w250976.1 w188269
  have w914407 := (w250976.1 w289761).1
  obtain ⟨w792005, -, iC⟩ := w250976.1 u₃
  obtain ⟨w122372, -, w854307⟩ := w250976.1 u₄
  have w634217 := (w250976.1 u₅).1
  have w427552 := ξ.fix A hA
  have w953869 := ξ.fix _ w955620
  have w464974 := ξ.fix _ w792005
  have w907011 := ξ.fix _ w122372
  have w941658 : v050344 (fun o => (D o, X o)) (η.Y D) := (η.fix D hD).mono fun ω ω' h => congrArg Prod.fst h
  have w810530 : v050344 (fun o => (D o, X o)) (y.Y X) := (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have w962400 : v050344 (fun o => (D o, X o)) (η.Y fun o => w840240 (D o) (X o)) :=
    (η.fix _ w914407).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have w229808 : v050344 (fun o => (w840240 (D o) (X o), X o)) (η.Y fun o => w840240 (D o) (X o)) :=
    (η.fix _ w914407).mono fun ω ω' h => congrArg Prod.fst h
  have w462535 : v050344 (fun o => (w840240 (D o) (X o), X o)) (y.Y X) :=
    (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have e0 : (ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D = ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X) := by
    rw [← w983403.w184614 iA (ξ.mean A hA) w427552 w810530 w941658, w661912 (y.Y X)]
  have e1 : ξ.Y A ⊞₂ ((η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X :=
    w983403.w184614 iA (ξ.mean A hA) w427552 w962400 w810530
  have e2 := w983403.w184614 w571457 (ξ.mean _ w955620) w953869 w229808 w462535
  have w033666 := w983403.w184614 iC (ξ.mean _ w792005) w464974 w941658 w810530
  have w574061 : (ξ.Y (fun o => w647265 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X =
      (ξ.Y (fun o => w647265 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D := by
    rw [← w983403.w184614 w854307 (ξ.mean _ w122372) w907011 w941658 w810530, w661912 (η.Y D),
      w983403.w184614 w854307 (ξ.mean _ w122372) w907011 w810530 w941658]
  have w488982 := h₂.2 D X hDX
  have dα := h₁.2 A _ w956976
  have dα' := h₁.2 _ D w634217
  have hpr : v780494 (fun o => act (A o) (w840240 (D o) (X o)) ≠ act (w647265 (A o) (X o)) (D o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (w647265 p.1 p.2.2) p.2.1 ≠ act p.1 (w840240 p.2.1 p.2.2)).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ × Θ) := by
      rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
      exact hτ.trans_eq (by ring)
    have hp : v780494 (fun o => act (w647265 (A o) (X o)) (D o) ≠ act (A o) (w840240 (D o) (X o))) ≤ τ :=
      w983403.w866735 u₀ (fun p : Γ × Δ × Θ => act (w647265 p.1 p.2.2) p.2.1 ≠ act p.1 (w840240 p.2.1 p.2.2))
        w242663 (by convert hc)
    exact le_trans (le_of_eq (w063112.w262259 fun o => ne_comm)) hp
  have w069117 := hM _ _ w955620 w792005 τ w242663 hτ₁ hpr
  have m1 := w933315 (ξ.Y A) (η.Y D ⊞₂ y.Y X) (ξ.Y A) ((η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X)
  have w066881 := w933315 (ξ.Y A ⊞₂ η.Y fun o => w840240 (D o) (X o)) (y.Y X)
    (ξ.Y (fun o => act (A o) (w840240 (D o) (X o))) ⊞₂ η.Y fun o => w840240 (D o) (X o)) (y.Y X)
  have w894543 := w933315 (ξ.Y fun o => act (A o) (w840240 (D o) (X o))) ((η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (w647265 (A o) (X o)) (D o)) ((η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X)
  have w258653 := w933315 (ξ.Y fun o => act (w647265 (A o) (X o)) (D o)) ((η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (w647265 (A o) (X o)) (D o)) (η.Y D ⊞₂ y.Y X)
  have w743280 := w933315 (ξ.Y (fun o => act (w647265 (A o) (X o)) (D o)) ⊞₂ η.Y D) (y.Y X)
    (ξ.Y (fun o => w647265 (A o) (X o)) ⊞₂ η.Y D) (y.Y X)
  rw [dist_self, zero_add] at m1 w258653
  rw [dist_self, add_zero] at w066881 w894543 w743280
  rw [dist_comm] at dα'
  have w267034 : dist ((η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X) (η.Y D ⊞₂ y.Y X) ≤ β := by
    rw [dist_comm]; exact w488982
  have hcan : dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => w647265 (A o) (X o)) ⊞₂ y.Y X) =
      dist ((ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D) ((ξ.Y (fun o => w647265 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D) := by
    refine (w570998 w611673.1 hD.1 w793388.symm ?_ ?_ (η.fix D hD) ?_ ?_ (η.mean D hD)).symm
    · exact w983403.w005887 (w427552.mono fun ω ω' h => congrArg Prod.fst h)
        ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
    · refine w983403.w005887 (w907011.mono fun ω ω' h => ?_) ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · rw [w560912.w115079, ξ.mean A hA, y.mean X hX, add_zero]
    · rw [w560912.w115079, ξ.mean _ w122372, y.mean X hX, add_zero]
  rw [hcan, e0, ← w574061]
  calc _ ≤ dist (ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X)) (ξ.Y A ⊞₂ ((η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X)) +
        dist (ξ.Y A ⊞₂ ((η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => w647265 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ β + (dist ((ξ.Y A ⊞₂ η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X)
          ((ξ.Y (fun o => act (A o) (w840240 (D o) (X o))) ⊞₂ η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (w840240 (D o) (X o))) ⊞₂ ((η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => w647265 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X)) := by
        refine add_le_add (by linarith) ?_
        rw [e1, ← e2]
        exact dist_triangle _ _ _
    _ ≤ β + (α + (e + Λ * w001460 τ S + (β + α))) := by
        refine add_le_add le_rfl (add_le_add (by linarith) ?_)
        refine (dist_triangle _
          (ξ.Y (fun o => act (w647265 (A o) (X o)) (D o)) ⊞₂ ((η.Y fun o => w840240 (D o) (X o)) ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        refine (dist_triangle _ (ξ.Y (fun o => act (w647265 (A o) (X o)) (D o)) ⊞₂ (η.Y D ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        rw [w033666]
        linarith
    _ = 2 * α + 2 * β + e + Λ * w001460 τ S := by ring

end v477383

end w920300
