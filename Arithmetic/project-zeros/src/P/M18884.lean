module

public import P.M08298
public import P.M21759
public import P.M85948

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

namespace w540194

theorem w100929 {w700772 w938284 : Type} {Z : w131897 → w700772} {Z' : w131897 → w938284}
    (h : ∀ ω ω', Z' ω = Z' ω' → Z ω = Z ω') {u : w.A.M.F} (hu : w080701.v050344 Z u) : w080701.v050344 Z' u := by
  intro g hg
  apply hu g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem w688170 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : w131897 → Γ} {X : w131897 → Δ}
    (h : w369767 fun o => (A o, X o)) : w369767 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact w369767.comp h (w546029 (Equiv.ofBijective _ hg))

theorem w950119 {Θ : Type} [Fintype Θ] {T : w131897 → Θ} (hT : w369767 T) (P : Θ → Prop)
    [DecidablePred P] {τ : ℝ} (w242663 : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Θ) : v780494 (fun o => P (T o)) ≤ τ := by
  classical
  rw [w063112.w134808 hT P, w932335.v780494]
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact w242663
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    convert h using 3
    ext x
    simp only [Finset.mem_filter]

theorem w154686 {w700772 w938284 : Type} {Z₁ : w131897 → w700772} {Z₂ : w131897 → w938284} (hi : w080701.Indep Z₁ Z₂) {a p v : w.A.M.F}
    (ha : w080701.v050344 Z₁ a) (hp : w080701.v050344 Z₁ p) (w573381 : w080701.v050344 Z₂ v) (ha0 : a.v463997 = 0) (hp0 : p.v463997 = 0) :
    (a ⊞₂ v) ⊞₂ p = (a ⊞₂ p) ⊞₂ v := by
  have hap : (a ⊞₂ p).v463997 = 0 := by rw [w560912.w115079, ha0, hp0, add_zero]
  have h := (w986775 hi (w755866 w.A.prod ha0) (w755866 w.A.prod hp0)
    (w755866 w.A.prod hap) ha hp w573381 (fun g _ => w834850 g)).2.2
  rwa [w360789, w360789] at h

end w540194

variable {w654877 Γ Γ' Δ : Type} [Fintype w654877] [Fintype Γ] [Fintype Γ'] [Fintype Δ] [Nonempty w654877]

open Classical in
theorem w975252 {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} (w640850 : ∀ d, Function.Bijective fun b => act' b d)
    {j : w654877 × Γ' → Γ} (hj : v527728 j) (ρ : ℝ≥0) {ξ : w889322 w Γ} {w005195 : w889322 w Γ'} {y : w889322 w Δ}
    {δ e e' S Λ τ : ℝ}
    (hn : w623087 (w062687 ρ Prod.fst (v663963 j hj ξ)) (w062687 ρ Prod.fst (v663963 Prod.snd w650351 w005195)) e)
    (hM : v974137 ξ S Λ e') (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : w654877 × Γ' × Δ =>
        act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card w654877 * Fintype.card Γ' * Fintype.card Δ))
    (h : Le act ξ y δ) : Le act' w005195 y (δ + 2 * e + e' + Λ * w001460 τ S) := by
  refine ⟨w640850, fun B X hBX => ?_⟩
  obtain ⟨U, hT⟩ := w920300.w541013.w200861.w009327 (Θ := w654877) (fun o => (B o, X o)) hBX
  have hT₂ : w369767 fun o => ((U o, B o), X o) := by
    let eq : (Γ' × Δ) × w654877 ≃ (w654877 × Γ') × Δ :=
      { toFun := fun p => ((p.2, p.1.1), p.1.2), invFun := fun q => ((q.1.2, q.2), q.1.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact w369767.comp hT (w546029 eq)
  have hT₃ : w369767 fun o => (U o, B o, X o) := w369767.comp hT₂ (w546029 (Equiv.prodAssoc _ _ _))
  have hT₄ : w369767 fun o => ((U o, act' (B o) (X o)), X o) := by
    have hg : Function.Bijective fun p : (w654877 × Γ') × Δ => ((p.1.1, act' p.1.2 p.2), p.2) := by
      constructor
      · rintro ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, h1⟩, rfl⟩ := he
        rw [(w640850 d).1 h1]
      · rintro ⟨⟨a, c⟩, d⟩
        obtain ⟨b, hb⟩ := (w640850 d).2 c
        exact ⟨((a, b), d), by simp only at hb ⊢; rw [hb]⟩
    exact w369767.comp hT₂ (w546029 (Equiv.ofBijective _ hg))
  obtain ⟨w109544, hX, w162834⟩ := w250976.1 hT₂
  obtain ⟨w729645, -, w005332⟩ := w250976.1 hT₄
  obtain ⟨-, hU, hiV⟩ := w250976.1 hT
  obtain ⟨hB, -, -⟩ := w250976.1 hBX
  obtain ⟨-, hB₂, -⟩ := w250976.1 w729645
  have hV₂ : w369767 fun o => (act' (B o) (X o), X o) := w540194.w688170 w640850 hBX
  have hA : w369767 fun o => j (U o, B o) := w369767.comp w109544 hj
  have hA₂ : w369767 fun o => j (U o, act' (B o) (X o)) := w369767.comp w729645 hj
  have w611673 : w369767 fun o => (j (U o, B o), X o) :=
    w250976.2 ⟨hA, hX, w162834.mono (fun _ _ h => congrArg j h) (fun _ _ h => h)⟩
  have hA₁ : w369767 fun o => act (j (U o, B o)) (X o) := (w250976.1 (w540194.w688170 h.1 w611673)).1
  have hδ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X)
      (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ≤ δ := h.2 _ X w611673
  have hpr : v780494 (fun o => act (j (U o, B o)) (X o) ≠ j (U o, act' (B o) (X o))) ≤ τ :=
    w540194.w950119 hT₃
      (fun p : w654877 × Γ' × Δ => act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)) w242663
      (by rw [Fintype.card_prod, Fintype.card_prod]; push_cast; convert hτ using 1; ring)
  have w245098 : dist (ξ.Y fun o => act (j (U o, B o)) (X o)) (ξ.Y fun o => j (U o, act' (B o) (X o))) ≤
      e' + Λ * w001460 τ S := hM _ _ hA₁ hA₂ τ w242663 hτ₁ hpr
  have hn₁ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • w851296 w.A.tow058570 U)
      (w005195.Y B ⊞₂ ρ • w851296 w.A.tow058570 U) ≤ e := hn _ w109544
  have hn₂ : dist (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • w851296 w.A.tow058570 U)
      (w005195.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • w851296 w.A.tow058570 U) ≤ e := hn _ w729645
  have hF₁ : w080701.v050344 (fun o => (U o, B o)) (ρ • w851296 w.A.tow058570 U) ∧
      (ρ • w851296 w.A.tow058570 U).v463997 = 0 := by
    have hf := w451044 ρ Prod.fst (v665726 : w889322 w (w654877 × Γ')) _ w109544
    have hm := w639029 ρ Prod.fst (v665726 : w889322 w (w654877 × Γ')) _ w109544
    simp only [v665726, w305512] at hf hm
    exact ⟨hf, hm⟩
  have hF₂ : w080701.v050344 (fun o => (U o, act' (B o) (X o))) (ρ • w851296 w.A.tow058570 U) := by
    have hf := w451044 ρ Prod.fst (v665726 : w889322 w (w654877 × Γ')) _ w729645
    simp only [v665726, w305512] at hf
    exact hf
  have w963781 : w080701.v050344 U (ρ • w851296 w.A.tow058570 U) := fun g hg => by
    rw [smul_comm, w866599 (W := w.A.tow058570) (w250976.1 w109544).1.1 g hg]
  have w573381 := y.fix X hX
  have r₀ := w540194.w154686 w162834 (w540194.w100929 (fun _ _ h => congrArg Prod.snd h) (w005195.fix B hB))
    hF₁.1 w573381 (w005195.mean B hB) hF₁.2
  have r₁ := w540194.w154686 w162834 (w540194.w100929 (fun _ _ h => congrArg j h) (ξ.fix _ hA))
    hF₁.1 w573381 (ξ.mean _ hA) hF₁.2
  have r₂ := w540194.w154686 w005332 (w540194.w100929 (fun _ _ h => congrArg j h) (ξ.fix _ hA₂))
    hF₂ w573381 (ξ.mean _ hA₂) hF₁.2
  have r₃ := w540194.w154686 w005332
    (w540194.w100929 (fun _ _ h => congrArg Prod.snd h) (w005195.fix _ hB₂)) hF₂ w573381 (w005195.mean _ hB₂) hF₁.2
  have w907694 := (w889322.box w005195 y).fix _ hBX
  have w027935 := w540194.w100929 (Z := fun o => (act' (B o) (X o), X o)) (Z' := fun o => (B o, X o))
    (fun _ _ h => by simp only [Prod.mk.injEq] at h ⊢; rw [h.1, h.2]; exact ⟨rfl, rfl⟩) ((w889322.box w005195 y).fix _ hV₂)
  have iso := w570998 hBX.1 hU.1 hiV w907694 w027935 w963781 ((w889322.box w005195 y).mean _ hBX)
    ((w889322.box w005195 y).mean _ hV₂) hF₁.2
  simp only [w889322.box, w889322.w076975] at iso
  rw [← iso]
  have t₁ := w933315 (w005195.Y B ⊞₂ ρ • w851296 w.A.tow058570 U) (y.Y X)
    (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • w851296 w.A.tow058570 U) (y.Y X)
  have t₂ := w933315 (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) (ρ • w851296 w.A.tow058570 U)
    (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • w851296 w.A.tow058570 U)
  have t₃ := w933315 (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • w851296 w.A.tow058570 U)
    (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) (ρ • w851296 w.A.tow058570 U)
  have w798602 := w933315 (ξ.Y (fun o => act (j (U o, B o)) (X o))) (y.Y X)
    (ξ.Y (fun o => j (U o, act' (B o) (X o)))) (y.Y X)
  have t₄ := w933315 (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • w851296 w.A.tow058570 U) (y.Y X)
    (w005195.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • w851296 w.A.tow058570 U) (y.Y X)
  rw [dist_self, add_zero] at t₁ t₂ t₃ w798602 t₄
  rw [dist_comm] at hn₁
  calc _ ≤ dist ((w005195.Y B ⊞₂ y.Y X) ⊞₂ ρ • w851296 w.A.tow058570 U)
          ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • w851296 w.A.tow058570 U) +
        dist ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • w851296 w.A.tow058570 U)
          ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • w851296 w.A.tow058570 U) +
        dist ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • w851296 w.A.tow058570 U)
          ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • w851296 w.A.tow058570 U) +
        dist ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • w851296 w.A.tow058570 U)
          ((w005195.Y (fun o => act' (B o) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • w851296 w.A.tow058570 U) :=
        (dist_triangle _ _ _).trans (add_le_add (dist_triangle4 _ _ _ _) le_rfl)
    _ ≤ e + δ + (e' + Λ * w001460 τ S) + e := by
        rw [← r₀, ← r₁] at t₁
        rw [← r₂, ← r₃] at t₄
        linarith
    _ = δ + 2 * e + e' + Λ * w001460 τ S := by ring

end v477383

end w920300
