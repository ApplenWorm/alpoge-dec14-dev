module
public import P.M13121
public import P.M13521
public import P.M52599
public import P.M94378
public import P.M54249
public import P.M41127
public import P.M01722
public import P.M81169
public import P.M62551
public import P.M73837
public import P.M19347
public import P.M92004

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803.w772507.w034346

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

namespace w283461

theorem w514553 (sc : w816080) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.w654244
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.w899016 P hP
  linarith [(sc.w694196 P hP).2]

def w095552 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : w561867 Pl w776805 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) : Box (e.w342685 a Q) ≃ Box (e.w342685 a Q) :=
  Equiv.addRight (Pi.single (e.up π) ((c.val : ℕ) : ZMod (e.w342685 a Q (e.up π))))

theorem w779223 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : w561867 Pl w776805 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) (x : Box (e.w342685 a Q)) :
    w095552 e a π c x (e.up π) = x (e.up π) + ((c.val : ℕ) : ZMod (e.w342685 a Q (e.up π))) := by
  simp [w095552]

theorem w573425 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {Q : σ → ℕ} {a : ℕ} [NeZero a] [∀ α, NeZero (e.w342685 a Q α)] (π : Pl)
    {X : w131897 → Box (e.w342685 a Q)} (hX : w369767 X) {W : w131897 → ZMod a} (w894875 : Indep W X) :
    w369767 (fun o => w095552 e a π (W o) (X o) (e.up π)) ∧
      Indep (fun o => w095552 e a π (W o) (X o) (e.up π)) W := by
  have h := Indep.w381272 hX w894875.symm (w095552 e a π)
  exact ⟨(w834876.1 h.1).1 (e.up π), h.2.mono (fun ω ω' hω => congrFun hω (e.up π)) (fun _ _ hω => hω)⟩

theorem w269437 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [NeZero a] [∀ α, NeZero (e.w342685 a Q α)]
    (π : Pl) {X : w131897 → Box (e.w342685 a Q)} (hX : w369767 X) {W : w131897 → ZMod a} (hW : w369767 W) (w894875 : Indep W X) :
    Indep (fun o => w095552 e a π (W o) (X o) (e.up π)) (fun o => w208934 e a π (X o)) := by
  classical
  have hqa : e.w342685 a Q (e.up π) = a * Q (e.up π) := by simp [w561867.w342685, w561867.up]
  have hdvd : a ∣ e.w342685 a Q (e.up π) := ⟨Q (e.up π), hqa⟩
  have w713276 : e.lo π ≠ e.up π := fun h => by
    have h' := e.injective h
    simp at h'
  let f : Box (e.w342685 a Q) × ZMod a →
      ZMod (e.w342685 a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.w342685 a Q β))) :=
    fun p => (w095552 e a π p.2 p.1 (e.up π), (((p.1 (e.up π)).val : ℕ) : ZMod a), fun β => p.1 β)
  have hinj : Function.Injective f := by
    rintro ⟨x, c⟩ ⟨x', c'⟩ h
    simp only [f, w779223, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hc : c = c' := by
      have h4 := congrArg (ZMod.castHom hdvd (ZMod a)) h1
      simp only [map_add, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val] at h4
      rw [h2] at h4
      exact add_left_cancel h4
    subst hc
    have hx : x (e.up π) = x' (e.up π) := add_right_cancel h1
    refine Prod.ext (funext fun β => ?_) rfl
    by_cases hβ : β = e.up π
    · subst hβ; exact hx
    · exact congrFun h3 ⟨β, hβ⟩
  have hcard : Fintype.card (Box (e.w342685 a Q) × ZMod a) = Fintype.card
      (ZMod (e.w342685 a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.w342685 a Q β)))) := by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (e.up π)]
    ring
  let Ψ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have w286148 : w369767 (v908891 X W) := w250976.2 ⟨hX, hW, w894875.symm⟩
  have hΨ : w369767 (v908891 (fun o => w095552 e a π (W o) (X o) (e.up π))
      (v908891 (fun o => (((X o (e.up π)).val : ℕ) : ZMod a)) (fun o (β : {β // β ≠ e.up π}) => X o β))) :=
    w063112.w523873 w286148 Ψ
  refine (w250976.1 hΨ).2.2.mono (fun _ _ h => h) ?_
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hlo := congrFun h2 ⟨e.lo π, w713276⟩
  have w245098 : (X ω (e.up π)).val % a = (X ω' (e.up π)).val % a := by
    have := congrArg ZMod.val h1
    simpa only [ZMod.val_natCast] using this
  simp only [w208934, w561867.w146183]
  rw [hlo, w245098]

end w283461

theorem w731152 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : w561867 Pl w776805 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a Q α)] (w468052 : e.w077896 a Q) (w158765 : a ≤ 2) (hT : w648824.w841544 sc) (hlo : 3 ≤ sc.lo)
    (w476212 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.w514595 sc (e.w342685 a Q α) (st' α))
    (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π))) (X : w131897 → Box (e.w342685 a Q)) (hX : w369767 X) (π : Pl) :
    -(50 * sc.e * w225675 ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o)))) ≤
      w530770 ((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π)))
        ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) := by
  classical
  haveI : NeZero a := ⟨by have := w468052.1; omega⟩
  have w327966 : ∀ α, w369767 fun o => X o α := (w834876.1 hX).1
  have hqa : e.w342685 a Q (e.up π) = a * Q (e.up π) := by simp [w561867.w342685, w561867.up]
  obtain ⟨W, w527015, w894875⟩ := w357961.w080701.w264918 (ZMod a) hX.1
  have w791558 : Loc W := w527015.1
  obtain ⟨w478342, w254636⟩ := w283461.w573425 π hX w894875
  have w361312 := w283461.w269437 π hX w527015 w894875
  have w800715 : w369767 fun o => w208934 e a π (X o) := w723595 (w550591 e w468052 π) X hX
  have w898405 : w704569 (fun o => X o (e.up π)) X := fun ω ω' h => congrArg (fun x => x (e.up π)) h
  have w732392 : w704569 (fun o => w208934 e a π (X o)) X := fun ω ω' h => congrArg (fun x => w208934 e a π x) h
  have w186282 : v050344 X ((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π))) :=
    ((J' (e.up π)).tow223076.tow889322.fix _ (w327966 _)).mono w898405
  have w639781 : v050344 (fun o => w208934 e a π (X o)) ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) :=
    (w757713 π).tow223076.tow889322.fix _ w800715
  have w612810 : v050344 (fun o => w283461.w095552 e a π (W o) (X o) (e.up π))
      ((J' (e.up π)).tow223076.tow889322.Y (fun o => w283461.w095552 e a π (W o) (X o) (e.up π))) :=
    (J' (e.up π)).tow223076.tow889322.fix _ w478342
  have w191709 : w521195 ((J' (e.up π)).tow223076.tow889322.Y (fun o => w283461.w095552 e a π (W o) (X o) (e.up π))) :=
    w755866 w.A.prod ((J' (e.up π)).tow223076.tow889322.mean _ w478342)
  have w804405 : w521195 (w851296 w.A.tow058570 W) := w386961 w791558
  have w190356 : v050344 W (w851296 w.A.tow058570 W) := w866599 w791558
  have w797454 := w368836.w627729 w894875 w804405 w190356 w186282 (w639781.mono w732392)
  have w975256 : w530770 ((J' (e.up π)).tow223076.tow889322.Y (fun o => w283461.w095552 e a π (W o) (X o) (e.up π)))
      ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) = 0 := by
    have := w368836.w627729 w361312 w191709 w612810 (w357961.w080701.v887503.w918122 _) w639781
    simpa only [w360789, w468558] using this
  have w458530 : w530770 (w851296 w.A.tow058570 W) ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) = 0 := by
    have := w368836.w627729 (w894875.mono (fun _ _ h => h) w732392) w804405 w190356 (w357961.w080701.v887503.w918122 _) w639781
    simpa only [w360789, w468558] using this
  have w972239 := w828581 ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o)))
    ((J' (e.up π)).tow223076.tow889322.Y (fun o => w283461.w095552 e a π (W o) (X o) (e.up π)))
    (w851296 w.A.tow058570 W)
  rw [w044525 _ ((J' (e.up π)).tow223076.tow889322.Y _), w044525 _ (w851296 w.A.tow058570 W), w975256, w458530,
    w044525] at w972239
  have hpr : v780494 (fun o => w136914 (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
      ((1 : ℕ) : ℤ) * w136914 (fun o => w283461.w095552 e a π (W o) (X o) (e.up π)) o) ≤ sc.τ / 4 := by
    have hsub : ∀ o, w136914 (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
        ((1 : ℕ) : ℤ) * w136914 (fun o => w283461.w095552 e a π (W o) (X o) (e.up π)) o →
        X o (e.up π) = (((e.w342685 a Q (e.up π) - 1 : ℕ)) : ZMod (e.w342685 a Q (e.up π))) := by
      intro o ho
      by_contra w713276
      apply ho
      have w573381 := ZMod.val_lt (X o (e.up π))
      have hv' : (X o (e.up π)).val ≠ e.w342685 a Q (e.up π) - 1 := fun h => w713276 (by rw [← h, ZMod.natCast_zmod_val])
      have hw := ZMod.val_lt (W o)
      have w452405 : a ≤ e.w342685 a Q (e.up π) := by
        rw [hqa]; exact Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero (NeZero.ne _))
      have hwv : (((W o).val : ℕ) : ZMod (e.w342685 a Q (e.up π))).val = (W o).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlt : (X o (e.up π)).val + (W o).val < e.w342685 a Q (e.up π) := by omega
      have w949325 : (w283461.w095552 e a π (W o) (X o) (e.up π)).val = (X o (e.up π)).val + (W o).val := by
        rw [w283461.w779223, ZMod.val_add, hwv, Nat.mod_eq_of_lt hlt]
      simp only [w136914, w949325]
      push_cast
      ring
    calc _ ≤ v780494 (fun o => X o (e.up π) = (((e.w342685 a Q (e.up π) - 1 : ℕ)) : ZMod (e.w342685 a Q (e.up π)))) :=
          v724198.w344807 hsub
      _ = 1 / Fintype.card (ZMod (e.w342685 a Q (e.up π))) := (w327966 _).2 _
      _ ≤ sc.τ / 4 := by
        rw [ZMod.card]
        have w190203 : (0 : ℝ) < e.w342685 a Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have w441161 := (J' (e.up π)).hat
        have w722820 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (w283461.w514553 sc)
        rw [div_le_div_iff₀ w190203 (by norm_num)]
        linarith
  have hcard : (Fintype.card (ZMod a) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have ha : (a : ℝ) ≤ 2 := by exact_mod_cast w158765
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
    linarith [Real.add_one_le_exp sc.T]
  have hd := v476208.w991921 w (J' (e.up π)) (J' (e.up π)) le_rfl
    (fun P _ => Nat.coprime_one_left P) w791558 hcard w478342 w254636 (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (w327966 _) hpr
  have hA : 0 ≤ w530770 (((J' (e.up π)).tow223076.tow889322.Y (fun o => w283461.w095552 e a π (W o) (X o) (e.up π))) ⊞₂ (w851296 w.A.tow058570 W)) ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) := by linarith [w972239]
  have hB : w530770 (((J' (e.up π)).tow223076.tow889322.Y (fun o => w283461.w095552 e a π (W o) (X o) (e.up π))) ⊞₂ (w851296 w.A.tow058570 W)) ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) - w530770 ((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π))) ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) ≤
      dist (((J' (e.up π)).tow223076.tow889322.Y (fun o => w283461.w095552 e a π (W o) (X o) (e.up π))) ⊞₂ (w851296 w.A.tow058570 W)) (((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π))) ⊞₂ (w851296 w.A.tow058570 W)) * w225675 ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) := by
    have h5 : w530770 (((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π))) ⊞₂ (w851296 w.A.tow058570 W)) ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) = w530770 ((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π))) ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) := by
      rw [w661912]; exact w797454
    have hq := w097848 (((J' (e.up π)).tow223076.tow889322.Y (fun o => w283461.w095552 e a π (W o) (X o) (e.up π))) ⊞₂ (w851296 w.A.tow058570 W)) (((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π))) ⊞₂ (w851296 w.A.tow058570 W)) ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) 0
    rw [w087532, w087532, h5] at hq
    have w254702 : dist ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) 0 = w225675 ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) := rfl
    rw [w254702] at hq
    linarith
  have hC : dist (((J' (e.up π)).tow223076.tow889322.Y (fun o => w283461.w095552 e a π (W o) (X o) (e.up π))) ⊞₂ (w851296 w.A.tow058570 W)) (((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π))) ⊞₂ (w851296 w.A.tow058570 W)) * w225675 ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) ≤ 50 * sc.e * w225675 ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) := by
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_right hd (w603083 _)
  linarith

end w920300.w502244.w894803.w772507.w034346
