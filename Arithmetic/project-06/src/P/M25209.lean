module

public import P.M88747
public import P.M37078

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w322504

theorem w913720 {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have pos : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have h₁ : D < √N * r := (div_lt_iff₀ hr).1 (Real.lt_sqrt_of_sq_lt hN)
  have h₂ := h N (Nat.cast_pos.1 pos)
  have h₃ := mul_lt_mul_of_pos_right h₁ (Real.sqrt_pos.2 pos)
  rw [mul_right_comm, Real.mul_self_sqrt pos.le] at h₃
  linarith

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

theorem w058320 {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, w225675 (z i) = c)
    (h : ∀ N, w530770 (w502595 z N) (z N) = 0) (N : ℕ) : w225675 (w502595 z N) = c * √N := by
  have sq : w225675 (w502595 z N) ^ 2 = c ^ 2 * N := by
    induction N with
    | zero => simp [w502595]
    | succ N ih => rw [w502595, w909958, ih, hn, h]; push_cast; ring
  rw [← Real.sqrt_sq (w603083 _), sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem w848504.w502595 {𝒦 : Set X} (h : w848504 𝒦) {z : ℕ → X} {N : ℕ} (hz : ∀ i < N, z i ∈ 𝒦) : w502595 z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz N (by omega))

variable [MulAction w328301 X] [IsIsometricSMul w328301 X] [SMulCommClass w328301 ℝ≥0 X]
theorem w896056 {x : X} (g : ℕ → w328301) (h : ∀ N, w530770 (w502595 (fun i => g i • x) N) (g N • x) = 0) : w521195 x := by
  intro p hp
  refine w913720 (D := w225675 p * w225675 x) fun N _ => ?_
  have hn : ∀ i, w225675 (g i • x) = w225675 x := fun i => by rw [w225675, ← w834850 (g i), _root_.dist_smul, w225675]
  have h₁ := w172238 p (fun i => g i • x) N
  have h₂ : ∀ i, w530770 p (g i • x) = w530770 x p := fun i => by rw [← hp (g i), w446982, hp, w044525]
  simp only [h₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc, ← w058320 (w603083 x) hn h]
  exact h₁.trans ((le_abs_self _).trans (w248048 _ _))

theorem w103891 {I σ J} (h : w986132 ∅ I σ J) {x : X} (hN : w521195 x) (hx : w964890 I x) {N : ℕ}
    (pos : 0 < N) : w225675 (w502595 (fun i => σ i • x) N) ≤ w225675 x * √N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have h₁ := w858491 h (u := x) (by simpa using hx) pos
  rw [w222082 hx, (w999140 x).1 hN, ← w225675, w114542, w889675, NNReal.coe_inv, NNReal.coe_natCast, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h₁
  refine (pow_le_pow_iff_left₀ (w603083 _) (mul_nonneg (w603083 _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hN'.le]
  refine h₁.trans_eq ?_
  field_simp
end Cone

variable {K : Type} [Field K] {W : w058570 K} {ι : Type} [Fintype ι]

theorem w842465 {x : W.M.F} (h : w521195 x) : x.v463997 = 0 := by
  have inv : ∀ c, w610132 (w560912.const c : W.M.F) := fun c g =>
    w560912.w509320 _ (W.w610832 g Unit) ((W.act.hom g).app Unit).map_top' c
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [w044525, w560912.w120078] at h₁ h₂
  linarith

theorem w744132 (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, w600593 (z i) S ≤ w600593 (w502595 z N) S := by
  induction N with
  | zero =>
    have e : w454197 (0 : W.M.F) S = 0 := funext fun a => by
      rw [w454197, w560912.w767154]; split_ifs <;> simp [w629957]
    simp [w502595, w600593, e]
  | succ N ih => rw [Finset.sum_range_succ, w502595]; linarith [w663292 (w502595 z N) (z N) S]

theorem w963509 (g : w328301) (x : W.M.F) (S : W.M.Sub ι) : w600593 (g • x) ((W.act.hom g).app ι S) = w600593 x S := by
  simp only [w600593, w454197, W.v050755, W.w372066, ← v747052.Hom.w048967, ← v747052.Hom.w102243, W.w610832]

theorem w731240 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) : w964890 I (W.F x) := fun g _ hg hd => by
  rw [W.v050755, W.w692932 g ⟨I, h⟩, h.w258253 hg hd.symm]

theorem w262953 {I : Finset v642603} {S : W.M.Sub ι} (hS : v747052.v968609 (w516530 W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : w328301) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι S = S := by
  have two : ∀ {ι : Type} [Fintype ι] {A B : W.M.Sub ι},
      (∃ I', Disjoint I I' ∧ ∀ (g : w328301) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι A = A) →
      (∃ I', Disjoint I I' ∧ ∀ (g : w328301) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι B = B) →
      ∃ I', Disjoint I I' ∧ ∀ (g : w328301) J, Renaming g.1 J → Disjoint I' J →
        (W.act.hom g).app ι A = A ∧ (W.act.hom g).app ι B = B := fun ⟨I₁, d₁, h₁⟩ ⟨I₂, d₂, h₂⟩ =>
    ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, fun g J hg hd =>
      ⟨h₁ g J hg (Finset.disjoint_union_left.1 hd).1, h₂ g J hg (Finset.disjoint_union_left.1 hd).2⟩⟩
  induction hS with
  | gen h =>
    obtain ⟨I', hd, x, a, -, hx, rfl⟩ := h
    exact ⟨I', hd, fun g J hg w513829 => congrArg (w560912.step · a) (w731240 hx g J hg w513829)⟩
  | bot => exact ⟨∅, by simp, fun g _ _ _ => v747052.Hom.w696044 _⟩
  | inf _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [v747052.Hom.w102243, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | sup _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [v747052.Hom.w107827, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | map t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [v747052.Hom.w169061, h.2 g J hg hd]⟩
  | comap t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [v747052.Hom.w884161, h.2 g J hg hd]⟩

theorem w595654 {I : Finset v642603} {x : W.M.F} (hN : w521195 x) (hx : w964890 I x) {S : W.M.Sub ι}
    (hS : v747052.v968609 (w516530 W I) ι S) : w600593 x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := w262953 hS
  obtain ⟨σ, J, hσ, w513829⟩ := w235487 (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, le⟩ := w737147 S
  refine w913720 (D := C * w225675 x) fun N pos => ?_
  have e : ∀ i, w600593 (σ i • x) S = w600593 x S := fun i => by
    rw [← w963509 (σ i) x S,
      fix (σ i) _ (hσ.w800454 i).renaming.1 (Finset.disjoint_union_right.2 ⟨hd.symm, (w513829 i).symm⟩)]
  have h₁ := w744132 (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans ((le _).trans (mul_le_mul_of_nonneg_left (w103891 hσ hN hx pos) hC))

theorem w810014 {I : Finset v642603} {x : W.M.F} (hN : w521195 x) (hx : w964890 I x)
    (ind : ∀ U ∈ w516530 W I, w530770 (w560912.v777704 U) x = 0) {S : W.M.Sub ι} (hS : v747052.v968609 (w516530 W I) ι S) :
    w600593 x S = 0 :=
  w741735 (w842465 hN) (fun _ _ _ h => w595654 hN hx h) (fun U hU => by rw [w511144, ind U hU]) hS

theorem w730136 {I : Finset v642603} {x y : W.M.F} (hN : w521195 x) (hx : w964890 I x)
    (ind : ∀ U ∈ w516530 W I, w530770 (w560912.v777704 U) x = 0) (hy : w117804 W I y) : w530770 x y = 0 :=
  w598640 (w842465 hN) (fun _ hS => w810014 hN hx ind hS) hy

theorem w338052 {U : W.M.Sub Unit} {x : W.M.F} (h : ∀ a, w553964 (U ⊓ x.step a) = w553964 U * w553964 (x.step a)) :
    w530770 (w560912.v777704 U) x = w553964 U * x.v463997 := by
  have top : w553964 (⊤ : W.M.Sub Unit) = 1 := W.mass
  rw [← one_mul x.v463997, ← w560912.w120078, ← w560912.w226703, w560912.w881173, w560912.w881173,
    ← integral_const_mul]
  simp only [w230914, h, top, top_inf_eq, mul_sub, mul_ite, mul_one, mul_zero]

end w357961.w080701
