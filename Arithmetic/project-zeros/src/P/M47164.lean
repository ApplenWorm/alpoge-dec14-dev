module

public import P.M09698
public import P.M59365
public import P.M88703
public import P.M70893
public import P.M73837
public import P.M52114
public import P.M07574
public import P.M68071
public import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

section Helpers

variable {w : w883580.w178017}

private lemma w085864 (p : w.A.M.F) : w225675 p = dist p 0 := by
  rw [← w809199 (0 : w.A.M.F) p, w305512, dist_comm]

private lemma w217420 : H (w886509 (∅ : Finset v642603)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset v642603)) → Fin (w855532.size (n : v642603))),
      (v780494 fun ω => w886509 (∅ : Finset v642603) ω = c) = 1 := by
    intro c
    have : (fun ω => w886509 (∅ : Finset v642603) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [v780494]
  simp [hs]

private lemma w360199 {Γ : Type} (Z : w131897 → Γ) : v050344 Z (0 : w.A.M.F) := w357961.w080701.v887503.w918122 Z

private lemma w784581 (θ : ℝ≥0) : w225675 (v036057 w.A.tow058570 θ (0 : w.A.M.F)) = 0 := by
  have hB : (w036615.v114596 (∅ : Finset v642603)).Is (w886509 (∅ : Finset v642603)) := by
    rw [w063112.w420725]
    ext a b
    unfold w357961.w253013
    exact Iff.rfl
  rw [w705388 hB (w360199 _) θ]
  have hneg : w225675 (w457746 w.A.tow058570 (∅ : Finset v642603)) = 0 := by
    have h2 := (w222774 (W := w.A.tow058570) (∅ : Finset v642603)).2
    rw [w217420] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : w036615.v480196 w.A.tow058570 (w036615.v114596 (∅ : Finset v642603)) = w457746 w.A.tow058570 ∅ := by
    simp [w036615.v480196, w036615.v114596]
  refine le_antisymm ?_ (w603083 _)
  calc w225675 (w831599 (w886509 ∅) (0 ⊞₂ θ • w036615.v480196 w.A.tow058570 (w036615.v114596 ∅)))
      ≤ w225675 (0 ⊞₂ θ • w036615.v480196 w.A.tow058570 (w036615.v114596 (∅ : Finset v642603))) := Lift.w775217 _ _
    _ ≤ w225675 (0 : w.A.M.F) + w225675 (θ • w036615.v480196 w.A.tow058570 (w036615.v114596 (∅ : Finset v642603))) :=
        w357961.w080701.v887503.w342624 _ _
    _ = 0 := by rw [w986523, w889675, hB', hneg]; simp

private lemma w936948 (θ : ℝ≥0) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) {u : w.A.M.F} (hu : v050344 Z u) :
    w225675 (v036057 w.A.tow058570 θ u) ≤ w225675 u := by
  have h1 := w538842 (W := w.A.tow058570) (hu.w982659 w512847) ((w360199 (w := w) Z).w982659 w512847) θ
  have h2 := dist_triangle (v036057 w.A.tow058570 θ u) (v036057 w.A.tow058570 θ 0) 0
  rw [w085864, w085864]
  rw [← w085864 (v036057 w.A.tow058570 θ 0), w784581] at h2
  rw [← w085864 u] at h1 ⊢
  linarith

private lemma w012348 (R : ℝ) (hR : 0 ≤ R) : w032032 (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [w560912.w767154, show -R ≤ 0 by linarith]
  · intro a ha
    simp [w560912.w767154, show ¬ a ≤ 0 by intro h; linarith]

private lemma w329723 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma w487581 {σ : Type} (s : Finset σ) : w381257 s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold w381257
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, w305512]

private lemma w870740 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    w225675 (w381257 s u) ≤ ∑ i ∈ s, w225675 (u i) := by
  have h := w121177 s u (fun _ => (0 : w.A.M.F))
  rw [w487581] at h
  rw [w085864]
  simpa [← w085864] using h

private lemma w728592 {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : v617641 → w889322 w Γ)
    {F : ℝ} (hz : ∀ v (X : w131897 → Γ), w369767 X → w225675 ((z v).Y X) ≤ F) (X : w131897 → Γ) (hX : w369767 X) :
    w225675 ((w966174 ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : v477383.w623087 (v477383.w482450 w999859 (1, 0) ϖ R fun i => w889322.smul (w364621 (w071925 i)) (z (w071925 i)))
      (v477383.w482450 w999859 (1, 0) ϖ R fun _ => v477383.v665726) (4 * F + 2 / ϖ) := by
    refine v477383.w623087.w482450 w999859 w329723 (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (w364621 (w071925 i) • (z (w071925 i)).Y Y) 0 ≤ 4 * F
    rw [← w085864, w889675]
    have hc : (w364621 (w071925 i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [w364621, w071925] <;> norm_num
    have hF := hz (w071925 i) Y hY
    have h0 := w603083 ((z (w071925 i)).Y Y)
    nlinarith [NNReal.coe_nonneg (w364621 (w071925 i))]
  have h2 : v477383.w623087 (v477383.w482450 w999859 (1, 0) ϖ R fun _ => (v477383.v665726 : w889322 w Γ)) v477383.v665726
      (2 * 0 + 22 / ϖ) := by
    refine v477383.w914079 w999859 w329723 (by norm_num) hϖ v477383.v665726 (fun Y hY => ?_)
    exact ⟨0, w012348 _ (by positivity), by simp [v477383.v665726]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show w225675 ((3 : ℝ≥0) • (v477383.w482450 w999859 (1, 0) ϖ R _).Y X) ≤ _
  rw [w889675, w085864]
  have w694113 := dist_triangle ((v477383.w482450 w999859 (1, 0) ϖ R fun i => w889322.smul (w364621 (w071925 i)) (z (w071925 i))).Y X)
    ((v477383.w482450 w999859 (1, 0) ϖ R fun _ => (v477383.v665726 : w889322 w Γ)).Y X) 0
  have : (v477383.v665726 : w889322 w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

private lemma w200872 {Γ Δ : Type} {X : w131897 → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

private lemma w730528 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : w131897 → Γ) (hX : w369767 X) :
    w225675 ((v211162 (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show w225675 (w381257 (Finset.range m) fun i => w851296 w.A.tow058570 fun o => w694338 v i (T (X o))) ≤ _
  refine (w870740 _ _).trans ?_
  have hi : ∀ i, w225675 (w851296 w.A.tow058570 fun o => w694338 v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := w200872 hX.1 (fun x => w694338 v i (T x))
    rw [← Real.sqrt_sq (w603083 _), w761826 hl]
    apply Real.sqrt_le_sqrt
    rw [← w369767.H hX]
    exact w899499 hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, w225675 (w851296 w.A.tow058570 fun o => w694338 v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

private lemma w112297 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) (hinj : Function.Injective (w877402 𝓔 N))
    {w223642 : ℝ} (w279686 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (h0 : 0 ≤ w223642) :
    (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (2 * w223642 + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊w223642⌋ with hM
  have hmem : ∀ x α, w877402 𝓔 N x α ∈ Finset.Icc (-M) M := by
    intro x α
    have h := abs_le.mp (w279686 x α)
    rw [Finset.mem_Icc]
    constructor
    · have : -(w877402 𝓔 N x α) ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr h.2
  let f : w799124 𝓔 N → (w536022 κ m → ↥(Finset.Icc (-M) M)) := fun x α => ⟨w877402 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrFun hxy α
    simpa [f] using congrArg Subtype.val this
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have w646646 : 0 ≤ M := Int.floor_nonneg.mpr h0
  have w126389 : (M : ℝ) ≤ w223642 := Int.floor_le w223642
  have hcard : Fintype.card (w536022 κ m) = κ * (m + 1) := by simp [w536022]
  rw [hcard] at hc
  calc (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (((M + 1 - -M).toNat ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ (κ * (m + 1)) := by
        push_cast
        congr 1
        have : (M + 1 - -M).toNat = ((2 * M + 1 : ℤ)).toNat := by ring_nf
        rw [this]
        have h2 : (0 : ℤ) ≤ 2 * M + 1 := by omega
        rw [show (((2 * M + 1).toNat : ℕ) : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h2]
        push_cast
        ring
    _ ≤ (2 * w223642 + 1) ^ (κ * (m + 1)) := by
        have w839736 : (0 : ℝ) ≤ M := by exact_mod_cast w646646
        apply pow_le_pow_left₀ (by push_cast; linarith)
        push_cast; linarith

end Helpers

theorem w842074 : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      0 ≤ v477383.w117493 (w204465 (w := w) 𝓔 N ϖ R) ∧ v477383.w117493 (w204465 (w := w) 𝓔 N ϖ R) * w648824.v670591 sc 6 ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w463900 R hR1 w043364
  by_cases hX : ∃ X : w131897 → w799124 𝓔 N, w369767 X
  · obtain ⟨X, w815779⟩ := hX
    rw [v477383.w865476 _ X w815779]
    refine ⟨w603083 _, ?_⟩
    have hT := sc.w487912
    have hΘ := hS.w076532
    have hβ : (100 : ℝ) ≤ g.β := by
      have hw := hE.w654594.2.2.2.1
      have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have w054907 : (40 : ℝ) ≤ ϖ := by
      rw [hS.w631386]
      have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.w890138; positivity)
      nlinarith
    have w041374 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
    have w169478 : 1 ≤ κ := by
      rw [hS.w219194]
      exact Nat.one_le_iff_ne_zero.mpr (by
        have := hS.ε_pos
        exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have w221876 : 0 ≤ w223642 :=
      le_trans (abs_nonneg _) (w279686 (X (Classical.arbitrary w131897)) (⟨0, w169478⟩, 0))
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
    have hκ : (κ : ℝ) ≤ Θ := hS.w823281
    have w203211 : Real.log (2 * w223642 + 1) ≤ 2 * Θ ^ 2 := by
      rcases le_or_gt w223642 1 with h1 | h1
      · have : Real.log (2 * w223642 + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
        have h3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
      · have h3 : Real.log (2 * w223642 + 1) ≤ Real.log 3 + Real.log w223642 := by
          rw [← Real.log_mul (by norm_num) (by linarith)]
          exact Real.log_le_log (by linarith) (by linarith)
        have h4 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
    have w773853 : (0 : ℝ) < Fintype.card (w799124 𝓔 N) := by
      have : Nonempty (w799124 𝓔 N) := ⟨X (Classical.arbitrary w131897)⟩
      exact_mod_cast Fintype.card_pos
    have hL : Real.log (Fintype.card (w799124 𝓔 N)) ≤ 4 * Θ ^ 4 := by
      have hc := w112297 𝓔 hinj w279686 w221876
      have h1 : Real.log (Fintype.card (w799124 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * w223642 + 1) := by
        rw [← Real.log_pow]
        exact Real.log_le_log w773853 hc
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        nlinarith
      have h3 : 0 ≤ Real.log (2 * w223642 + 1) := Real.log_nonneg (by linarith)
      calc Real.log (Fintype.card (w799124 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * w223642 + 1) := h1
        _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 w203211 h3 (by positivity)
        _ = 4 * Θ ^ 4 := by ring
    have hsq : √(Real.log (Fintype.card (w799124 𝓔 N))) ≤ 2 * Θ ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hF : ∀ v (Y : w131897 → w799124 𝓔 N), w369767 Y → w225675 ((v211162 (w := w) m v (w877402 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
      intro v Y hY
      refine (w730528 v (w877402 𝓔 N) Y hY).trans ?_
      calc (m : ℝ) * √(Real.log (Fintype.card (w799124 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
            mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 2 * Θ ^ 3 := by ring
    have hH := w728592 w041374 R (fun v => v211162 (w := w) m v (w877402 𝓔 N)) hF X w815779
    have w469651 : w225675 ((w204465 (w := w) 𝓔 N ϖ R).Y X) ≤ w225675 ((w954675 (w := w) 𝓔 N ϖ R).Y X) :=
      w936948 _ w815779.1 ((w954675 (w := w) 𝓔 N ϖ R).fix X w815779)
    have hb : w225675 ((w204465 (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
      have w777271 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
        rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
        linarith
      have : w225675 ((w954675 (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
      have w134156 : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
      have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
      have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
      linarith
    have w462571 := hS.w241964
    have w404670 : 0 < sc.T := by linarith
    have w423507 : 0 ≤ Θ := by linarith
    have w036682 : Θ ^ 4 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
      have h1 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) :=
        Real.rpow_le_rpow (by positivity) w462571 (by positivity)
      have h2 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) = Θ ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul w423507,
          show ((2916 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 6 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2] at h1
      exact h1
    have w032394 : w648824.v670591 sc 6 = (sc.T ^ ((1 / 3 : ℝ) ^ 6))⁻¹ := by
      unfold w648824.v670591
      rw [Real.rpow_neg w404670.le]
    have w801486 : 0 ≤ w648824.v670591 sc 6 := by
      unfold w648824.v670591
      positivity
    calc w225675 ((w204465 (w := w) 𝓔 N ϖ R).Y X) * w648824.v670591 sc 6 ≤ Θ ^ 4 * w648824.v670591 sc 6 :=
          mul_le_mul_of_nonneg_right hb w801486
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) * w648824.v670591 sc 6 := mul_le_mul_of_nonneg_right w036682 w801486
      _ = 1 := by rw [w032394, mul_inv_cancel₀ (by positivity)]
  · simp [v477383.w117493, hX]

end w920300.Filter
