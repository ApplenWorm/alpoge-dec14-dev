module
public import P.M50351
public import P.M49789

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492
open w357961.w080701.w063112

section w633124
variable {N : ℕ} {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {Y : w131897 → Γ} {w847231 : w131897 → Fin N → Γ}

omit [AddCommGroup Γ] in
theorem w907959 {T : w131897 → Fin N → Γ} (hT : w369767 T) (k : Fin N) :
    Indep (fun ω => T ω k) (fun ω (j : {j : Fin N // j ≠ k}) => T ω j) :=
  ((w250976 (E := fun ω => T ω k) (E' := fun ω (j : {j : Fin N // j ≠ k}) => T ω j)).1
    (w523873 hT (Equiv.piSplitAt k fun _ => Γ))).2.2

theorem w164799 (hYW : w369767 (v908891 Y w847231)) :
    w369767 (fun ω j => Y ω + w847231 ω j) ∧ Indep (fun ω j => Y ω + w847231 ω j) Y := by
  obtain ⟨-, hW, hi⟩ := w250976.1 hYW
  exact Indep.w381272 hW hi.symm fun y => Equiv.addLeft fun _ => y

theorem w746842 (hYW : w369767 (v908891 Y w847231)) (k : Fin N) :
    w369767 (fun ω => Y ω + w847231 ω k) ∧ Indep (fun ω => Y ω + w847231 ω k) w847231 := by
  obtain ⟨hY, -, hi⟩ := w250976.1 hYW
  exact Indep.w381272 hY hi fun w => Equiv.addRight (w k)

end w633124

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (η : w250134 p W.M) (s : OnePoint (w702044 p))

theorem w866721 {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : w131897 → Γ'} {Y : w131897 → Γ}
    {w847231 : w131897 → Fin N → Γ} (hYW : w369767 (v908891 Y w847231)) (w467514 : Indep L (v908891 Y w847231)) {z : W.M.F} (hz : w521195 z)
    (w811480 : v050344 L z) {e : (w131897 → Γ) → W.M.F} (he : w762319 e) (c : ℝ≥0) (σ : Fin N → w328301)
    (w519287 : ∀ j, w205776 (σ j) L = L) (w943716 : ∀ j, w205776 (σ j) Y = fun ω => Y ω + w847231 ω j)
    (w079547 : ∀ j s', σ j • η.v892529 s' = η.v892529 s') :
    w628217.v748064 s (z ⊞₂ e Y) η - c * w530770 (w851296 W Y) (e Y) - w225675 (e Y) * dist η (w628217.w220534 _ (c • w851296 W w847231)) / √(N : ℝ) ≤
      w628217.v748064 s z η := by
  classical
  obtain ⟨hY, hW, w376341⟩ := w250976.1 hYW
  have w286708 : Loc Y := hY.1
  have w057788 : Loc w847231 := hW.1
  have hT : w369767 (fun ω j => Y ω + w847231 ω j) := (w164799 hYW).1
  have w746278 : ∀ k : Fin N, Indep (fun ω => Y ω + w847231 ω k) Y := fun k =>
    (w164799 hYW).2.mono (fun ω ω' h => congrFun h k) (w656511 Y)
  have w758905 : ∀ k : Fin N, Indep (fun ω => Y ω + w847231 ω k) w847231 := fun k => (w746842 hYW k).2
  have hU : ∀ k (h : k < N), Indep (fun ω => Y ω + w847231 ω ⟨k, h⟩)
      (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + w847231 ω j.1) := fun k h =>
    (w907959 hT ⟨k, h⟩).mono (w656511 _) fun ω ω' h' => funext fun j =>
      congrFun h' ⟨j.1, fun hj => by have hj2 := j.2; rw [hj] at hj2; exact lt_irrefl _ hj2⟩
  have w960916 : ∀ k : Fin N, w704569 (fun ω => Y ω + w847231 ω k) (v908891 Y w847231) := fun k ω ω' h => by
    have h1 : Y ω = Y ω' := congrArg Prod.fst h
    have h2 : w847231 ω = w847231 ω' := congrArg Prod.snd h
    show Y ω + w847231 ω k = Y ω' + w847231 ω' k
    rw [h1, h2]
  have w789497 : ∀ k, σ k • e Y = e (fun ω => Y ω + w847231 ω k) := fun k => by
    rw [he.eqv (σ k) Y hY, w943716 k]
  have w204314 : ∀ k, w521195 (σ k • e Y) := fun k => by
    rw [w789497 k]; exact he.w252960 _ (w746842 hYW k).1
  have w657083 : ∀ k, v050344 (fun ω => Y ω + w847231 ω k) (σ k • e Y) := fun k => by
    have h := (he.eqv.v062926 hY).smul (σ k)
    rwa [w943716 k] at h
  have w611216 : ∀ k, w225675 (σ k • e Y) = w225675 (e Y) := fun k => by
    have h := w446982 (σ k) (e Y) (e Y)
    rw [w903466.w206583, w903466.w206583] at h
    exact (pow_left_inj₀ (w903466.w603083 _) (w903466.w603083 _) two_ne_zero).1 h
  have w097929 : ∀ k, w530770 (w851296 W (v908891 Y w847231)) (σ k • e Y) = w530770 (w851296 W Y) (e Y) := fun k => by
    have hc : w851296 W (v908891 Y w847231) = w851296 W (v908891 (fun ω => Y ω + w847231 ω k) w847231) := by
      refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · have h1 : Y ω + w847231 ω k = Y ω' + w847231 ω' k := congrArg Prod.fst h
        have h2 : w847231 ω = w847231 ω' := congrArg Prod.snd h
        rw [h2] at h1
        exact Prod.ext (add_right_cancel h1) h2
      · have h1 : Y ω = Y ω' := congrArg Prod.fst h
        have h2 : w847231 ω = w847231 ω' := congrArg Prod.snd h
        exact Prod.ext (show Y ω + w847231 ω k = Y ω' + w847231 ω' k by rw [h1, h2]) h2
    rw [hc, w903466.w044525, (w075432 (W := W) (w758905 k) (w657083 k)).1, ← w943716 k, ← w700113 (σ k) w286708, w446982,
      w903466.w044525]
  have w625469 : ∀ (a : ℝ≥0) {y : W.M.F}, w521195 y → w521195 (a • y) := fun a y hy q hq => by
    rw [w903466.w126598]; exact mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg (hy q hq)
  have w459418 : w521195 (0 : W.M.F) := fun q _ => by rw [w903466.w468558]
  have w903479 : ∀ {Δ : Type} (Z : w131897 → Δ), v050344 Z (0 : W.M.F) := fun Z g _ => w834850 g
  obtain ⟨e', w681963⟩ : ∃ f : ℕ → W.M.F, ∀ k (h : k < N), f k = σ ⟨k, h⟩ • e Y :=
    ⟨fun k => if h : k < N then σ ⟨k, h⟩ • e Y else 0, fun k h => by simp [h]⟩
  have key : ∀ k, k ≤ N →
      v050344 (v908891 Y w847231) (w903466.w502595 e' k) ∧
      v050344 (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + w847231 ω j.1) (w903466.w502595 e' k) ∧
      w225675 (w903466.w502595 e' k) ^ 2 = k * w225675 (e Y) ^ 2 ∧
      w530770 (w851296 W (v908891 Y w847231)) (w903466.w502595 e' k) = k * w530770 (w851296 W Y) (e Y) ∧
      w903466.w502595 (fun i => z ⊞₂ e' i) k = (k : ℝ≥0) • z ⊞₂ w903466.w502595 e' k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [w903466.w502595, Nat.cast_zero, zero_mul, w903466.w986523, w903466.w087532, w903466.v720974,
        w903466.w360789]
      exact ⟨w903479 _, w903479 _, by norm_num, trivial, trivial⟩
    | succ k ih =>
      intro hk
      have h : k < N := hk
      obtain ⟨w674330, w399631, w514551, w532452, w760360⟩ := ih h.le
      have w789554 : e' k = σ ⟨k, h⟩ • e Y := w681963 k h
      have w326415 : v050344 (v908891 Y w847231) (e' k) := w789554 ▸ (w657083 _).mono (w960916 _)
      show v050344 (v908891 Y w847231) (w903466.w502595 e' k ⊞₂ e' k) ∧
        v050344 (fun ω (j : {j : Fin N // (j : ℕ) < k + 1}) => Y ω + w847231 ω j.1) (w903466.w502595 e' k ⊞₂ e' k) ∧
        w225675 (w903466.w502595 e' k ⊞₂ e' k) ^ 2 = ((k + 1 : ℕ) : ℝ) * w225675 (e Y) ^ 2 ∧
        w530770 (w851296 W (v908891 Y w847231)) (w903466.w502595 e' k ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ) * w530770 (w851296 W Y) (e Y) ∧
        w903466.w502595 (fun i => z ⊞₂ e' i) k ⊞₂ (z ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ≥0) • z ⊞₂ (w903466.w502595 e' k ⊞₂ e' k)
      refine ⟨(w140289 _).1.box _ w674330 _ w326415, ?_, ?_, ?_, ?_⟩
      · refine (w140289 _).1.box _ (w399631.mono fun ω ω' h' => funext fun j => ?_) _ ?_
        · exact congrFun h' ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        · rw [w789554]
          exact (w657083 _).mono fun ω ω' h' => congrFun h' ⟨⟨k, h⟩, Nat.lt_succ_self k⟩
      · have h0 : w530770 (w903466.w502595 e' k) (e' k) = 0 := by
          rw [w903466.w044525, w789554]
          exact w145035 (hU k h) (w204314 _) (w657083 _) w399631
        rw [w903466.w909958, w514551, h0, w789554, w611216]
        push_cast; ring
      · rw [w326123 (W := W) hYW w674330 w326415, w532452, w789554, w097929]
        push_cast; ring
      · have hb := w903466.w224828 (k : ℝ≥0) 1 z
        rw [one_smul] at hb
        have hN2 : w521195 ((k : ℝ≥0) • z ⊞₂ z) := by rw [hb]; exact w625469 _ hz
        have hp := (w986775 w467514 (w625469 k hz) hz hN2 ((w140289 L).1.smul _ _ w811480) w811480 w674330 w326415).2.2
        rw [w760360, hp, hb]
        push_cast; rfl
  obtain ⟨w430589, -, hSn, w898539, hbx⟩ := key N le_rfl
  have w595136 : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have w271105 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hm : w901257 (fun k => z ⊞₂ e' k) (N - 1) = z ⊞₂ (N : ℝ≥0)⁻¹ • w903466.w502595 e' N := by
    rw [w903466.w629692, show ((N - 1 : ℕ) : ℝ≥0) + 1 = N by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN],
      Nat.sub_add_cancel hN, hbx, w903466.w658576, smul_smul, inv_mul_cancel₀ w595136, one_smul]
  have hcon : w628217.v748064 s (z ⊞₂ e Y) η ≤ w628217.v748064 s (z ⊞₂ (N : ℝ≥0)⁻¹ • w903466.w502595 e' N) η := by
    rw [← hm]
    have hK : w258758 {w : W.M.F | w628217.v748064 s (z ⊞₂ e Y) η ≤ w628217.v748064 s w η} := by
      intro a ha b hb t ht
      have ha' : w628217.v748064 s (z ⊞₂ e Y) η ≤ w628217.v748064 s a η := ha
      have hb' : w628217.v748064 s (z ⊞₂ e Y) η ≤ w628217.v748064 s b η := hb
      show w628217.v748064 s (z ⊞₂ e Y) η ≤ w628217.v748064 s (w281695 a b t) η
      refine le_trans ?_ (w628217.w508263 η s a b t ht)
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha'), mul_nonneg ht.1 (sub_nonneg.2 hb')]
    refine w134811 hK (N - 1) fun i hi => ?_
    have hi' : i < N := by omega
    show w628217.v748064 s (z ⊞₂ e Y) η ≤ w628217.v748064 s (z ⊞₂ e' i) η
    have hx : z ⊞₂ e' i = σ ⟨i, hi'⟩ • (z ⊞₂ e Y) := by rw [w497732, w811480 _ (w519287 _), w681963 i hi']
    rw [hx, w471773 η s (w079547 _)]
  have w391833 : v050344 (v908891 Y w847231) ((N : ℝ≥0)⁻¹ • w903466.w502595 e' N) := (w140289 _).1.smul _ _ w430589
  have w102697 : v050344 (v908891 Y w847231) (w851296 W w847231) := (w866599 w057788).mono (w240671 Y w847231)
  have hdist : dist (z ⊞₂ (N : ℝ≥0)⁻¹ • w903466.w502595 e' N) z = w225675 (e Y) / √(N : ℝ) := by
    have h1 := (w408906 w467514 hz w811480 w391833 (w903479 _)).1
    rw [w903466.w360789] at h1
    rw [h1]
    show w225675 ((N : ℝ≥0)⁻¹ • w903466.w502595 e' N) = _
    have hs : w225675 (w903466.w502595 e' N) = √(N : ℝ) * w225675 (e Y) := by
      rw [← Real.sqrt_sq (w903466.w603083 (w903466.w502595 e' N)), hSn, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (w903466.w603083 _)]
    have w227885 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hr0 : √(N : ℝ) ≠ 0 := fun h0 => w271105 (by rw [← w227885, h0, zero_mul])
    rw [w903466.w889675, hs, NNReal.coe_inv, NNReal.coe_natCast]
    generalize √(N : ℝ) = r at w227885 hr0 ⊢
    rw [← w227885]
    field_simp
  have w547309 : w530770 z (w851296 W w847231) = 0 := w145035 w467514 hz w811480 w102697
  have w387464 : w530770 (z ⊞₂ (N : ℝ≥0)⁻¹ • w903466.w502595 e' N) (w851296 W w847231) = w530770 ((N : ℝ≥0)⁻¹ • w903466.w502595 e' N) (w851296 W w847231) := by
    have hp := (w986775 w467514 hz w459418 (by rwa [w903466.w360789]) w811480 (w903479 _) w391833 w102697).2.1
    rwa [w903466.w305512, w903466.w087532, zero_add] at hp
  have w493323 : 0 ≤ w530770 (w851296 W Y) (w903466.w502595 e' N) := by
    refine le_trans (le_of_eq ?_) (w903466.w172238 (w851296 W Y) e' N)
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    have hi' := Finset.mem_range.1 hi
    rw [w681963 i hi', w903466.w044525]
    exact w145035 (w746278 _) (w204314 _) (w657083 _) (w866599 w286708)
  have w850081 : w530770 ((N : ℝ≥0)⁻¹ • w903466.w502595 e' N) (w851296 W w847231) ≤ w530770 (w851296 W Y) (e Y) := by
    have hb := w903466.w828581 ((N : ℝ≥0)⁻¹ • w903466.w502595 e' N) (w851296 W Y) (w851296 W w847231)
    rw [← (w878789 (W := W) w376341).1, w903466.w044525 _ (w851296 W (v908891 Y w847231)), w903466.w044525 _ (w851296 W Y),
      w903466.w659468, w903466.w659468, w898539, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_cancel_left₀ w271105] at hb
    have : 0 ≤ (N : ℝ)⁻¹ * w530770 (w851296 W Y) (w903466.w502595 e' N) := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) w493323
    linarith
  have hq := w628217.w169465 η (w628217.w220534 _ (c • w851296 W w847231)) s (z ⊞₂ (N : ℝ≥0)⁻¹ • w903466.w502595 e' N) z
  rw [w628217.w075439, w628217.w075439, w903466.w659468, w903466.w659468, w387464, w547309, hdist] at hq
  have hc : (c : ℝ) * w530770 ((N : ℝ≥0)⁻¹ • w903466.w502595 e' N) (w851296 W w847231) ≤ c * w530770 (w851296 W Y) (e Y) :=
    mul_le_mul_of_nonneg_left w850081 c.coe_nonneg
  have hr : w225675 (e Y) / √(N : ℝ) * dist η (w628217.w220534 _ (c • w851296 W w847231)) =
      w225675 (e Y) * dist η (w628217.w220534 _ (c • w851296 W w847231)) / √(N : ℝ) := by ring
  linarith

end w883580.Cone
