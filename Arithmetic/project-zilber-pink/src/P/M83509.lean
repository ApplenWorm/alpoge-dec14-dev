module

public import P.M59760
public import P.M00506
import P.M20026

@[expose] public section


open Finset

namespace w357961.OrderDual

open w552359 (Cone w662671 w482155 v100803 w467740 w222460)

theorem w993500 {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)}
    (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  obtain ⟨f, hf, f1, hR⟩ := hC.v054060 (Set.range fun W => (l, T * W, 1, S * W))
    (fun r => r.1 * p 0 r.2.1) fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hpos : ∀ m U, 0 ≤ p m U := fun m U => (hC.w236842 _ (hp m) U).1
      have hf1 : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
        have := sum_le_sum fun i (_ : i ∈ range N) => h1 i
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
        rw [Finset.sum_apply, sum_range_succ']
        linarith [hpos 0 1]
      rw [div_lt_iff₀ hε] at hN
      have w316566 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by nlinarith
      refine ⟨_, hC.v078602 p hp _, by nlinarith, ?_⟩
      rintro _ ⟨W, rfl⟩
      have hs := sum_le_sum fun m (_ : m ∈ range (N + 1)) => step m W
      rw [← mul_sum, sum_range_succ] at hs
      simp only [Finset.sum_apply, sum_range_succ' _ N] at *
      nlinarith [mul_le_mul_of_nonneg_left w316566 (mul_nonneg hl (hpos 0 (T * W))),
        mul_nonneg hl (hpos (N + 1) (T * W))]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {O : w724855}

noncomputable def ν (O : w724855) (B : (∀ v, Y v) → ℚ) (U : w662671 ℚ V) : ℝ :=
  (sInf {J : ℕ | w451035 O U.f (w595371 (w472680 (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem w458584 {U : w662671 ℚ V} {J : ℕ} (h : w451035 O U.f (w595371 (w472680 (A := Fin J) univ) B)) :
    ν O B U ≤ J :=
  Nat.cast_le.mpr (Nat.sInf_le h)

theorem w679813 (hB : Integral B) (h0 : B ≠ 0) (U : w662671 ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ w451035 O U.f (w595371 (w472680 (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | w451035 O U.f (w595371 (w472680 (A := Fin J) univ) B)})
    ⟨_, w451035.w725465 ((w376850 _).w595371 hB) (v651840.w310941.card U.f h0)⟩⟩

theorem w028164 (hB : Integral B) (h0 : B ≠ 0) : v100803 (ν O B) where
  mono S T h := by
    obtain ⟨J, w513829, h'⟩ := w679813 (O := O) hB h0 T
    rw [w513829]
    exact w458584 (w451035.w448415 ((w376850 _).w595371 hB) h h')
  add X _ F G := by
    obtain ⟨J, w513829, h⟩ := w679813 (O := O) hB h0 (w482155 F)
    obtain ⟨J', hJ', h'⟩ := w679813 (O := O) hB h0 (w482155 G)
    have := w458584 (U := w482155 (F + G)) (w260364 hB h0 h h')
    push_cast at this
    linarith
  zero X _ := le_antisymm
    (by simpa using w458584 (U := w482155 0) (J := 0)
          (w451035.w725465 ((w376850 _).w595371 hB) (w206111 _).v163401))
    (by unfold ν; positivity)

theorem w975760 {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, X' v) → ℚ} {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : w451035 O S T)
    (h' : w451035 O (w595371 T U) B) : w451035 O (w595371 S U) B := by
  obtain ⟨q, hq, w908310⟩ := w078311 U
  have hU := v949032.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (Nat.cast_pos.mpr hq).ne'] at hU
  exact w451035.w448415 hB ((v949032.v419109 S).w595371 hU)
    ((h.w595371 _ w908310).trans hB (w451035.w448415 hB ((v949032.v419109 T).w595371 (v949032.smul _ U)) h'))

def w751023 (O : w724855) (V : Type) [Fintype V] [DecidableEq V] :
    Set (ℝ × w662671 ℚ V × ℝ × w662671 ℚ V) :=
  {r | ∃ S T : w662671 ℚ V, w451035 O S.f T.f ∧ r = (1, S, 1, T)}

theorem w030424 (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ w751023 O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, w513829, h'⟩ := w679813 (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, w513829]
  exact w458584 (U := S * U) (w975760 ((w376850 _).w595371 hB) h h')

theorem w456914 {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (m : ℕ) (W : w662671 ℚ V) :
    ν O (w857491 (m + 1) T) (w482155 (w857491 (m + 1) S) * (w482155 T * W)) ≤
      ν O (w857491 m T) (w482155 (w857491 m S) * (w482155 S * W)) := by
  obtain ⟨J, w513829, h⟩ := w679813 (O := O) (hT.w857491 m) (w825182 h0 m) (w482155 (w857491 m S) * (w482155 S * W))
  rw [w513829]
  refine w458584 (w451035.w448415 ((w376850 _).w595371 (hT.w857491 _))
    (v949032.sub' (S := w595371 (w857491 (m + 1) S) (w595371 T W.f)) (T := w595371 (w595371 (w857491 m S) (w595371 S W.f)) T)
      (fun v x => ((Fin.tail x.1, x.1 0, x.2.2), x.2.1)) fun x => ?_)
    (w451035.w551437 ((w376850 _).w595371 (hT.w857491 _)) (h.w595371 T hT)
      (v949032.sub' (fun v x => (x.1.1, Fin.cons x.2 x.1.2)) fun x => ?_)))
  · simp only [w595371, w857491, Fin.prod_univ_succ, Fin.tail]
    ring
  · dsimp [w595371, w857491]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

theorem w818397 {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : ¬w451035 O S T) :
    ∃ φ : w662671 ℚ V → ℝ, w467740 φ ∧ φ (w482155 T) < φ (w482155 S) ∧
      ∀ S' T' : w662671 ℚ V, w451035 O S'.f T'.f → φ S' ≤ φ T' := by
  have := mt (w451035.w467303 hT h0) h
  push_neg at this
  obtain ⟨η, hη, hno⟩ := this
  have hC := (w222460 (K := ℚ) (V := V)).v036057 (w751023 O V)
  have hν := fun m => And.intro (w028164 (O := O) (hT.w857491 m) (w825182 h0 m))
    (w030424 (O := O) (hT.w857491 m) (w825182 h0 m))
  obtain ⟨f, hf, f1, w424931⟩ := w993500 hC (w482155 S) (w482155 T) (Real.exp_pos η).le
    (fun m => Real.exp (-(η * m)) • fun W => ν O (w857491 m T) (w482155 (w857491 m S) * W))
    (fun m => hC.smul _ (hC.tr _ (hν m) _) _ (Real.exp_pos _).le) (fun m => by
      obtain ⟨J, w513829, w918564⟩ := w679813 (O := O) (hT.w857491 (m + 1)) (w825182 h0 (m + 1))
        (w482155 (w857491 (m + 1) S))
      have hlt := lt_of_not_ge fun hle => hno (m + 1) J m.succ_pos hle w918564
      simp only [Pi.smul_apply, smul_eq_mul, hC.one _ (hν (m + 1)), w513829, Real.exp_neg]
      rw [inv_mul_eq_div, one_le_div (Real.exp_pos _)]
      exact hlt.le) fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      rw [show η + -(η * ↑(m + 1)) = -(η * m) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left (w456914 S hT h0 m W) (Real.exp_pos _).le
  obtain ⟨φ, hφ, hR⟩ := v100803.v657442 hf.1 f1 (insert (Real.exp η, w482155 T, 1, w482155 S) (w751023 O V)) (by
    rintro r (rfl | hr) U
    · simpa using w424931 U
    · exact hf.2 r hr U)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h0
  have h1 := hR _ (Set.mem_insert _ _)
  have h2 := hφ.v207317 T t ht
  refine ⟨φ, hφ, ?_, fun S' T' h => by
    simpa using hR (1, S', 1, T') (Set.mem_insert_of_mem _ ⟨S', T', h, rfl⟩)⟩
  dsimp only at h1
  nlinarith [Real.add_one_lt_exp hη.ne']

theorem w957943 {φ : w662671 ℚ V → ℝ} (hφ : w467740 φ)
    (w245098 : ∀ S T : w662671 ℚ V, w451035 O S.f T.f → φ S ≤ φ T) :
    ∃ F : v412880 V, F.v974137 O ∧ ∀ x : w048932 V, F.val x = Real.log (φ (w482155 (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := v412880.w121296 hφ
  refine ⟨F, fun {W} X' Y' _ _ _ _ S T y _ _ hS0 _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty W with _ | _
  · exact (F.w995867 S y isEmptyElim).trans_le (F.w995867 T y isEmptyElim).ge
  rw [hF, hF]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (w081962 hS0 y)
  exact Real.log_le_log (by linarith [hφ.v207317 _ t ht]) (w245098 _ _ (h.push y))

theorem w475622 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.v974137 O → F.val (w156992 S id) ≤ F.val (w156992 T id)) : w451035 O S T := by
  by_contra hST
  obtain ⟨φ, hφ, hlt, w245098⟩ := w818397 (hT.push id) (w081962 h0 id) fun h' =>
    hST (w451035.w448415 hT (v651840.w094951 S) (w451035.w551437 hT h' (v651840.w711265 T)))
  obtain ⟨F, hF, w107972⟩ := w957943 hφ w245098
  have := h F hF
  rw [w107972, w107972] at this
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (w081962 h0 id)
  exact absurd this (not_le.mpr (Real.log_lt_log (by linarith [hφ.v207317 _ t ht]) hlt))

end w357961.OrderDual
