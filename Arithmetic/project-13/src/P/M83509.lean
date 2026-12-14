module

public import P.M59760
public import P.M00506
import P.M20026

@[expose] public section

open Finset

namespace w357961.OrderDual

open w552359 (Cone w662671 w482155 v100803 w467740 w222460)

theorem w993500 {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)} (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  have nn : ∀ m W, 0 ≤ p m W := fun m W => (hC.w236842 _ (hp m) W).1
  obtain ⟨f, hf, f1, hR⟩ := hC.v054060 {r | ∃ W, r = (l, T * W, 1, S * W)} (fun r => l * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [nn 0 1]
    refine ⟨_, hC.v078602 p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have w015207 := sum_le_sum fun m (_ : m ∈ range N) => step m W
    have w749115 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have w623877 := mul_le_mul_of_nonneg_left w749115 (mul_nonneg hl (nn 0 (T * W)))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [nn N (S * W)]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {O : w724855}

noncomputable def ν (O : w724855) (B : (∀ v, Y v) → ℚ) (U : w662671 ℚ V) : ℝ :=
  (sInf {J : ℕ | w451035 O U.f (w595371 (w472680 (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem w458584 {U : w662671 ℚ V} {J : ℕ} (h : w451035 O U.f (w595371 (w472680 (A := Fin J) univ) B)) : ν O B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)

theorem w679813 (hB : Integral B) (h0 : B ≠ 0) (U : w662671 ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ w451035 O U.f (w595371 (w472680 (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | w451035 O U.f (w595371 (w472680 (A := Fin J) univ) B)})
    ⟨_, w451035.w725465 ((w376850 _).w595371 hB) (v651840.w310941.card U.f h0)⟩⟩

theorem w028164 (hB : Integral B) (h0 : B ≠ 0) : v100803 (ν O B) where
  mono S U h := by
    obtain ⟨J, e, hU⟩ := w679813 (O := O) hB h0 U
    exact e ▸ w458584 (hU.w448415 ((w376850 _).w595371 hB) h)
  add A _ F G := by
    obtain ⟨J, e, hF⟩ := w679813 (O := O) hB h0 (w482155 F)
    obtain ⟨J', e', hG⟩ := w679813 (O := O) hB h0 (w482155 G)
    rw [e, e', ← Nat.cast_add]
    exact w458584 (w260364 hB h0 hF hG)
  zero A _ := le_antisymm
    ((w458584 (J := 0) (w451035.w725465 ((w376850 _).w595371 hB) (w206111 _).v163401)).trans_eq Nat.cast_zero)
    (Nat.cast_nonneg _)

theorem w975760 {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : w451035 O S T) (h' : w451035 O (w595371 T U) B) : w451035 O (w595371 S U) B := by
  obtain ⟨q, hq, hU⟩ := w078311 U
  have back := v949032.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (by positivity)] at back
  exact ((h.w595371 _ hU).trans hB (h'.w448415 hB ((v949032.v419109 T).w595371 (v949032.smul _ U)))).w448415 hB ((v949032.v419109 S).w595371 back)

def w751023 (O : w724855) (V : Type) [Fintype V] [DecidableEq V] : Set (ℝ × w662671 ℚ V × ℝ × w662671 ℚ V) :=
  {r | ∃ S T : w662671 ℚ V, w451035 O S.f T.f ∧ r = (1, S, 1, T)}

theorem w030424 (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ w751023 O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, e, hU⟩ := w679813 (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, e]
  exact w458584 (w975760 ((w376850 _).w595371 hB) h hU)

theorem w456914 {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (m : ℕ) (W : w662671 ℚ V) :
    ν O (w857491 (m + 1) T) (w482155 (w857491 (m + 1) S) * (w482155 T * W)) ≤ ν O (w857491 m T) (w482155 (w857491 m S) * (w482155 S * W)) := by
  obtain ⟨J, e, h⟩ := w679813 (O := O) (hT.w857491 m) (w825182 h0 m) (w482155 (w857491 m S) * (w482155 S * W))
  have hint := (w376850 (A := Fin J) univ).w595371 (hT.w857491 (m + 1))
  rw [e]
  refine w458584 (((h.w595371 T hT).w551437 hint ?_).w448415 hint ?_)
  · exact (w235153 ..).1.v163401.trans ((v949032.v419109 _).w595371
      (((v949032.v419109 _).w595371 (w880083 T).2.v163401).trans (w571527 T m 1).2.v163401))
  · refine v949032.sub' (S := w595371 (w857491 (m + 1) S) (w595371 T W.f)) (T := w595371 (w595371 (w857491 m S) (w595371 S W.f)) T)
      (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun x => ?_
    simp only [w595371, w857491, Fin.prod_univ_succ, Fin.tail]
    ring

theorem w818397 {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (h : ¬w451035 O S T) :
    ∃ φ : w662671 ℚ V → ℝ, w467740 φ ∧ φ (w482155 T) < φ (w482155 S) ∧ ∀ S' T' : w662671 ℚ V, w451035 O S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, w965006⟩ : ∃ η : ℝ, 0 < η ∧ ∀ m J : ℕ, 0 < m → (J : ℝ) ≤ Real.exp (η * m) →
      ¬w451035 O (w857491 m S) (w595371 (w472680 (A := Fin J) univ) (w857491 m T)) := by
    by_contra! hcon
    exact h (w451035.w467303 hT h0 hcon)
  have hl : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  have hG := fun m => w028164 (O := O) (hT.w857491 m) (w825182 h0 m)
  have hC := (w222460 (K := ℚ) (V := V)).v036057 (w751023 O V)
  obtain ⟨f, hf, f1, hR⟩ := w993500 hC (w482155 S) (w482155 T) (Real.exp_pos η).le
    (fun m => (Real.exp η ^ m)⁻¹ • fun W => ν O (w857491 m T) (w482155 (w857491 m S) * W))
    (fun m => hC.smul _ (hC.tr _ ⟨hG m, w030424 (hT.w857491 m) (w825182 h0 m)⟩ _) _ (by positivity))
    (fun m => by
      obtain ⟨J, e, w513829⟩ := w679813 (O := O) (hT.w857491 (m + 1)) (w825182 h0 _) (w482155 (w857491 (m + 1) S))
      rw [Pi.smul_apply, smul_eq_mul, w222460.one _ (hG _), e, le_inv_mul_iff₀ (by positivity), mul_one,
        ← Real.exp_nat_mul, mul_comm]
      exact le_of_not_ge fun hc => w965006 _ J m.succ_pos hc w513829)
    fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show Real.exp η * (Real.exp η ^ (m + 1))⁻¹ = (Real.exp η ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (w456914 S hT h0 m W) (by positivity)
  obtain ⟨φ, hφ, H⟩ := v100803.v657442 hf.1 f1 (insert (Real.exp η, w482155 T, 1, w482155 S) (w751023 O V)) (by
    rintro r (rfl | hr) W
    exacts [by simpa using hR W, hf.2 r hr W])
  refine ⟨φ, hφ, ?_, fun S' T' h' => by simpa using H _ (.inr ⟨S', T', h', rfl⟩)⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h1 := hφ.v207317 T t ht
  have h2 : Real.exp η * φ (w482155 T) ≤ 1 * φ (w482155 S) := H _ (.inl rfl)
  nlinarith

theorem w957943 {φ : w662671 ℚ V → ℝ} (hφ : w467740 φ) (w245098 : ∀ S T : w662671 ℚ V, w451035 O S.f T.f → φ S ≤ φ T) :
    ∃ F : v412880 V, F.v974137 O ∧ ∀ x : w048932 V, F.val x = Real.log (φ (w482155 (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := v412880.w121296 hφ
  refine ⟨F, fun {V'} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [F.w995867 S y fun v => isEmptyElim v, F.w995867 T y fun v => isEmptyElim v]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (w081962 hS y)
  rw [hF, hF]
  exact Real.log_le_log (one_pos.trans_le (hφ.v207317 _ t ht)) (w245098 _ _ (h.push y))

theorem w475622 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.v974137 O → F.val (w156992 S id) ≤ F.val (w156992 T id)) : w451035 O S T := by
  by_contra hcon
  have w918091 := w081962 h0 (id : V → V)
  obtain ⟨φ, hφ, hlt, w245098⟩ := w818397 (O := O) (S := push id S) (hT.push id) w918091 fun H =>
    hcon ((H.w551437 hT (v651840.w711265 T)).w448415 hT (v651840.w094951 S))
  obtain ⟨F, hF, w107972⟩ := w957943 hφ w245098
  obtain ⟨t, ht⟩ := Function.ne_iff.1 w918091
  have hle := h F hF
  rw [w107972, w107972] at hle
  exact absurd hle (not_le.2 (Real.log_lt_log (one_pos.trans_le (hφ.v207317 _ t ht)) hlt))

end w357961.OrderDual
