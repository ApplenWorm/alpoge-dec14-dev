module
public import P.M67128
public import P.M51302
import P.M20194
import P.M12300
import P.M64423
import P.M49581
import P.M07785
import P.M54562
import P.M03228
import P.M94734
import P.M88122

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {A : v746865} {d : v622112 A}

open Classical in
theorem w841915 (hA : d.w339979 2000) (ω : v052466) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, v232916 (w858857 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0)
    (w691000 : 1 ≤ Hn) (w463900 : Real.log Hn ≤ S) (w774704 : ht p ≤ Real.log Hn) {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, IsRat d (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.w953472 δ fun P => ∀ nd : Fin k → OnePoint (w637941 P), Function.Injective nd →
        (∀ v, w377981 (w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ s : OnePoint (w637941 P), s ∉ Set.range nd →
        (w904492.v749107 s).1 * (p.2 : w637941 P) = (w904492.v749107 s).2 * (p.1 : w637941 P) → ∀ z : OnePoint (w637941 P) → (A.res P).M.F,
          dist (A.w420401 P w) (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.w420401 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).v463997| := by
  classical
  have w749115 : v296260 (A.M.Sub Unit) = 1 := w280452 A
  obtain ⟨u₀, u₁, huv⟩ := id hp
  have w859421 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set R' : ℕ := ⌈R⌉₊ + 2 with hR'
  have w937202 : (k : ℝ) * R' ≤ k * (R + 3) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have w221876 : 0 ≤ R := (hy ⟨0, hk⟩).range.v827238 w749115
      have h1 : (R' : ℝ) ≤ R + 3 := by
        have := Nat.ceil_lt_add_one w221876
        rw [hR']; push_cast; linarith
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have w764905 : ∀ v, ∃ w : A.M.F, A.w152852 w ∧ w322661 w 1 (R' : ℝ) ∧ d.D w ≤ B v ∧ dist w (y v) ≤ 2 ∧
      |w.v463997| ≤ 2 := by
    intro v
    obtain ⟨w, h1, h2, h3, h4, h5⟩ := IsRat.v189190 hA (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨w, h1, h2, h3, by linarith, by linarith⟩
  choose w454046 w795877 w447090 w669210 w004111 w875094 using w764905
  have hint : ∀ v, w904492.w327685 (w454046 v) R' := by
    intro v
    obtain ⟨hs, hr⟩ := w447090 v
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have w510722 : ∀ v, (w837720 ℚ (w858857 v)).det = 1 := by
    intro v
    have h1 := (Int.castRingHom ℚ).map_det (w858857 v)
    rw [RingHom.mapMatrix_apply, w557112 v] at h1
    simpa [w837720] using h1.symm
  obtain ⟨E, w081051, w607824, w271495, w120792, w109029⟩ : ∃ E : v746865.w494126 A k, (∀ v, E.z v = w454046 v) ∧ E.w858857 = w858857 ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = w837720 ℚ (w858857 v) :=
    ⟨{ g := fun v => w837720 ℚ (w858857 v)
       det := fun v => by rw [w510722 v]; exact one_ne_zero
       w560302 := fun v w hvw h => hap hvw (by
         have h2 : ((w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 : ℤ) : ℚ) = 0 := by
           simp only [w837720, Matrix.map_apply] at h
           push_cast
           rw [h]; ring
         exact_mod_cast h2)
       z := w454046
       R := fun _ => R'
       int := hint
       w858857 := w858857
       cast := fun _ => rfl
       one := w557112
       fin := w795877
       H := Hn
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have w626213 : E.w932892 (v385319 p) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [v385319, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases w859421 ℚ with h | h
      · exact h h0.1
      · exact h h0.2
    · intro h0
      apply hoff v
      have h2 : ((w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 : ℤ) : ℚ) = 0 := by
        push_cast
        simpa [w904492.v999155.v957874, w109029, w837720, v385319] using h0
      exact_mod_cast h2
  set F := E.v892529 (v385319 p) with hF
  have w549770 : A.w152852 F := v746865.w893040 E.tov999155 (fun v => by rw [show E.tov999155.z v = w454046 v from w081051 v]; exact w795877 v) (v385319 p)
  have w346488 : w032032 F E.w492462 := Lift.w165265 (w668174.w093978 E w626213)
  have w192890 : F.v463997 = ∑ v, (w454046 v).v463997 := by
    rw [hF, w668174.w818702 E w626213]; simp only [w081051]
  have w181890 : (E.w492462 : ℝ) = k * R' := by simp [w904492.v999155.w492462, w120792]
  have w359263 : |F.v463997| ≤ 2 * k := by
    rw [w192890]
    calc |∑ v, (w454046 v).v463997| ≤ ∑ v, |(w454046 v).v463997| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => w875094 v
      _ = 2 * k := by simp [mul_comm]
  have w184031 := hA.w688688 E p hp w626213
  have w634891 : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [w081051 v]; exact w669210 v
  have w835017 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have w158041 : (E.w492462 : ℝ) ≤ S := by rw [w181890]; linarith
  have hw := IsRat.w219048 hA w549770 w346488
  have w912414 : (0 : ℝ) ≤ k * (R + 3) ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Or.inr hk
    · exact Or.inl (by have := (hy ⟨0, hk⟩).range.v827238 w749115; positivity)
  have w556232 : (0 : ℝ) < Hn := by exact_mod_cast w691000
  have w124809 : (1 : ℝ) ≤ Hn := by exact_mod_cast w691000
  have w244452 : d.D F ≤ ∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : (E.w492462 : ℝ) = 0 := by rw [w181890]; simp
      simp only [h0] at w184031
      simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at w184031 ⊢
      linarith
    · have w221876 : 0 ≤ R := (hy ⟨0, hk⟩).range.v827238 w749115
      have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have w062886 : (2 : ℝ) ≤ R' := by rw [hR']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈R⌉₊]
      have w040538 : (2 : ℝ) ≤ E.w492462 := by rw [w181890]; nlinarith only [w578897, w062886]
      have w600184 : (3 : ℝ) ≤ k * (R + 3) := by nlinarith only [w578897, w221876]
      have w225068 : (E.w492462 : ℝ) ≤ k * (R + 3) := by rw [w181890]; exact w937202
      have w519035 : (1 : ℝ) ≤ 2 * Hn * (k * (R + 3)) := by
        calc (1 : ℝ) ≤ 2 * 1 * 3 := by norm_num
          _ ≤ 2 * Hn * (k * (R + 3)) := by gcongr
      have w262360 : 0 ≤ Real.log (2 * Hn * (k * (R + 3))) := Real.log_nonneg w519035
      have w675788 : Real.log Hn ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log w556232 (by nlinarith only [w124809, w600184])
      have w748094 : Real.log (2 * Hn * E.w492462) ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hsq : (E.w492462 : ℝ) ^ 2 ≤ (k * (R + 3)) ^ 2 := pow_le_pow_left₀ w835017 w225068 2
      have w857782 : (E.w492462 : ℝ) ^ 2 * ht p ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
        have w721156 : ht p ≤ Real.log (2 * Hn * (k * (R + 3))) := w774704.trans w675788
        calc (E.w492462 : ℝ) ^ 2 * ht p ≤ (E.w492462 : ℝ) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
              mul_le_mul_of_nonneg_left w721156 (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hsq w262360
      have h1x : (1 : ℝ) ≤ 2 * Hn * E.w492462 := by
        calc (1 : ℝ) ≤ 2 * 1 * 2 := by norm_num
          _ ≤ 2 * Hn * E.w492462 := by gcongr
      have w944431 : (E.w492462 : ℝ) ^ 2 * Real.log (2 * Hn * E.w492462) ≤
          (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
        mul_le_mul hsq w748094 (Real.log_nonneg h1x) (sq_nonneg _)
      have w072143 : 0 ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by positivity
      rw [w271495] at w184031
      linarith only [w184031, w634891, w857782, w944431, w072143]
  refine ⟨F.w219048, hw.mono (by rw [w181890]; linarith) w244452, ?_⟩
  obtain ⟨w336717, w182489, w385363, w602152⟩ := hA.goodReduction E
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.w492462 * (∑ v, d.D (E.z v) + 2000 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) with hX
  have w356625 : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have hS0 : 0 < S := by linarith
    have w463900 : Real.log (2 * E.H * E.w492462) ≤ 3 * S := by
      rcases eq_or_lt_of_le w835017 with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.w492462) = Real.log 2 + Real.log E.H + Real.log E.w492462 := by
          have w152520 : (0 : ℝ) < E.H := by rw [w271495]; exact w556232
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) w152520.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.w492462 ≤ E.w492462 - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := by rw [w271495]; exact w463900
        linarith
    have w823810 : 0 ≤ Real.log (2 * E.H * E.w492462) := by
      rcases eq_or_lt_of_le w835017 with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.w492462 := by
          have : 0 < E.w492462 := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := by rw [w271495]; exact w124809
        nlinarith
    have w660186 : ∑ v, d.D (E.z v) + 2000 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.w492462 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ w835017 w158041 2
      have h2 : (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 w463900 w823810 (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [w634891, hB, h2, h3]
    have w096747 : 0 ≤ S + 6000 * S ^ 3 := by positivity
    calc X = 2 * E.w492462 * (∑ v, d.D (E.z v) + 2000 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) := rfl
      _ ≤ 2 * E.w492462 * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left w660186 (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.w492462 * w336717 P / δ ^ 2
  have w029106 : ∀ P, 0 ≤ f P := fun P => by have := w182489 P; positivity
  have w654999 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.w492462 * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.w492462 / δ ^ 2 * ∑ P ∈ ω.S, w336717 P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.w492462 / δ ^ 2 * X := mul_le_mul_of_nonneg_left (w385363 ω.S) (by positivity)
      _ = 16 * E.w492462 * X / δ ^ 2 := by ring
  refine v052466.w953472.mono ω (v052466.w965994 ω f w029106 (K := 1) one_pos w654999)
    (w566799 hS hδ w835017 w158041 w356625 hΛ) ?_
  intro P _ hfP nd hinj hnd s hs w721173 z
  have w228461 : 4 * (E.w492462 : ℝ) * w336717 P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.w492462 : ℝ) * w336717 P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have w908846 : ∀ v, ((w858857 v 0 0 : ℤ) : w637941 P) ≠ 0 ∨ ((w858857 v 0 1 : ℤ) : w637941 P) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (fun x : ℤ => (x : w637941 P)) ((Matrix.det_fin_two (w858857 v)).symm.trans (w557112 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := w788650 (w859421 (w637941 P)) w721173
  have w613515 : ∀ v, w377981 (w858857 v) ((p.1 : w637941 P), (p.2 : w637941 P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, w917966 (w908846 v) (hnd v) ?_⟩
    rw [hcs]
    simp only [w377981, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have w078872 : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 : ℤ) : w637941 P) = 0 :=
      (CharP.intCast_eq_zero_iff (w637941 P) P _).2 hdvd
    push_cast at hm
    apply w917966 (w908846 v) (hnd v)
    have hw := hnd w
    simp only [w377981] at hw
    rcases w908846 w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((w858857 v 0 0 : ℤ) : w637941 P) * hw - (w904492.v749107 (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (w904492.v749107 (nd w)).1 * hm + ((w858857 v 0 1 : ℤ) : w637941 P) * hw
  obtain ⟨E', w745764⟩ := E.w492455 P (by rw [w607824]; exact w078872)
  have w535388 : E'.w932892 ((p.1 : w637941 P), (p.2 : w637941 P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases w859421 (w637941 P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := w613515 v
      simpa [w904492.v999155.v957874, w745764.1 v, w607824, w837720, w377981] using this
  have w088329 : dist (A.w420401 P F) (E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P))) < δ / 2 := by
    have h := (w602152 P E' w745764).2 p w535388
    have h0 := dist_nonneg (x := A.w420401 P F) (y := E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P)))
    nlinarith only [h, h0, w228461, w522544]
  let z' : OnePoint (w637941 P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.w420401 P (w454046 h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.w420401 P (w454046 v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have w837062 : w926984 (P : ℕ) (Finset.univ.image nd) z' s = E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P)) := by
    rw [w986345 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, w017031 E' _ hc0, w515373 E' w535388]
    · have := hnd v
      simpa [w904492.v999155.v957874, w745764.1 v, w607824, w837720, w377981] using this
    · rw [w745764.2.1 v, hz' v, w081051 v]
  have w141339 : v296260 ((A.res P).M.Sub Unit) = 1 := v155653.w136977 (A.res P)
  have hGH : dist (A.w420401 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (A.w420401 P (y v)) (z (nd v)) + 2) := by
    calc dist (A.w420401 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.w420401 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (w926984 (P : ℕ) (Finset.univ.image nd) z' s) (w926984 (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [w837062]; exact w088329.le
          · exact w228926 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.w420401 P (w454046 v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
      _ ≤ δ / 2 + ∑ v, (dist (A.w420401 P (y v)) (z (nd v)) + 2) := by
          gcongr with v
          calc dist (A.w420401 P (w454046 v)) (z (nd v))
              ≤ dist (A.w420401 P (w454046 v)) (A.w420401 P (y v)) + dist (A.w420401 P (y v)) (z (nd v)) :=
                dist_triangle _ _ _
            _ ≤ 2 + dist (A.w420401 P (y v)) (z (nd v)) := by
                gcongr
                exact (w586893 P _ _).trans (w004111 v)
            _ = dist (A.w420401 P (y v)) (z (nd v)) + 2 := by ring
  have w342897 : (w926984 (P : ℕ) (Finset.univ.image nd) z s).v463997 = ∑ v, (z (nd v)).v463997 := by
    rw [w931324 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have w829029 : dist (A.w420401 P F).w219048 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.w420401 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s) +
        |(w926984 (P : ℕ) (Finset.univ.image nd) z s).v463997| := by
    set G := A.w420401 P F
    set H := w926984 (P : ℕ) (Finset.univ.image nd) z s
    have h1 := w560912.w633724 w141339 G.w219048 H
    rw [w560912.w549154 w141339, w560912.w432460 w141339] at h1
    have h2 := w560912.w473092 w141339 G H
    have h3 := dist_nonneg (x := G.w219048) (y := H.w219048)
    have h4 := dist_nonneg (x := G.w219048) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have w911673 := abs_nonneg H.v463997
    have h7 := sq_abs H.v463997
    have hb2 : dist G.w219048 H.w219048 ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have w158765 : dist G.w219048 H ^ 2 ≤ (dist G H + |H.v463997|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, w911673]
    nlinarith only [w158765, h4, h5, w911673]
  calc dist (A.w420401 P F.w219048) (w926984 (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.w420401 P F).w219048 (w926984 (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.w767305]
    _ ≤ dist (A.w420401 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s) +
        |(w926984 (P : ℕ) (Finset.univ.image nd) z s).v463997| := w829029
    _ ≤ δ / 2 + ∑ v, (dist (A.w420401 P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).v463997| := by
        rw [w342897] at *
        linarith
    _ ≤ ∑ v, dist (A.w420401 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).v463997| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end w883580
