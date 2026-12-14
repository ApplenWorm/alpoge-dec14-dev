module
public import P.M33057
public import P.M59239
public import P.M51302
public import P.M20194
public import P.M13752
public import P.M56492
public import P.M12300
public import P.M07097
public import P.M69642
public import P.M88122
public import P.M94734

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w400267
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem w704088 (w : w178017 L) (ω : v052466) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.w231743 ω)
    (hc : w.w809109 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, w858857 v 0 0 * (p.1 : 𝓞 L) + w858857 v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (w691000 : 1 ≤ Hn) (w463900 : Real.log Hn ≤ S) (w774704 : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.w809109 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.w953472 δ fun P => ∀ hP : P ∈ w.w467740, ∀ nd : Fin k → OnePoint (w637941 P), Function.Injective nd →
        (∀ v, w.ι P hP (w858857 v 0 0) * (w904492.v749107 (nd v)).1 + w.ι P hP (w858857 v 0 1) * (w904492.v749107 (nd v)).2 = 0) → ∀ s : OnePoint (w637941 P), s ∉ Set.range nd →
        (w904492.v749107 s).1 * (p.2 : w637941 P) = (w904492.v749107 s).2 * (p.1 : w637941 P) → ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F,
          dist (w.v040221 P x) (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.v040221 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).v463997| := by
  classical
  have w749115 : v296260 (w.W.M.Sub Unit) = 1 := v155653.w136977 w.W
  have w628739 : (0 : ℝ) ≤ w.w809109 := by linarith [w.w949725.hundred]
  have w859421 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    obtain ⟨u₀, u₁, huv⟩ := id hp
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
  have w764905 : ∀ v, ∃ u : w.W.M.F, w.w152852 u ∧ w322661 u 1 (R' : ℝ) ∧ w.v319926 u ≤ B v ∧ dist u (y v) ≤ 2 ∧
      |u.v463997| ≤ 2 := by
    intro v
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := Ext.IsRat.v189190 (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨u, h1, h2, h3, by linarith, by linarith⟩
  choose w454046 w795877 w447090 w669210 w004111 w875094 using w764905
  have w647423 : ∀ {K : Type} [Field K] {M : w322504.{0} K} (u : M.F), w322661 u 1 (R' : ℝ) → w904492.w327685 u R' := by
    intro K _ M u hu
    obtain ⟨hs, hr⟩ := hu
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have hint : ∀ v, w904492.w327685 (w454046 v) R' := fun v => w647423 _ (w447090 v)
  have w821403 : ∀ v, (toF (𝔽 := L) (w858857 v)).det = 1 := by
    intro v
    have h1 := (algebraMap (𝓞 L) L).map_det (w858857 v)
    rw [RingHom.mapMatrix_apply, w557112 v, map_one] at h1
    simpa [toF] using h1.symm
  obtain ⟨E, w081051, w607824, w271495, w120792, w109029⟩ : ∃ E : w.w555175 k, (∀ v, E.z v = w454046 v) ∧ E.w858857 = w858857 ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = toF (𝔽 := L) (w858857 v) :=
    ⟨{ g := fun v => toF (𝔽 := L) (w858857 v)
       det := fun v => by rw [w821403 v]; exact one_ne_zero
       w560302 := fun v v' hvw h => hap hvw (by
         have h2 : (((w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 : 𝓞 L)) : L) = 0 := by
           simp only [toF, Matrix.map_apply] at h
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
       one_le := w691000
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  set q : L × L := ((p.1 : L), (p.2 : L)) with hq
  have w190203 : q ≠ 0 := by
    intro h0
    simp only [hq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    rcases w859421 L with h | h
    · exact h h0.1
    · exact h h0.2
  have w317017 : E.w932892 q := by
    refine ⟨w190203, fun v => ?_⟩
    intro h0
    apply hoff v
    have h2 : ((w858857 v 0 0 * (p.1 : 𝓞 L) + w858857 v 0 1 * (p.2 : 𝓞 L) : 𝓞 L) : L) = 0 := by
      push_cast
      simpa [w904492.v999155.v957874, w109029, toF, hq] using h0
    exact_mod_cast h2
  obtain ⟨w549770, w184031⟩ := (w.w949725.w598983 E).2 p hp w317017
  set F := E.v892529 q with hF
  have w582014 : E.v565840.v892529 q = F := w515373 E.tov999155 w317017
  have w346488 : w032032 F E.w492462 := by
    rw [← w582014]; exact w165265 (w904492.v999155.w093978 E.tov999155 w190203)
  have w192890 : F.v463997 = ∑ v, (w454046 v).v463997 := by
    rw [← w582014, w904492.v999155.w818702 E.tov999155 w190203]; simp only [w081051]
  have w181890 : (E.w492462 : ℝ) = k * R' := by simp [w904492.v999155.w492462, w120792]
  have w359263 : |F.v463997| ≤ 2 * k := by
    rw [w192890]
    calc |∑ v, (w454046 v).v463997| ≤ ∑ v, |(w454046 v).v463997| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => w875094 v
      _ = 2 * k := by simp [mul_comm]
  have w634891 : ∑ v, w.v319926 (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [w081051 v]; exact w669210 v
  have w835017 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have w158041 : (E.w492462 : ℝ) ≤ S := by rw [w181890]; linarith
  have hw := Ext.IsRat.w219048 w549770 w346488
  have w124809 : (1 : ℝ) ≤ Hn := by exact_mod_cast w691000
  have w244452 : w.v319926 F ≤
      ∑ v, B v + 4 * w.w809109 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
    rw [w271495] at w184031
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : (E.w492462 : ℝ) = 0 := by rw [w181890]; simp
      rw [h0] at w184031
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add] at w184031 ⊢
      linarith
    · have w221876 : 0 ≤ R := (hy ⟨0, hk⟩).range.v827238 w749115
      have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have w600184 : (3 : ℝ) ≤ k * (R + 3) := by nlinarith only [w578897, w221876]
      have w225068 : (E.w492462 : ℝ) ≤ k * (R + 3) := by rw [w181890]; exact w937202
      have w721156 : 0 ≤ ht p := by unfold ht; exact Real.log_natCast_nonneg _
      have hT := w314065 w628739 w835017 w225068 w600184 w124809 w721156 w774704
      linarith only [w184031, w634891, hT]
  refine ⟨F.w219048, Ext.IsRat.mono hw (by rw [w181890]; linarith) w244452, ?_⟩
  obtain ⟨w336717, w182489, w385363, w602152⟩ := w.w949725.goodReduction E
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.w492462 * (∑ v, w.v319926 (E.z v) + w.w809109 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) with hX
  set w396367 : ℝ := (Fintype.card w.D : ℝ) with w223204
  have w195663 : 0 < w396367 := by
    haveI := w.ω.index_nonempty
    rw [w223204]; exact_mod_cast Fintype.card_pos
  have w615827 : w396367 ≤ S := le_trans w.w949725.w242273 hc
  have w356625 : w396367 * X ≤ 2 * S ^ 2 * (S + 3 * S ^ 4) := by
    have hr1 : (E.w492462 : ℝ) = 0 ∨ 1 ≤ (E.w492462 : ℝ) := by
      rcases Nat.eq_zero_or_pos E.w492462 with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have w119855 : (1 : ℝ) ≤ E.H := by rw [w271495]; exact w124809
    have hlH : Real.log (E.H : ℝ) ≤ S := by rw [w271495]; exact w463900
    exact w112956 hS hc w195663.le w615827 w835017 hr1 w158041 (w634891.trans hB) w119855 hlH
  let f : v921748 L → ℝ := fun r => 16 * E.w492462 * w336717 r / δ ^ 2
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.w467740 then f (w.w526876 P hP) else 0
  have hg0 : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · have := w182489 (w.w526876 P ‹_›); positivity
    · exact le_rfl
  have w043565 : ∑ P ∈ ω.S, g P * Real.log P ≤ 16 * E.w492462 * (w396367 * X) / δ ^ 2 := by
    let pa : ω.S → v921748 L := fun P => w.w526876 P.1 (hω (Finset.mem_coe.2 P.2))
    have hpa : Function.Injective pa := by
      intro a b hab
      have : (pa a).1.P = (pa b).1.P := by rw [hab]
      exact Subtype.ext this
    have key : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = w396367 * (f (pa P) * w.w866283 (pa P)) := by
      intro P _
      have hP : P.1 ∈ w.w467740 := hω (Finset.mem_coe.2 P.2)
      have hwt : w.w866283 (pa P) = Real.log (P.1 : ℕ) / w396367 := rfl
      have w220496 : g P.1 = f (pa P) := by simp only [g, dif_pos hP]; rfl
      rw [hwt, w220496, mul_comm w396367, mul_assoc, div_mul_cancel₀ _ w195663.ne']
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, w396367 * (f (pa P) * w.w866283 (pa P)) := Finset.sum_congr rfl key
      _ = w396367 * ∑ r ∈ ω.S.attach.image pa, f r * w.w866283 r := by
          rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
      _ = w396367 * (16 * E.w492462 / δ ^ 2 * ∑ r ∈ ω.S.attach.image pa, w336717 r * w.w866283 r) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [f]
          ring
      _ ≤ w396367 * (16 * E.w492462 / δ ^ 2 * X) := by
          gcongr
          exact w385363 _
      _ = 16 * E.w492462 * (w396367 * X) / δ ^ 2 := by ring
  refine v052466.w953472.mono ω (v052466.w965994 ω g hg0 (K := 1) one_pos w043565)
    (w484761 hS hδ w835017 w158041 w356625 hΛ) ?_
  intro P _ w220496 hP nd hinj hnd s hs w721173 z
  set pr := w.w526876 P hP
  have hfP : 16 * (E.w492462 : ℝ) * w336717 pr / δ ^ 2 < 1 := by
    have := w220496
    simp only [g, dif_pos hP] at this
    exact this
  have w228461 : 4 * (E.w492462 : ℝ) * w336717 pr < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.w492462 : ℝ) * w336717 pr < δ ^ 2 := by
      rwa [div_lt_one (by positivity)] at hfP
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have w418967 : ∀ u : w.W.M.F, w.v040221 P u = w.w420401 pr u := fun u => by
    unfold w178017.v040221; rw [dif_pos hP]; rfl
  have w908846 : ∀ v, w.ι P hP (w858857 v 0 0) ≠ 0 ∨ w.ι P hP (w858857 v 0 1) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (w.ι P hP) ((Matrix.det_fin_two (w858857 v)).symm.trans (w557112 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := w788650 (w859421 (w637941 P)) w721173
  have w613515 : ∀ v, w.ι P hP (w858857 v 0 0) * (p.1 : w637941 P) + w.ι P hP (w858857 v 0 1) * (p.2 : w637941 P) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, w917966 (w908846 v) (hnd v) ?_⟩
    rw [hcs]
    simp only [Prod.smul_mk, smul_eq_mul]
    linear_combination c * h0
  have w078872 : Pairwise fun v v' => w.ι P hP (w858857 v 0 0) * w.ι P hP (w858857 v' 0 1) ≠
      w.ι P hP (w858857 v 0 1) * w.ι P hP (w858857 v' 0 0) := by
    intro v v' hvw hm
    apply hvw
    apply hinj
    apply w917966 (w908846 v) (hnd v)
    have hw := hnd v'
    rcases w908846 v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination w.ι P hP (w858857 v 0 0) * hw - (w904492.v749107 (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (w904492.v749107 (nd v')).1 * hm + w.ι P hP (w858857 v 0 1) * hw
  have w912086 : ∀ v, ((w858857 v).map (w.ι P hP)).det = 1 := by
    intro v
    have h1 := (w.ι P hP).map_det (w858857 v)
    rw [RingHom.mapMatrix_apply, w557112 v, map_one] at h1
    exact h1.symm
  let E' : w904492.v999155 (w.A.res P).M k :=
    { g := fun v => (w858857 v).map (w.ι P hP)
      det := fun v => by rw [w912086 v]; exact one_ne_zero
      w560302 := w078872
      z := fun v => w.w420401 pr (w454046 v)
      R := fun _ => R'
      int := fun v => w647423 _ ((v166225.w570184 w.tov166225 pr).2 (w447090 v)) }
  have w745764 : E.w540751 pr E' := by
    refine ⟨fun v => ?_, fun v => ?_, ?_⟩
    · show (w858857 v).map (w.ι P hP) = (E.w858857 v).map (w.ι P hP)
      rw [w607824]
    · show w.w420401 pr (w454046 v) = w.w420401 pr (E.z v)
      rw [w081051 v]
    · funext v
      exact (w120792 v).symm
  have w535388 : E'.w932892 ((p.1 : w637941 P), (p.2 : w637941 P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases w859421 (w637941 P) with h | h
      · exact h h0.1
      · exact h h0.2
    · exact w613515 v
  have w218810 : E'.w932892 (pr.1.ι (p.1 : 𝓞 L), pr.1.ι (p.2 : 𝓞 L)) := by
    have e1 : pr.1.ι (p.1 : 𝓞 L) = (p.1 : w637941 P) := map_intCast _ _
    have e2 : pr.1.ι (p.2 : 𝓞 L) = (p.2 : w637941 P) := map_intCast _ _
    rw [e1, e2]; exact w535388
  have w088329 : dist (w.w420401 pr F) (E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P))) < δ / 2 := by
    have h := (w602152 pr E' w745764).2 ((p.1 : 𝓞 L), (p.2 : 𝓞 L)) w218810
    have e1 : pr.1.ι (p.1 : 𝓞 L) = (p.1 : w637941 P) := map_intCast _ _
    have e2 : pr.1.ι (p.2 : 𝓞 L) = (p.2 : w637941 P) := map_intCast _ _
    have w694113 : (((p.1 : 𝓞 L)) : L) = (p.1 : L) := by push_cast; rfl
    have w033666 : (((p.2 : 𝓞 L)) : L) = (p.2 : L) := by push_cast; rfl
    have h' : dist (w.w420401 pr F) (E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P))) ^ 2 ≤ 4 * E.w492462 * w336717 pr := by
      rw [hF, hq, ← e1, ← e2, ← w694113, ← w033666]; exact h
    have h0 := dist_nonneg (x := w.w420401 pr F) (y := E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P)))
    nlinarith only [h', h0, w228461, w522544]
  let z' : OnePoint (w637941 P) → (w.A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then w.w420401 pr (w454046 h.choose) else 0
  have hz' : ∀ v, z' (nd v) = w.v040221 P (w454046 v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    show (if h : ∃ v', nd v' = nd v then w.w420401 pr (w454046 h.choose) else 0) = _
    rw [dif_pos h, hinj h.choose_spec, w418967]
  have w837062 : w926984 (P : ℕ) (Finset.univ.image nd) z' s = E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P)) := by
    rw [w986345 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, w017031 E' _ hc0, w515373 E' w535388]
    · exact hnd v
    · exact ((hz' v).trans (w418967 _)).symm
  have w141339 : v296260 ((w.A.res P).M.Sub Unit) = 1 := v155653.w136977 (w.A.res P)
  have hGH : dist (w.v040221 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (w.v040221 P (y v)) (z (nd v)) + 2) := by
    calc dist (w.v040221 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (w.v040221 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (w926984 (P : ℕ) (Finset.univ.image nd) z' s) (w926984 (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [w837062, w418967]; exact w088329.le
          · exact w228926 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (w.v040221 P (w454046 v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          exact congrArg (δ / 2 + ·) (Finset.sum_congr rfl fun v _ => by rw [hz' v])
      _ ≤ δ / 2 + ∑ v, (dist (w.v040221 P (y v)) (z (nd v)) + 2) := by
          refine add_le_add_right (Finset.sum_le_sum fun (v : Fin k) _ => ?_) (δ / 2)
          have h1 : dist (w.v040221 P (w454046 v)) (w.v040221 P (y v)) ≤ 2 := by
            rw [w418967, w418967]; exact (v166225.w586893 w.tov166225 pr _ _).trans (w004111 v)
          have h2 := dist_triangle (w.v040221 P (w454046 v)) (w.v040221 P (y v)) (z (nd v))
          linarith
  have w342897 : (w926984 (P : ℕ) (Finset.univ.image nd) z s).v463997 = ∑ v, (z (nd v)).v463997 := by
    rw [w931324 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have w829029 : dist (w.v040221 P F).w219048 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (w.v040221 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s) +
        |(w926984 (P : ℕ) (Finset.univ.image nd) z s).v463997| := by
    set G := w.v040221 P F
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
  have w547760 : w.v040221 P F.w219048 = (w.v040221 P F).w219048 := by
    rw [w418967, w418967]; exact w507421.w767305 (Z := w.res pr) (y := F)
  calc dist (w.v040221 P F.w219048) (w926984 (P : ℕ) (Finset.univ.image nd) z s)
      = dist (w.v040221 P F).w219048 (w926984 (P : ℕ) (Finset.univ.image nd) z s) := by rw [w547760]
    _ ≤ dist (w.v040221 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s) +
        |(w926984 (P : ℕ) (Finset.univ.image nd) z s).v463997| := w829029
    _ ≤ δ / 2 + ∑ v, (dist (w.v040221 P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).v463997| := by
        rw [w342897] at *
        linarith
    _ ≤ ∑ v, dist (w.v040221 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).v463997| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end w883580.Field.v690086.w400267
