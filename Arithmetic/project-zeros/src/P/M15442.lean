module

public import P.M70938
public import P.M41170
public import P.M42797

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace w357961.v174784.w011344
variable {I : Finset w656522} {j : ℕ}

structure w242071 (c : w150768 I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : w731238 I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = w856124 (c.Y i.castSucc) I j - w856124 (c.Y i.succ) I j
  w501155 : ∀ m ω ω', ω.w501155 (c.Y m) = ω'.w501155 (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem w914000 (I : Finset w656522) (Y : v973332 w656522) :
    Tendsto (fun j => w856124 Y I j / 2 ^ j) atTop (𝓝 (w536605 I Y)) := by
  obtain ⟨C, hC⟩ := w850303 I
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) one_lt_two
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) one_lt_two
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun j : ℕ => C * ((j : ℝ) ^ 1 / 2 ^ j + (j : ℝ) ^ 0 / 2 ^ j))
    (.of_forall fun _ => dist_nonneg) ?_ (by simpa using (h1.add h0).const_mul C)
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e : w856124 Y I j / 2 ^ j - w536605 I Y = (w856124 Y I j - 2 ^ j * w536605 I Y) / 2 ^ j := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc _ ≤ C * (j + 1) := hC Y j hj
    _ = _ := by field_simp

theorem w181814 (c : w150768 I) :
    ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (w242071 c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have H : ∀ j, #I ≤ j → ∃ n, Nonempty (w242071 c j n) := fun j hj => by
    obtain ⟨n, e, hl, he⟩ := w911203 hj c.Y c.mono.monotone c.bot.le c.top
    exact ⟨n, ⟨⟨e, hl, he⟩⟩⟩
  choose! n hn using H
  refine ⟨n, hn, fun i => ?_⟩
  refine ((w914000 I (c.Y i.castSucc)).sub (w914000 I (c.Y i.succ))).congr' ?_
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem w744290 {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : v297605) = 0 := by
  subst h
  ext i
  fin_cases i <;> simp

private theorem w718714 {S : Set v297605} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S)
    (ha : 0 ≤ a) (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  rcases (ha.trans hab).eq_or_lt with w055743 | w055743
  · obtain rfl : a = 0 := le_antisymm (w055743 ▸ hab) ha
    rw [w744290 rfl]
    exact subset_convexHull ℝ S h0
  · have := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0)
      (subset_convexHull ℝ S hb) (t := a / b) ⟨div_nonneg ha w055743.le, div_le_one_of_le₀ hab w055743.le⟩
    convert this using 1
    ext i
    fin_cases i <;> simp
    field_simp

namespace w242071
variable {c : w150768 I} {n : Fin c.q → ℕ} (R : w242071 c j n) {x : w142571 w656522} {ξ : Fin c.q → ℝ}
include R

theorem w710824 (m : Fin (c.q + 1)) :
    w856124 (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  refine Fin.reverseInduction ?_ (fun k ih => ?_) m
  · rw [c.top, w874901]
    exact (Finset.sum_eq_zero fun i _ => by simp [not_le.2 (Fin.castSucc_lt_last i)]).symm
  · have hk : Real.log (n k) = ∑ i, if i = k then Real.log (n i) else 0 := by simp
    rw [show w856124 (c.Y k.castSucc) I j = w856124 (c.Y k.succ) I j + Real.log (n k) by
      linarith [R.log k], ih, hk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h, h.le, h.ne']
    · simp
    · simp [not_le.2 h, not_lt.2 h.le, h.ne]

theorem w421488 (h : c.w143928 x ξ) : w514920 x I j = v489123 j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ),
      w856124 (x t) I j = ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := by
    intro t ht
    obtain ⟨m, hm, hmi⟩ := h.eq t ht
    rw [hm, R.w710824]
    exact Finset.sum_congr rfl fun i _ => by simp only [Set.indicator, Set.mem_Iic, hmi]
  rw [w514920, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc_of_le (h.nonneg i), smul_eq_mul, sub_zero]
  · intro i _
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact integrableOn_const measure_Ioc_lt_top.ne

theorem w513559 (h : c.w143928 x ξ) (hx : x.v818032) : ((w890221 n j ξ).v663963 R.e).w671985 (w928243 I j x) := by
  have key : ∀ i, ξ i = 0 ∨ ξ i ∈ w162415 x := fun i =>
    (h.nonneg i).eq_or_lt.imp Eq.symm (h.w211324 (w034672 hx))
  refine ((w279931 n j ξ).v663963 R.e).w373349 (w451212 I j x (w162415 x)) ?_ ?_ ?_
  · rintro (_ | i)
    · exact .inl rfl
    · rcases key i with h0 | hm
      · exact .inl (w744290 h0)
      · exact .inr ⟨some ⟨ξ i, hm⟩, rfl⟩
  · show -(v489123 j / 2 * ∑ i, ξ i * Real.log (n i)) ≤ -w514920 x I j
    rw [R.w421488 h]
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · rcases key i with h0 | hm
      · exact congrArg (R.e · i) (hω none (w744290 h0).symm)
      · obtain ⟨m, hm', hmi⟩ := h.eq (ξ i) ((w034672 hx).1 _ hm)
        refine (R.w501155 m ω ω').1 ?_ i ((hmi i).2 le_rfl)
        have e := hω (some ⟨ξ i, hm⟩) rfl
        rw [← hm']
        exact e

theorem w032462 (h : c.w143928 x ξ) : (w928243 I j x).w151290 ((w890221 n j ξ).v663963 R.e) := by
  classical
  have hb := w377283 h.w062555
  let M : w162415 x × Fin c.q → Type := fun p => Option (Fin (n p.2))
  let w501155 : ∀ p, w731238 I j → M p := fun p ω => some (R.e ω p.2)
  let q : w162415 x × Fin c.q → v297605 := fun p => !₂[min (p.1 : ℝ) (ξ p.2) * v489123 j, 0]
  refine ⟨w162415 x × Fin c.q, inferInstance, M, inferInstance, w501155, q, ?_, fun p => ?_⟩
  · refine (w451212 I j x (w162415 x)).w373349 (((w279931 n j ξ).v663963 R.e).v760593 M w501155 q) ?_ ?_ ?_
    · rintro (_ | ⟨t, ht⟩)
      · exact .inl rfl
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hb ht)).1
        refine .inr ⟨.inr (⟨_, ht⟩, i), ?_⟩
        show (!₂[min (ξ i) (ξ i) * v489123 j, 0] : v297605) = !₂[ξ i * v489123 j, 0]
        rw [min_self]
    · show -w514920 x I j ≤ -(v489123 j / 2 * ∑ i, ξ i * Real.log (n i))
      rw [R.w421488 h]
    · rintro (_ | ⟨t, ht⟩) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hmi⟩ := h.eq t (Finset.mem_filter.1 (hb ht)).2
        show ω.w501155 (x t) = ω'.w501155 (x t)
        rw [hm, R.w501155]
        intro i hi
        refine Option.some_injective _ (hω (.inr (⟨t, ht⟩, i)) ?_)
        show (!₂[min t (ξ i) * v489123 j, 0] : v297605) = !₂[t * v489123 j, 0]
        rw [min_eq_left ((hmi i).1 hi)]
  · obtain ⟨⟨t, ht⟩, i⟩ := p
    refine ⟨{none, some i}, fun
      | none => fun z => some (z i)
      | some i' => fun z => if hi : i' = i then some (hi ▸ z) else none, ?_, ?_⟩
    · exact w718714 ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (Finset.mem_filter.1 (hb ht)).2.le (h.nonneg i)) (min_le_right _ _)
    · intro ω z hz l hl
      obtain rfl := ((w279931 n j ξ).v663963 R.e).w190328 hz
      rcases hl with rfl | rfl
      · rfl
      · show (if hi : i = i then some (hi ▸ R.e ω i) else none) = some (R.e ω i)
        simp

theorem w118672 (h : c.w143928 x ξ) (hx : x.v818032) : w694117 (w928243 I j x) ((w890221 n j ξ).v663963 R.e) := by
  exact ⟨R.w032462 h, (R.w513559 h hx).w404879⟩

end w242071

section glue
variable {q q' : ℕ}

def v569708 {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α :=
  Sum.elim f g (finSumFinEquiv.symm i)

theorem w417346 {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    v569708 f g (finSumFinEquiv p) = Sum.elim f g p := by
  simp [v569708]

theorem w635452 (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) :
    y • v569708 f g = v569708 (y • f) (y • g) := by
  funext i
  simp only [v569708, Pi.smul_apply]
  cases finSumFinEquiv.symm i <;> rfl

theorem w384947 (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  exact (finSumFinEquiv.sum_comp φ).symm.trans (Fintype.sum_sum_type _)

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def w455563 : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (v569708 n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans
    (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem w537187 (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    w455563 n n' ω i = w455563 n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem w798537 (j : ℕ) (ξ : Fin q → ℝ) (w005195 : Fin q' → ℝ) :
    ((w890221 n j ξ).mul (w890221 n' j w005195)).Eqv
      ((w890221 (v569708 n n') j (v569708 ξ w005195)).v663963 (w455563 n n')) := by
  have hd := (w279931 n j ξ).mul (w279931 n' j w005195)
  have hg := (w279931 (v569708 n n') j (v569708 ξ w005195)).v663963 (w455563 n n')
  have w579066 : ((w890221 n j ξ).mul (w890221 n' j w005195)).w579066 =
      ((w890221 (v569708 n n') j (v569708 ξ w005195)).v663963 (w455563 n n')).w579066 := by
    simp only [w890221, v879065.mul, v879065.v663963, w384947, w417346, Sum.elim_inl, Sum.elim_inr]
    ring
  have pl : ∀ p, (!₂[v569708 ξ w005195 (finSumFinEquiv p) * v489123 j, 0] : v297605) =
      !₂[Sum.elim ξ w005195 p * v489123 j, 0] := fun p => by rw [w417346]
  have g : ∀ p ω ω', w455563 n n' ω (finSumFinEquiv p) = w455563 n n' ω' (finSumFinEquiv p) ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) p := fun p ω ω' => by
    rw [w537187, Equiv.symm_apply_apply]
  refine ⟨hd.w373349 hg ?_ w579066.le ?_, hg.w373349 hd ?_ w579066.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨some (finSumFinEquiv (.inl a)), pl (.inl a)⟩, .inl rfl,
      .inr ⟨some (finSumFinEquiv (.inr b)), pl (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    exacts [congrArg Prod.fst ((w455563 n n').injective (hω none rfl)),
      (g (.inl a) ω ω').1 (hω (some (finSumFinEquiv (.inl a))) (pl (.inl a))),
      congrArg Prod.snd ((w455563 n n').injective (hω none rfl)),
      (g (.inr b) ω ω').1 (hω (some (finSumFinEquiv (.inr b))) (pl (.inr b)))]
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [.inr ⟨.inl (some a), (pl (.inl a)).symm⟩, .inr ⟨.inr (some b), (pl (.inr b)).symm⟩]
  · rintro (_ | i) ω ω' hω
    · exact congrArg (w455563 n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [(g _ ω ω').2 (hω (.inl (some a)) (pl (.inl a)).symm),
        (g _ ω ω').2 (hω (.inr (some b)) (pl (.inr b)).symm)]

end glue

theorem w242071.w956268 {I' : Finset w656522} {c : w150768 I} {c' : w150768 I'} {n : Fin c.q → ℕ}
    {n' : Fin c'.q → ℕ}
    (R : w242071 c j n) (R' : w242071 c' j n') {x x' : w142571 w656522} {ξ : Fin c.q → ℝ} {w005195 : Fin c'.q → ℝ}
    (h : c.w143928 x ξ) (h' : c'.w143928 x' w005195) (hx : x.v818032) (hx' : x'.v818032) :
    ∃ e, w694117 ((w928243 I j x).mul (w928243 I' j x')) e ∧
      w694117 e ((w890221 (v569708 n n') j (v569708 ξ w005195)).v663963
        ((R.e.prodCongr R'.e).trans (w455563 n n'))) := by
  refine ⟨_, (R.w118672 h hx).mul (R'.w118672 h' hx'), ?_⟩
  have H := w798537 n n' j ξ w005195
  exact ⟨(H.1.v663963 (Prod.map R.e R'.e)).w404879, (H.2.v663963 (Prod.map R.e R'.e)).w404879⟩

end w357961.v174784.w011344
