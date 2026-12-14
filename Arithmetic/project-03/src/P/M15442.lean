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
  have hlim : Tendsto (fun j : ℕ => C * ((j + 1) / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))
    simpa [add_div] using (h₁.add h₀).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [Real.dist_eq, ← mul_div_assoc, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul,
    div_mul_cancel₀ _ hpos.ne', mul_comm (w536605 I Y)]
  exact hC Y j hj

theorem w181814 (c : w150768 I) : ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (w242071 c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have key : ∀ j, ∃ n : Fin c.q → ℕ, #I ≤ j → Nonempty (w242071 c j n) := fun j => by
    by_cases hj : #I ≤ j
    · obtain ⟨n, e, h₁, h₂⟩ := w911203 hj c.Y c.mono.monotone c.bot.le c.top
      exact ⟨n, fun _ => ⟨⟨e, h₁, h₂⟩⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using key
  refine ⟨n, hn, fun i => ((w914000 I _).sub (w914000 I _)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem w718714 {S : Set v297605} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S) (ha : 0 ≤ a)
    (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0) (subset_convexHull ℝ S hb)
    (t := a / b) ⟨div_nonneg ha (ha.trans hab), div_le_one_of_le₀ hab (ha.trans hab)⟩
  have hmul : a / b * b = a := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [mul_zero, le_antisymm hab ha]
    · exact div_mul_cancel₀ a hb
  convert h using 1
  ext i
  fin_cases i <;> simp [← mul_assoc, hmul]

private theorem w744290 {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : v297605) = 0 := by
  ext i
  fin_cases i <;> simp [h]

namespace w242071
variable {c : w150768 I} {n : Fin c.q → ℕ} (R : w242071 c j n) {x : w142571 w656522} {ξ : Fin c.q → ℝ}
include R

theorem w710824 (m : Fin (c.q + 1)) :
    w856124 (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  induction m using Fin.reverseInduction with
  | last =>
    rw [c.top, w874901]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (Fin.castSucc_lt_last i).not_ge).symm
  | cast k ih =>
    have split : ∀ i : Fin c.q, (if k.castSucc ≤ i.castSucc then Real.log (n i) else 0) =
        (if i = k then Real.log (n i) else 0) + if k.succ ≤ i.castSucc then Real.log (n i) else 0 := fun i => by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq' univ k,
      ite_eq_left (mem_univ k), R.log, sub_add_cancel]

theorem w421488 (h : c.w143928 x ξ) : w514920 x I j = v489123 j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ), w856124 (x t) I j =
      ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := fun t ht => by
    obtain ⟨m, hm, hi⟩ := h.eq t ht
    rw [hm, R.w710824]
    exact Finset.sum_congr rfl fun i _ => by simp only [hi, Set.indicator_apply, Set.mem_Iic]
  have hint : ∀ i, Integrable ((Set.Iic (ξ i)).indicator fun _ => Real.log (n i))
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun i => by
    rw [integrable_indicator_iff measurableSet_Iic]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  rw [w514920, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum _ fun i _ => hint i]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le (h.nonneg i), sub_zero, smul_eq_mul]

theorem w513559 (h : c.w143928 x ξ) (hx : x.v818032) : ((w890221 n j ξ).v663963 R.e).w671985 (w928243 I j x) := by
  have hmem : ∀ i, ξ i ≠ 0 → ξ i ∈ w162415 x := fun i hi =>
    h.w211324 (w034672 hx) ((h.nonneg i).lt_of_ne' hi)
  refine ((w279931 n j ξ).v663963 R.e).w373349 (w451212 I j x (w162415 x)) ?_ (neg_le_neg (R.w421488 h).le) ?_
  · rintro (_ | i)
    · exact .inl rfl
    · by_cases hi : ξ i = 0
      · exact .inl (w744290 hi)
      · exact .inr ⟨some ⟨ξ i, hmem i hi⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · by_cases hi : ξ i = 0
      · exact congrArg (R.e · i) (hω none (w744290 hi).symm)
      · obtain ⟨m, hm, hle⟩ := h.eq (ξ i) ((h.nonneg i).lt_of_ne' hi)
        have w833458 : ω.w501155 (x (ξ i)) = ω'.w501155 (x (ξ i)) := hω (some ⟨ξ i, hmem i hi⟩) rfl
        rw [hm] at w833458
        exact (R.w501155 m ω ω').1 w833458 i ((hle i).2 le_rfl)

theorem w032462 (h : c.w143928 x ξ) : (w928243 I j x).w151290 ((w890221 n j ξ).v663963 R.e) := by
  classical
  have w498352 : ∀ t ∈ w162415 x, 0 < t ∧ ∃ i, ξ i = t := fun t ht => by
    have := mem_filter.1 (w377283 h.w062555 ht)
    exact ⟨this.2, by simpa using this.1⟩
  refine ⟨w162415 x × Fin c.q, inferInstance, fun p => Option (Fin (n p.2)), inferInstance,
    fun p ω => some (R.e ω p.2), fun p => !₂[min (p.1 : ℝ) (ξ p.2) * v489123 j, 0], ?_, ?_⟩
  · refine (w451212 I j x (w162415 x)).w373349 (((w279931 n j ξ).v663963 R.e).v760593 _ _ _) ?_
      (neg_le_neg (R.w421488 h).ge) ?_
    · rintro (_ | t)
      · exact .inl rfl
      · obtain ⟨i, hi⟩ := (w498352 t t.2).2
        exact .inr ⟨.inl (some i), congrArg (fun s => (!₂[s * v489123 j, 0] : v297605)) hi⟩
    · rintro (_ | t) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hle⟩ := h.eq t (w498352 t t.2).1
        change ω.w501155 (x t) = ω'.w501155 (x t)
        rw [hm, R.w501155]
        exact fun i hi => Option.some.inj (hω (.inr (t, i))
          (congrArg (fun s => (!₂[s * v489123 j, 0] : v297605)) (min_eq_left ((hle i).1 hi))))
  · rintro ⟨t, i⟩
    refine ⟨{none, some i}, Option.rec (fun ω => some (ω i)) fun i' a => if e : i' = i then some (e ▸ a) else none,
      w718714 ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (w498352 t t.2).1.le (h.nonneg i)) (min_le_right _ _), fun ω z hz => ?_⟩
    rw [((w279931 n j ξ).v663963 R.e).w190328 hz]
    rintro _ (rfl | rfl)
    · rfl
    · exact dite_eq_left rfl

theorem w118672 (h : c.w143928 x ξ) (hx : x.v818032) : w694117 (w928243 I j x) ((w890221 n j ξ).v663963 R.e) :=
  ⟨R.w032462 h, (R.w513559 h hx).w404879⟩

end w242071

section glue
variable {q q' : ℕ}

def v569708 {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α := Sum.elim f g (finSumFinEquiv.symm i)

theorem w417346 {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    v569708 f g (finSumFinEquiv p) = Sum.elim f g p := by rw [v569708, Equiv.symm_apply_apply]

theorem w635452 (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) : y • v569708 f g = v569708 (y • f) (y • g) := by
  funext i
  obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [Pi.smul_apply, w417346] <;> rfl

theorem w384947 (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def w455563 : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (v569708 n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem w537187 (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    w455563 n n' ω i = w455563 n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem w798537 (j : ℕ) (ξ : Fin q → ℝ) (w005195 : Fin q' → ℝ) :
    ((w890221 n j ξ).mul (w890221 n' j w005195)).Eqv ((w890221 (v569708 n n') j (v569708 ξ w005195)).v663963 (w455563 n n')) := by
  have h₁ := (w279931 n j ξ).mul (w279931 n' j w005195)
  have h₂ := (w279931 (v569708 n n') j (v569708 ξ w005195)).v663963 (w455563 n n')
  have hw : ((w890221 n j ξ).mul (w890221 n' j w005195)).w579066 = (w890221 (v569708 n n') j (v569708 ξ w005195)).w579066 := by
    simp only [v879065.mul, w890221, w384947 (q := q) (q' := q'), w417346, Sum.elim_inl, Sum.elim_inr]
    ring
  have hd : ∀ p, ((w890221 (v569708 n n') j (v569708 ξ w005195)).v663963 (w455563 n n')).d (some (finSumFinEquiv p)) =
      ((w890221 n j ξ).mul (w890221 n' j w005195)).d (p.map some some) := fun p => by
    change (!₂[v569708 ξ w005195 (finSumFinEquiv p) * v489123 j, 0] : v297605) = _
    rw [w417346]
    cases p <;> rfl
  refine ⟨h₁.w373349 h₂ ?_ hw.le ?_, h₂.w373349 h₁ ?_ hw.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨_, hd (.inl a)⟩, .inl rfl, .inr ⟨_, hd (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    · exact congrArg Prod.fst ((w455563 n n').injective (hω none rfl))
    · have := (w537187 n n' ω ω' _).1 (hω _ (hd (.inl a)))
      rwa [Equiv.symm_apply_apply] at this
    · exact congrArg Prod.snd ((w455563 n n').injective (hω none rfl))
    · have := (w537187 n n' ω ω' _).1 (hω _ (hd (.inr b)))
      rwa [Equiv.symm_apply_apply] at this
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      exact .inr ⟨_, (hd p).symm⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg (w455563 n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      refine (w537187 n n' ω ω' _).2 ?_
      rw [Equiv.symm_apply_apply]
      have := hω _ (hd p).symm
      cases p <;> exact this

end glue

theorem w242071.w956268 {I' : Finset w656522} {c : w150768 I} {c' : w150768 I'} {n : Fin c.q → ℕ} {n' : Fin c'.q → ℕ}
    (R : w242071 c j n) (R' : w242071 c' j n') {x x' : w142571 w656522} {ξ : Fin c.q → ℝ} {w005195 : Fin c'.q → ℝ}
    (h : c.w143928 x ξ) (h' : c'.w143928 x' w005195) (hx : x.v818032) (hx' : x'.v818032) :
    ∃ e, w694117 ((w928243 I j x).mul (w928243 I' j x')) e ∧
      w694117 e ((w890221 (v569708 n n') j (v569708 ξ w005195)).v663963 ((R.e.prodCongr R'.e).trans (w455563 n n'))) :=
  ⟨_, (R.w118672 h hx).mul (R'.w118672 h' hx'), ((w798537 n n' j ξ w005195).1.v663963 (R.e.prodCongr R'.e)).w404879,
    ((w798537 n n' j ξ w005195).2.v663963 (R.e.prodCongr R'.e)).w404879⟩

end w357961.v174784.w011344
