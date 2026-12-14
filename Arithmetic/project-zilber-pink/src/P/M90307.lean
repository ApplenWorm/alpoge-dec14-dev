import P.M73811
import P.M13732
import P.M21339

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Finset
variable {n : ℕ} {L : w148367 n} {y b v : Fin n → ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

theorem w763981 : b ∈ Lie.pp L y ↔ w728383 L y b := by
  rw [w936305, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
theorem w835098.w618583 {κ : Type} [Fintype κ] (o : w835098 L y e) (σ : κ ≃ ι) : w835098 L y (e ∘ σ) :=
  ⟨fun i j => ⟨(o.w067924 _ _).1, fun d => (o.w067924 _ _).2 (σ.injective.ne d)⟩, fun i => by
    have := o.w433116 (σ i)
    rwa [← σ.sum_comp] at this, fun i => o.sl2 _⟩
theorem w633345 [DecidableEq ι] (i : ι) : w357067 L y e (Pi.single i 1) = v054026 L y (e i) := by
  rw [w357067, sum_eq_single i (fun j _ d => by rw [Pi.single_eq_of_ne d, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
variable (h : y ∈ w715738 L) (o : w835098 L y e)
include h o
theorem w835098.w586272 (i : ι) : ad L ℝ (v054026 L y (e i)) *ᵥ w178655 L y *ᵥ e i = -(w178655 L y *ᵥ e i) :=
  ((w811835 h _).w648953 h ((o.v452230 i).trans (one_smul ℝ _).symm)).trans (neg_one_smul _ _)
theorem w835098.w860665 {i j : ι} (d : i ≠ j) : ad L ℝ (v054026 L y (e i)) *ᵥ w178655 L y *ᵥ e j = 0 :=
  ((w811835 h _).w648953 h ((o.v799816 d).trans (zero_smul ℝ _).symm)).trans (by rw [neg_zero, zero_smul])
theorem w835098.w670830 (i : ι) : ad L ℝ (v054026 L y (e i)) *ᵥ y = e i - w178655 L y *ᵥ e i := by
  classical
  have := o.v750528 h (Pi.single i 1)
  rw [w633345, zero_smul, w253539, mulVec_sub, sub_eq_zero, mulVec_sum] at this
  rw [this, sum_eq_single i (fun j _ d => by rw [mulVec_add, o.v799816 d.symm, o.w860665 h d.symm, add_zero]) (by simp),
    mulVec_add, o.v452230, o.w586272 h, sub_eq_add_neg]
theorem w835098.w624228 {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) {m : ℝ} (k : ad L ℝ (w357067 L y e ε) *ᵥ v = m • v) (d : v ≠ 0) :
    ∃ z : ℤ, 2 * m = z := by
  classical
  let u : ι → Fin n → ℝ := fun i => if ε i = 1 then e i else w178655 L y *ᵥ e i
  let w : ι → Fin n → ℝ := fun i => if ε i = 1 then w178655 L y *ᵥ e i else e i
  have w732350 := disjoint_filter_filter_not univ univ fun i => ε i = 1
  refine (w971458 (L := L) (e := ∑ i, u i) (f := ∑ i, w i) (k := -(2 : ℝ)⁻¹ • w357067 L y e ε) ?_ ?_ ?_ ?_ ?_ d ?_).2.1
  · rw [w831069 fun i j d => ?_, w357067, smul_sum]
    · refine sum_congr rfl fun i _ => ?_
      simp only [u, w, v054026]
      split_ifs with a
      · rw [a]; module
      · rw [(t i).resolve_left a, w605519]; module
    · simp only [u, w]
      split_ifs
      exacts [(o.w067924 i j).2 d, (o.w067924 i j).1, by rw [← (w582246 h.1).w059037, (o.w067924 i j).1, mulVec_zero],
        by rw [w605519, (o.w067924 j i).2 d.symm, neg_zero]]
  · rw [w758509, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w]
    split_ifs with a
    · rw [o.v229546 h, a]; module
    · rw [o.v501544, (t i).resolve_left a]; module
  · rw [sum_ite, add_comm]; exact o.v509967 h _ _ w732350.symm
  · rw [w758509, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u]
    split_ifs with a
    · rw [o.v501544, a]; module
    · rw [o.v229546 h, (t i).resolve_left a]; module
  · rw [sum_ite]; exact o.v509967 h _ _ w732350
  · rw [w758509, smul_mulVec, k]; module
theorem w835098.w281521 {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) : ad L ℝ (w357067 L y e ε) * (ad L ℝ (w357067 L y e ε) ^ 2 - 1) *
    ((4 : ℝ) • ad L ℝ (w357067 L y e ε) ^ 2 - 1) = 0 := by
  obtain ⟨c⟩ := w240553 (w396750 h) ((w434698 (e := e) h ε).sym h)
  have := c.ext (id * (id ^ 2 - 1) * ((4 : ℝ) • id ^ 2 - 1)) 0 fun m q => by
    obtain ⟨v, d, k⟩ := c.w648953 m q
    have t' : ∀ i, |ε i| ≤ 1 := fun i => by rcases t i with a | a <;> simp [a]
    obtain ⟨z, hz⟩ := o.w624228 h t k d
    have w617143 : z ≤ 2 := by exact_mod_cast (by linarith [o.le h ε zero_le_one t' k d] : (z : ℝ) ≤ 2)
    have w020316 : -2 ≤ z := by exact_mod_cast (by linarith [o.v494659 h ε zero_le_one t' k d] : -2 ≤ (z : ℝ))
    show m * (m ^ 2 - 1) * (4 * m ^ 2 - 1) = 0
    rw [show m = z / 2 by linarith]
    interval_cases z <;> norm_num
  simpa only [map_mul, map_sub, map_pow, map_smul, map_one, map_zero, c.id] using this
omit h o

theorem w409144 : Lie.w846000 := by
  intro n L y h b hb
  have p := w763981.1 hb
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  obtain ⟨T, t1, o, t2⟩ := spec h p c
  replace o := o.w618583 T.equivFin.symm
  rw [← T.equivFin.symm.sum_comp] at t2
  have w823203 := fun a => t1 _ (T.equivFin.symm a).2
  generalize hτ : (fun a => (T.equivFin.symm a).1) = τ
  replace hτ := congrFun hτ
  simp only [Function.comp_def, hτ] at o t2 w823203
  have he := fun a => c.w335017 (τ a) y
  refine ⟨_, τ, fun a => v054026 L y (c.E (τ a) *ᵥ y), ⟨t2, fun a => ⟨(w823203 a).1, fun z => (w823203 a).2 ?_, w763981.2 (w811835 h _), ?_⟩,
    fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ⟨fun m a => ?_, fun m => ⟨hb, ?_⟩⟩, fun U s hU m a => ?_⟩
  · rw [← o.v452230 a, z, w611040, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.w670830 h, mulVec_sub, o.v452230, o.w586272 h, mulVec_sub, mulVec_neg, o.v452230,
      o.w586272 h, neg_neg]
  · have := o.v674267 h (Pi.single a 1) (Pi.single a' 1)
    rwa [w633345, w633345] at this
  · rw [Lie.w059037, Lie.w059037, o.w670830 h, mulVec_sub, o.v799816 d, o.w860665 h d, sub_self]
  · have := o.w281521 h (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [w357067, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := w597312 (w396750 h) m.2 (a := 1 - τ a * τ a) (by
      rw [sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, he, mulVec_smul, he, smul_smul, sub_smul, one_smul]) (w823203 a).2
    nlinarith [(w823203 a).1]
  · have := c.pos (1 - id ^ 2) fun a q => by
      obtain ⟨v, d, k⟩ := c.w648953 a q
      replace k := (congrArg (ad L ℝ · *ᵥ v) t2).symm.trans k
      have n1 : ‖τ‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => (abs_of_pos (w823203 i).1).trans_lt (m i)
      have w456038 := o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      have w475049 := o.v494659 h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      show 0 < 1 - a ^ 2
      nlinarith
    rwa [map_sub, map_one, map_pow, c.id] at this
  · have cm : c.E (τ a) * ad L ℝ b = ad L ℝ b * c.E (τ a) := by
      have := (Commute.all (fun x => by classical exact if x = τ a then (1 : ℝ) else 0) id).map c.F
      rwa [c.id] at this
    have e1 : c.E (τ a) *ᵥ y ∈ U := by
      rw [← U.smul_mem_iff (w823203 a).1.ne', ← he, mulVec_mulVec, ← cm, ← mulVec_mulVec, w605519]
      exact c.w006465 (s b m) _ _ (neg_mem (hU b m))
    refine U.smul_mem _ (s _ e1 _ ?_)
    rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem e1 (U.smul_mem _ (hU _ (hU _ e1)))

end w581521.L
