import P.M82316
import P.M33241
import P.M32220

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem clear {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
    {b : Valuation Ω ℝ≥0} (hC : w325526) (w794211 : w184750 L b) (f a : F) :
    ∃ p : Polynomial Ω, w902116 b p = 1 ∧ (∀ x : w877358 Ω F, x.v494659 0 f → x.v494659 0 (aeval f p * a)) ∧
      ∀ c, p.IsRoot c → ∃ x : w877358 Ω F, x.v494659 0 f ∧ x.val f = c ∧ ¬x.v494659 0 a := by
  have fin : {x : w877358 Ω F | x.v494659 0 f ∧ ¬x.v494659 0 a}.Finite := by
    by_cases ha : a = 0
    · simp [ha, w877358.v494659]
    · exact (hC.w907986 Ω F a ha).subset fun x h h0 => h.2 (Or.inr h0.ge)
  let q : Polynomial Ω := ∏ x ∈ fin.toFinset, (X - C (x.val f)) ^ (-x.v121985 a).toNat
  have q0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  obtain ⟨k, hk⟩ := w794211.w571671 q
  have w586492 : w902116 b q ≠ 0 := fun h => q0 ((w794211.zero q).1 h)
  refine ⟨C (q.coeff k)⁻¹ * q, by rw [w794211.mul, w794211.const, map_inv₀, ← hk, inv_mul_cancel₀ w586492], fun x hx => ?_,
    fun c hc => ?_⟩
  · have reg : ∀ p : Polynomial Ω, x.v494659 0 (aeval f p) := fun p => by
      rw [aeval_eq_sum_range]
      exact x.w479887 hC.w252861 _ _ _ fun n _ => by
        simpa [Algebra.smul_def] using x.w058150 hC.w633397 (x.w133803 hC.w041664 _) (x.w433400 hC hx n)
    by_cases h : x.v494659 0 a
    · simpa using x.w058150 hC.w633397 (reg (C (q.coeff k)⁻¹ * q)) h
    · obtain ⟨r, hr⟩ : (X - C (x.val f)) ^ (-x.v121985 a).toNat ∣ C (q.coeff k)⁻¹ * q :=
        (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 ⟨hx, h⟩)).mul_left _
      have h1 : ∀ n : ℕ, x.v494659 n ((f - algebraMap Ω F (x.val f)) ^ n) := fun n => by
        induction n with
        | zero => simpa using x.w133803 hC.w041664 1
        | succ n ih => simpa [pow_succ] using x.w058150 hC.w633397 ih (x.w424189 hC hx)
      rw [hr, map_mul, map_pow, map_sub, aeval_X, aeval_C]
      exact x.w826404 (by omega) (x.w058150 hC.w633397 (x.w058150 hC.w633397 (h1 _) (reg r)) (Or.inr le_rfl))
  · have w450000 : q.coeff k ≠ 0 := fun h => w586492 (by simp [hk, h])
    simp only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, inv_eq_zero, w450000, false_or] at hc
    simp only [q, eval_prod, Finset.prod_eq_zero_iff, eval_pow, eval_sub, eval_X, eval_C] at hc
    obtain ⟨x, hx, h⟩ := hc
    exact ⟨x, (fin.mem_toFinset.1 hx).1, (sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1).symm, (fin.mem_toFinset.1 hx).2⟩

theorem w488555 : w615826 := by
  intro hC hP hG hK hI L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have w542239 := hI L Ω F b S V hb hV f hf
  have g : ∀ i, w549286 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have self : f ∈ V.A Ω f := ⟨fun _ h => h, fun i => ((k.w290733 i f).1 (g i)).1⟩
  have fib : ∀ l : L, {β : S.w931005 | V.w799124 f β ∧ V.ev β f = l}.Finite := fun l => by
    refine (Set.finite_iUnion fun i => (hC.w907986 L (S.K i) _
      (sub_ne_zero.2 (((k.w290733 i f).1 (g i)).2 l))).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h1, rfl⟩
    have := (P.w428718 (sub_ne_zero.2 (((k.w290733 i f).1 (g i)).2 _))).1 (P.w424189 hC h1)
    exact Set.mem_iUnion.2 ⟨i, P, fun h => absurd (this.trans h.le) (by norm_num), rfl⟩
  refine ⟨g, ((hG L Ω F b hb _ f).2 (g S.pos.some)).2.2.1, ⟨{
      carrier := V.A Ω f
      mul_mem' ha hb := ⟨fun x hx => by simpa using x.w058150 hC.w633397 (ha.1 x hx) (hb.1 x hx),
        fun i => hV.w585049 (ha.2 i) (hb.2 i)⟩
      one_mem' := ⟨fun x _ => by simpa using x.w133803 hC.w041664 1, by simp⟩
      add_mem' ha hb := ⟨fun x hx => hC.w252861 _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
        fun i => hV.w924352 (ha.2 i) (hb.2 i)⟩
      zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp⟩
      neg_mem' ha := ⟨fun x hx => x.w621548 hC.w633397 (ha.1 x hx), by simpa using ha.2⟩ }, rfl⟩, self,
    fun c hc => ⟨fun x _ => x.w133803 hC.w041664 c, fun i => by rwa [hV.ext]⟩, fun a ha => (w542239 a ha).1,
    fun a ha => (w542239 a ha).2.1, fun a ha => (w542239 a ha).2.2, fun β hβ a ha a' ha' => ?_, fun β hβ a ha a' ha' => ?_,
    fun β c l h => ?_, fun l => ⟨fib l, fun i => ?_⟩, fun β => (fib (V.ev β f)).subset fun β' h => ⟨h.2.1,
      (h.2.2 f self).symm⟩, fun β β' x h => ⟨fun h' => ⟨h.1, h'.1, fun a ha => hb.w517104 (h.2.2 a ha)
      (h'.2.2 a ha)⟩, fun h' => ⟨h'.2.1, h.2.1, fun a ha => h'.2.2 a ha ▸ h.2.2 a ha⟩⟩, clear hC (hP L Ω b hb) f⟩
  · unfold w815563.ev
    rw [hV.w315292 _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 ((w542239 a ha).1 β hβ) ((w542239 a' ha').1 β hβ)
  · unfold w815563.ev
    rw [hV.w574632 _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 ((w542239 a ha).1 β hβ) ((w542239 a' ha').1 β hβ)
  · unfold w815563.ev
    rw [k.const _ c l h, β.2.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
  · have n := ((k.w290733 i f).1 (g i)).2
    obtain ⟨P, hP⟩ := w735181 (k := L) hC (a := (V.red i f - algebraMap L _ l)⁻¹) fun c hc =>
      n (c⁻¹ + l) (by rw [map_add, map_inv₀, ← hc, inv_inv, sub_add_cancel])
    have h1 : P.v494659 1 (V.red i f - algebraMap L _ l) := Or.inr (by
      have := P.w926864 hC.w633397 (sub_ne_zero.2 (n l))
      have : ¬0 ≤ P.v121985 (V.red i f - algebraMap L _ l)⁻¹ := fun h => hP (Or.inr h)
      omega)
    have h2 : P.v494659 0 (V.red i f) := by
      simpa using hC.w252861 _ _ P 0 _ _ (P.w826404 (by norm_num) h1) (P.w133803 hC.w041664 l)
    have h3 := (P.v089108 hC (P.w826404 (by norm_num) h1)).2 h1
    rw [P.v701206 hC h2 (P.w133803 hC.w041664 l), P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526] at h3
    exact ⟨P, h2, sub_eq_zero.1 h3⟩

end w439130.w902588.w984841
