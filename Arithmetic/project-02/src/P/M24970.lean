import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w389475 : w722671 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := T.w537204.w482450
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have w779923 := T.w537204.form.w702814 L Ω F t hB X b S M hM
  have cn := fun n : ℕ => T.w537204.form.w460837 L Ω F t hB X b S M hM n (Int.natCast_nonneg n)
  have w586492 : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := (T.loc.w083519 L Ω F t hB X b S M hM β).2.1
    simp [h, w289150.w393737] at this
  have w510753 : ∀ (n : ℕ) q β x, M.Over x β → (x.v494659 0 (q * M.gen X β ^ n) ↔ x.v494659 (-(((n : ℤ) • X.K + 0) x)) q) :=
    fun n q β x hx => by
    by_cases hq : q = 0
    · simp [hq, w877358.v494659]
    · have := (w779923 β n q).2.2.1 hq x hx
      rw [zpow_natCast] at this
      rw [x.w428718 hq, x.w428718 (mul_ne_zero hq (pow_ne_zero _ (w586492 β))), this]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
      omega
  have key : ∀ (n : ℕ) q, q ∈ v142819 X b.1 n ↔ ∀ β, q * M.gen X β ^ n ∈ M.v129527 β := fun n q => by
    constructor
    · rintro ⟨h1, h2⟩ β
      rw [(cn n q h1).2, Finset.sup_le_iff] at h2
      refine ⟨fun x hx => (w510753 n q β x hx).mpr ((hC.w335429 Ω F _ q).mp h1 x), ?_, ?_⟩
      · rw [← zpow_natCast, (w779923 β n q).1]
        exact h2 _ (Finset.mem_univ _)
      · rw [← zpow_natCast, (w779923 β n q).2.1]
        exact h2 _ (Finset.mem_univ _)
    · intro h
      have h1 : q ∈ X.R n 0 := (hC.w335429 Ω F _ q).mpr fun x =>
        (w510753 n q _ x (M.w827493 x)).mp ((h _).1 x (M.w827493 x))
      refine ⟨h1, ?_⟩
      rw [(cn n q h1).2, Finset.sup_le_iff]
      intro i _
      obtain ⟨P⟩ := (hC.w807625 L (S.K i)).nonempty
      have := (h ⟨i, P⟩).2.1
      rwa [← zpow_natCast, (w779923 ⟨i, P⟩ n q).1] at this
  intro n
  refine ⟨key n, ?_, fun q hq => (key n q).mpr fun β => ?_, ?_⟩
  · obtain ⟨i⟩ := S.pos
    refine (hm.dim (fun i => (X.D (M.z i) ^ (n : ℤ))⁻¹) (X.R n 0) (fun h => ?_) (hC.w581873 Ω F _)).congr
      fun q hq => ?_
    · exact inv_ne_zero (zpow_ne_zero _ (T.loc.vertex L Ω F t hB X b S M hM i).2.2) (congrFun h i)
    · simp only [(cn n q hq).2, w289150.w393737, div_eq_mul_inv]
  · refine w936560 (fun q => q * M.gen X β ^ n ∈ M.ring hC β) (by simp) (fun a h => (key n a).mp h β)
      (fun a a' h h' => add_mul a a' _ ▸ add_mem h h') (fun c a hc h => ?_) hq
    rw [Algebra.smul_def, mul_assoc]
    exact mul_mem (M.w766522 hC hM.tow398337 β hc) h
  · rintro n' _ ⟨a, ha, a', ha', rfl⟩
    refine (key _ _).mpr fun β => ?_
    rw [pow_add, mul_mul_mul_comm]
    exact (M.ring hC β).mul_mem ((key _ _).mp ha β) ((key _ _).mp ha' β)

end w439130.w893729.Loc
