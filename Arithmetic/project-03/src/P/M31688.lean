module
public import P.M83739
public import P.M56218
public import P.M88252
public import P.M76169
public import P.M13646
public import P.M84782

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

theorem w036914 (p : ℕ) [Fact p.Prime] [CharP F p] {w : F} (hw : w903725 k w)
    (Q : v921748 k F) {h : F} {M : ℕ} (hM : 2 ≤ M)
    (hh : Q.1 (h * w093574 k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    Q.1 (w413698 p w h * w093574 k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  have hd : w093574 k Q.u w ≠ 0 := (w646193 (w847504 Q)).1 hw
  have hp := (Fact.out : p.Prime).two_le
  by_cases h0 : h = 0
  · have : w413698 p w h = 0 := by
      have e := w301947 p hw 0 0
      rw [add_zero] at e
      rw [h0]
      linear_combination -e
    rw [this, zero_mul, map_zero]
    exact zero_le
  by_cases hc : w413698 p w h = 0
  · rw [hc, zero_mul, map_zero]
    exact zero_le
  have key := w941509 p hw Q h0 hc
  rw [w084503] at key
  rw [Q.w719894 (mul_ne_zero h0 hd), Q.v232594 h0 hd] at hh
  rw [Q.w719894 (mul_ne_zero hc hd), Q.v232594 hc hd, WithZero.exp_le_exp]
  rw [WithZero.exp_le_exp] at hh
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e1 : (-(M : ℤ)) / p ≤ (Q.v121985 h + Q.v121985 (w093574 k Q.u w)) / p := Int.ediv_le_ediv hp0 (by omega)
  have e2 : -((M : ℤ) - 1) ≤ (-(M : ℤ)) / p := by
    rw [Int.le_ediv_iff_mul_le hp0]
    have : (2 : ℤ) ≤ M := by exact_mod_cast hM
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  omega

section w216952

variable {x : F} [w523590 k k⟮x⟯] {w : k⟮x⟯} (hwK : w903725 k w) (w631577 : w903725 k (w : F))
  (b : v921748 k k⟮x⟯)

def w531698 : F →ₗ[k] k where
  toFun h := ∑ Q ∈ ((v838904.v957874 (IntermediateField.val k⟮x⟯)).w467770 b).toFinset,
      v711957 k (w : F) Q h - v711957 k w b (Algebra.trace k⟮x⟯ F h)
  map_add' h h' := by
    simp only [w484795 w631577, Finset.sum_add_distrib, map_add, w484795 hwK]
    ring
  map_smul' a h := by
    rw [← algebraMap_smul k⟮x⟯ a h, map_smul, smul_eq_mul, w544606 hwK, algebraMap_smul,
      Algebra.smul_def]
    simp only [w544606 w631577, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

theorem w649320 (h : F) : w531698 hwK w631577 b h =
    ∑ Q ∈ ((v838904.v957874 (IntermediateField.val k⟮x⟯)).w467770 b).toFinset,
      v711957 k (w : F) Q h - v711957 k w b (Algebra.trace k⟮x⟯ F h) := rfl

theorem w056659 (hb : b.v121985 w = 1) {h : F}
    (hh : ∀ Q : v921748 k F, (v838904.v957874 (IntermediateField.val k⟮x⟯)).v163401 Q = b →
      Q.1 (h * w093574 k Q.u (w : F)) ≤ 1) : w531698 hwK w631577 b h = 0 := by
  rw [w649320]
  rw [Finset.sum_eq_zero fun Q hQ => w694222 w631577 Q
    (hh Q ((v838904.w467770 _ b).mem_toFinset.1 hQ)), zero_sub, neg_eq_zero]
  refine w694222 hwK b ?_
  rw [map_mul]
  exact mul_le_one' (w217945 w hwK w631577 b hb h hh)
    (w182509 b ((b.w866371 w).1 (by omega)))

theorem w719830 (G : F) : w531698 hwK w631577 b (w093574 k (w : F) G) = 0 := by
  rw [w649320]
  rw [Finset.sum_eq_zero fun Q _ => w196754 w631577 Q G, w688954 w hwK w631577,
    w196754 hwK, sub_zero]

theorem w981872 {f : F} (hf : f ≠ 0) :
    w531698 hwK w631577 b (w093574 k (w : F) f / f) = 0 := by
  rw [w649320]
  have hN : Algebra.norm k⟮x⟯ f ≠ 0 := w320395 (v838904.v957874 (IntermediateField.val k⟮x⟯)) hf
  have w573381 : b.v121985 (Algebra.norm k⟮x⟯ f) = _ := w164565 (v838904.v957874 (IntermediateField.val k⟮x⟯)) b f
  rw [Finset.sum_congr rfl fun Q _ => w428978 w631577 Q hf, w751815 w hwK w631577 hf,
    w428978 hwK b hN, sub_eq_zero, w573381]
  push_cast
  rfl

theorem w200658 (p : ℕ) [Fact p.Prime] [CharP F p] (hx : w903725 k x) (h : F) :
    w531698 hwK w631577 b h = w531698 hwK w631577 b (w413698 p (w : F) h) ^ p := by
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  rw [w649320, w649320]
  rw [sub_pow_char, sum_pow_char, w782097 p hx w hwK w631577,
    w782417 p hwK]
  simp only [w782417 p w631577]

theorem w230498 (hx : w903725 k x) (hb : b.v121985 w = 1) :
    ∀ (M : ℕ) (h : F), (∀ Q : v921748 k F, (v838904.v957874 (IntermediateField.val k⟮x⟯)).v163401 Q = b →
      Q.1 (h * w093574 k Q.u (w : F)) ≤ WithZero.exp (M : ℤ)) → w531698 hwK w631577 b h = 0
  | 0, h, hh => w056659 hwK w631577 b hb fun Q hQ => by
      simpa using hh Q hQ
  | 1, h, hh => by
      have hS := fun Q => ((v838904.v957874 (IntermediateField.val k⟮x⟯)).w467770 b).mem_toFinset (a := Q)
      obtain ⟨f, a, hf, hreg⟩ := w298534 w631577
        ((v838904.v957874 (IntermediateField.val k⟮x⟯)).w467770 b).toFinset (h := h) fun Q hQ => by
          simpa using hh Q ((hS Q).1 hQ)
      have := w056659 hwK w631577 b hb fun Q hQ => hreg Q ((hS Q).2 hQ)
      rw [map_sub, map_sum, sub_eq_zero] at this
      rw [this]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      rw [← Algebra.smul_def, map_smul, w981872 hwK w631577 b (hf Q hQ), smul_zero]
  | M + 2, h, hh => by
      have hS := fun Q => ((v838904.v957874 (IntermediateField.val k⟮x⟯)).w467770 b).mem_toFinset (a := Q)
      have e : ((M + 2 : ℕ) : ℤ) - 1 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      by_cases hk : ((M + 2 - 1 : ℕ) : k) ≠ 0
      · obtain ⟨G, hG⟩ := w655412 w631577
          ((v838904.v957874 (IntermediateField.val k⟮x⟯)).w467770 b).toFinset (M := M + 2) (by omega)
          hk fun Q hQ => hh Q ((hS Q).1 hQ)
        have := w230498 hx hb (M + 1) (h - w093574 k (w : F) G)
          fun Q hQ => e ▸ hG Q ((hS Q).2 hQ)
        rwa [map_sub, w719830, sub_zero] at this
      · push Not at hk
        have hp0 : ringChar k ≠ 0 := fun e0 => by
          have := (CharP.cast_eq_zero_iff k (ringChar k) (M + 2 - 1)).1 hk
          rw [e0, zero_dvd_iff] at this
          omega
        have hpp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hp0
        have : Fact (ringChar k).Prime := ⟨hpp⟩
        have : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap k F).injective _
        rw [w200658 hwK w631577 b (ringChar k) hx h,
          w230498 hx hb (M + 1) _ fun Q hQ =>
            e ▸ w036914 (ringChar k) w631577 Q (M := M + 2) (by omega) (hh Q hQ),
          zero_pow hpp.ne_zero]

end w216952

theorem w911249 {x : F} (hx : w903725 k x)
    [w523590 k k⟮x⟯] (w : k⟮x⟯) (hwK : w903725 k w) (w631577 : w903725 k (w : F)) (b : v921748 k k⟮x⟯)
    (hb : b.v121985 w = 1) (h : F) :
    ∑ᶠ (Q : v921748 k F) (_ : (v838904.v957874 (IntermediateField.val k⟮x⟯)).v163401 Q = b),
      v711957 k (w : F) Q h = v711957 k w b (Algebra.trace k⟮x⟯ F h) := by
  rw [w408246 (v838904.v957874 (IntermediateField.val k⟮x⟯)) b fun Q => v711957 k (w : F) Q h]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ Q ∈ ((v838904.v957874 (IntermediateField.val k⟮x⟯)).w467770 b).toFinset,
      Q.1 (h * w093574 k Q.u (w : F)) ≤ WithZero.exp (M : ℤ) := by
    refine ⟨((v838904.v957874 (IntermediateField.val k⟮x⟯)).w467770 b).toFinset.sup
      fun Q => (-Q.v121985 (h * w093574 k Q.u (w : F))).toNat, fun Q hQ => ?_⟩
    by_cases h0 : h * w093574 k Q.u (w : F) = 0
    · rw [h0, map_zero]
      exact zero_le
    rw [Q.w719894 h0, WithZero.exp_le_exp]
    have h1 := Finset.le_sup (f := fun Q : v921748 k F => (-Q.v121985 (h * w093574 k Q.u (w : F))).toNat) hQ
    have h2 := Int.self_le_toNat (-Q.v121985 (h * w093574 k Q.u (w : F)))
    omega
  have := w230498 hwK w631577 b hx hb M h fun Q hQ =>
    hM Q (((v838904.v957874 (IntermediateField.val k⟮x⟯)).w467770 b).mem_toFinset.2 hQ)
  rwa [w649320, sub_eq_zero] at this

end w655421
