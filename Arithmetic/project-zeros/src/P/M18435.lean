module

public import P.M24752
import P.M17583
import P.M16892
import P.M81169
import P.M89781
import P.M67268
import P.M74183
import P.M68071
import P.M84161
import P.M28661
import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w576755

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466

theorem w352188 {Q a b : ℕ} (hb : b < Q) : (a * Q + b) / Q = a ∧ (a * Q + b) % Q = b := by
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem w199174 {q₀ m k : ℕ} [NeZero q₀] (w062960 : m ≤ k) (c : ZMod (q₀ ^ k)) {x : ℕ} (hx : x < q₀ ^ m) :
    c.val / q₀ ^ m * q₀ ^ m + x < q₀ ^ k := by
  have hN : q₀ ^ k = q₀ ^ (k - m) * q₀ ^ m := by rw [← pow_add, Nat.sub_add_cancel w062960]
  have hV : c.val / q₀ ^ m < q₀ ^ (k - m) :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt c) (by rw [hN, mul_comm]))
  calc c.val / q₀ ^ m * q₀ ^ m + x < c.val / q₀ ^ m * q₀ ^ m + q₀ ^ m := Nat.add_lt_add_left hx _
    _ = (c.val / q₀ ^ m + 1) * q₀ ^ m := by ring
    _ ≤ q₀ ^ (k - m) * q₀ ^ m := Nat.mul_le_mul_right _ hV
    _ = q₀ ^ k := hN.symm

def low (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) : ZMod (q₀ ^ m) := (c.val : ZMod (q₀ ^ m))

def top (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) : ZMod (q₀ ^ k) :=
  ((c.val / q₀ ^ m * q₀ ^ m + x.val : ℕ) : ZMod (q₀ ^ k))

section Digits

variable {q₀ m k : ℕ} [NeZero q₀]

theorem w088920 (c : ZMod (q₀ ^ k)) : (low q₀ m k c).val = c.val % q₀ ^ m := by
  unfold low; rw [ZMod.val_natCast]

theorem w819279 (w062960 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val = c.val / q₀ ^ m * q₀ ^ m + x.val := by
  unfold top; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (w199174 w062960 c (ZMod.val_lt x))]

theorem w242246 (w062960 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val / q₀ ^ m = c.val / q₀ ^ m := by
  rw [w819279 w062960]; exact (w352188 (ZMod.val_lt x)).1

theorem w827371 (w062960 : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val % q₀ ^ m = x.val := by
  rw [w819279 w062960]; exact (w352188 (ZMod.val_lt x)).2

theorem w156561 (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    top q₀ m k c x + (((low q₀ m k c).val : ℤ) : ZMod (q₀ ^ k)) = c + (x.val : ZMod (q₀ ^ k)) := by
  rw [w088920, Int.cast_natCast]
  unfold top
  rw [← Nat.cast_add]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  rw [← Nat.cast_add]
  congr 1
  rw [Nat.add_right_comm, Nat.div_add_mod']

theorem w188458 (w062960 : m ≤ k) :
    Function.Injective fun p : ZMod (q₀ ^ k) × ZMod (q₀ ^ m) => (top q₀ m k p.1 p.2, low q₀ m k p.1) := by
  rintro ⟨c, x⟩ ⟨c', x'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := congrArg ZMod.val h1
  have e2 : c.val % q₀ ^ m = c'.val % q₀ ^ m := by
    rw [← w088920, ← w088920, h2]
  have w157548 : c.val / q₀ ^ m = c'.val / q₀ ^ m := by
    rw [← w242246 w062960 c x, ← w242246 w062960 c' x', e1]
  have hc : c.val = c'.val :=
    calc c.val = c.val / q₀ ^ m * q₀ ^ m + c.val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
      _ = c'.val / q₀ ^ m * q₀ ^ m + c'.val % q₀ ^ m := by rw [w157548, e2]
      _ = c'.val := Nat.div_add_mod' _ _
  have hx : x.val = x'.val := by
    rw [← w827371 w062960 c x, ← w827371 w062960 c' x', e1]
  exact Prod.ext (ZMod.val_injective _ hc) (ZMod.val_injective _ hx)

end Digits

theorem w450801 (w : w883580.w178017) {sc : w816080} {q₀ m k : ℕ} [NeZero q₀] (w062960 : m ≤ k)
    {a η : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc (q₀ ^ k) a) (J' : w.w514595 sc (q₀ ^ k) η)
    (hle : ∀ j μ, a j μ ≤ η j μ) (w046396 : 4 * (q₀ : ℝ) ^ m ≤ sc.τ * (q₀ : ℝ) ^ k) {ε₀ : ℝ}
    (w346592 : ∀ X : w131897 → ZMod (q₀ ^ k), w369767 X →
      w530770 (J'.Y X) (w851296 w.A.tow058570 fun o => (X o).val / q₀ ^ m) ≤ ε₀)
    {M : w131897 → ZMod (q₀ ^ k)} {X₀ : w131897 → ZMod (q₀ ^ m)} (w754126 : w369767 (v908891 M X₀)) :
    w530770 (J.Y fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))) (w851296 w.A.tow058570 M) ≤
      ε₀ + 1000 * sc.e * sc.T + 50 * sc.e * Real.sqrt sc.T := by
  classical
  set L := fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))
  set r : w131897 → ZMod (q₀ ^ m) := fun o => low q₀ m k (M o)
  set L₀ : w131897 → ZMod (q₀ ^ k) := fun o => top q₀ m k (M o) (X₀ o)
  set V : w131897 → ℕ := fun o => (L₀ o).val / q₀ ^ m
  have w344452 : w369767 M := w812984 w754126
  have hML : Loc M := w344452.1
  have w286148 : w369767 (v908891 L₀ r) :=
    w523873 w754126 (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (w188458 w062960)))
  obtain ⟨w537266, w640354, hind⟩ := w250976.mp w286148
  have w975158 : Loc r := w640354.1
  have hrM : w704569 r M := fun ω ω' h => by
    show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h]
  have w470749 : w704569 V L₀ := fun ω ω' h => by
    show (L₀ ω).val / q₀ ^ m = (L₀ ω').val / q₀ ^ m; rw [h]
  have w403742 : Loc V := Loc.w966344 w537266.1 w470749
  have w034485 : ∀ o, V o = (M o).val / q₀ ^ m := fun o => w242246 w062960 (M o) (X₀ o)
  have hN : Real.log ((q₀ ^ k : ℕ) : ℝ) ≤ sc.T := J.w221366
  have w534046 : H M = Real.log ((q₀ ^ k : ℕ) : ℝ) := by rw [w344452.H, ZMod.card]
  have w091241 : H r ≤ sc.G := le_trans (w899499 hML hrM) (by rw [w534046]; exact hN.trans sc.w935568)
  have w760078 : H V ≤ sc.T := le_trans (w899499 w537266.1 w470749) (by rw [w537266.H, ZMod.card]; exact hN)
  have w715728 : w225675 (w851296 w.A.tow058570 M) ≤ √sc.T := by
    rw [← Real.sqrt_sq (w603083 _), w761826 hML, w534046]; exact Real.sqrt_le_sqrt hN
  have h1 := w903466.w828581 (w851296 w.A.tow058570 M) (w851296 w.A.tow058570 r) (J.Y L)
  have h2 : w530770 (w851296 w.A.tow058570 M) (w851296 w.A.tow058570 r) = H r := w040912 hML hrM
  let w568087 : ZMod (q₀ ^ m) → ℤ := fun c => (c.val : ℤ)
  have hκ : ∀ c, |((w568087 c : ℤ) : ℝ)| ≤ sc.τ * ((q₀ ^ k : ℕ) : ℝ) / 4 := by
    intro c
    have hc : (c.val : ℝ) < (q₀ : ℝ) ^ m := by exact_mod_cast ZMod.val_lt c
    show |((c.val : ℤ) : ℝ)| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    linarith
  have w800729 := w178017.w514595.w511651 w J w537266 w975158 hind w091241 w568087 hκ
  have w102878 : v156606 L₀ (w568087 ∘ r) = L := by
    funext o; exact w156561 (M o) (X₀ o)
  rw [w102878] at w800729
  have h3 := w903466.w366186 (w851296 w.A.tow058570 M) (w851296 w.A.tow058570 r ⊞₂ J.Y L)
    (w851296 w.A.tow058570 r ⊞₂ J.Y L₀)
  have h4 : dist (w851296 w.A.tow058570 r ⊞₂ J.Y L) (w851296 w.A.tow058570 r ⊞₂ J.Y L₀) ≤ 50 * sc.e := by
    rw [w661912 (w851296 w.A.tow058570 r), w661912 (w851296 w.A.tow058570 r)]; exact w800729
  have w728137 : w225675 (w851296 w.A.tow058570 M) *
      dist (w851296 w.A.tow058570 r ⊞₂ J.Y L) (w851296 w.A.tow058570 r ⊞₂ J.Y L₀) ≤ √sc.T * (50 * sc.e) :=
    mul_le_mul w715728 h4 dist_nonneg (Real.sqrt_nonneg _)
  have w433663 : Indep r V := hind.symm.mono (w656511 r) w470749
  have w630093 : w851296 w.A.tow058570 M = w851296 w.A.tow058570 r ⊞₂ w851296 w.A.tow058570 V := by
    rw [← (w878789 w433663).1]
    refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h' : r ω = r ω' ∧ V ω = V ω' := Prod.mk.inj h
      have e1 : (M ω).val % q₀ ^ m = (M ω').val % q₀ ^ m :=
        (w088920 (M ω)).symm.trans ((congrArg ZMod.val h'.1).trans (w088920 (M ω')))
      have e2 : (M ω).val / q₀ ^ m = (M ω').val / q₀ ^ m := (w034485 ω).symm.trans (h'.2.trans (w034485 ω'))
      refine ZMod.val_injective _ ?_
      calc (M ω).val = (M ω).val / q₀ ^ m * q₀ ^ m + (M ω).val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
        _ = (M ω').val / q₀ ^ m * q₀ ^ m + (M ω').val % q₀ ^ m := by rw [e1, e2]
        _ = (M ω').val := Nat.div_add_mod' _ _
    · show (r ω, V ω) = (r ω', V ω')
      rw [Prod.mk.injEq]
      exact ⟨by show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h], by rw [w034485, w034485, h]⟩
  have w815496 := (w368836.w375557 (W := w.A.tow058570) hind.symm (w386961 w975158) (w866599 w975158)
    (v050344.mono (w866599 w403742) w470749) (J.fix L₀ w537266) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul] at w815496
  rw [w761826 w975158] at w815496
  have h5 : w530770 (w851296 w.A.tow058570 M) (w851296 w.A.tow058570 r ⊞₂ J.Y L₀) =
      H r + w530770 (J.Y L₀) (w851296 w.A.tow058570 V) := by
    rw [w630093, w044525 (J.Y L₀)]
    linarith [w815496]
  have hmono := w920300.v476208.w443139 w J J' hle w537266 w403742 w760078
  have hf : w530770 (J'.Y L₀) (w851296 w.A.tow058570 V) ≤ ε₀ := w346592 L₀ w537266
  rw [w044525]
  linarith [(abs_sub_le_iff.mp h3).1]

end w920300.v476208.w576755
