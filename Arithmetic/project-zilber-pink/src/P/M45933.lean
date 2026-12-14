module
public import P.M65123
public import P.M51577
public import P.M87564
public import P.M49789
public import P.M01722
import P.M17797

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017.w874671
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}
  (T : w.w874671 ω Y ζ)

def w304344 (P : Nat.Primes) : 𝓞 L := T.H + (T.m₀ : 𝓞 L) * T.u P

def w927159 (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) :=
  (((w.w293067 P (n + 1) (T.w304344 P)).val / (P : ℕ) : ℕ) : ZMod ((P : ℕ) ^ (n + 1)))

def v674267 (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) := w.w293067 P (n + 1) T.H

def v276258 (P : Nat.Primes) (n : ℕ) (l : Bool × 𝓞 L) : ℤ :=
  (((T.w927159 P n)⁻¹ * w.w293067 P (n + 1) (T.v272779 l)).val : ℤ)

def w917920 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) :
    w131897 → ZMod ((P : ℕ) ^ (n + 1)) := fun o =>
  T.w927159 P n * (T.v674267 P n)⁻¹ * w.w293067 P (n + 1) (T.U' β N' o - T.U β N' o)

def w311448 (P : Nat.Primes) (n : ℕ) (E : w131897 → ZMod ((P : ℕ) ^ n)) : w131897 → ZMod ((P : ℕ) ^ n) := fun o =>
  ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.w927159 P n * (T.v674267 P n)⁻¹) * E o

def w176595 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) : Fin 2 → w131897 → ℤ :=
  ![fun o => ((w.w293067 P (n + 1) (T.U β N' o)).val : ℤ), fun o => ((T.w917920 β N' P n o).val : ℤ)]

variable {P : Nat.Primes} {n : ℕ}

theorem w013864 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') (i : Fin 2) :
    DependsOn (T.w176595 β N' P n i) (w.w451229 Y N' : Set v642603) := by
  have hM : w704569 (T.w176595 β N' P n i) (w886509 (w.w451229 Y N')) := by
    intro a b hab
    have h0 : a (v558972 Y 0) = b (v558972 Y 0) := congrFun hab ⟨v558972 Y 0, by simp [w178017.w451229, w883580.w000129]⟩
    have h1 : a (v558972 (w.w116540 Y N') 1) = b (v558972 (w.w116540 Y N') 1) :=
      congrFun hab ⟨v558972 (w.w116540 Y N') 1, by simp [w178017.w451229, w883580.w000129]⟩
    have h2 : a (v558972 (w.w116540 Y N') 2) = b (v558972 (w.w116540 Y N') 2) :=
      congrFun hab ⟨v558972 (w.w116540 Y N') 2, by simp [w178017.w451229, w883580.w000129]⟩
    have hU : T.w365126 β N' a = T.w365126 β N' b := by simp only [w365126, v724479, h0, h1]
    have hU' : T.w246095 β N' a = T.w246095 β N' b := by simp only [w246095, v724479, h0, h2]
    have w094317 : T.U β N' a = T.U β N' b := by simp only [U, w623945, hU]
    have w144442 : T.U' β N' a = T.U' β N' b := by simp only [U', w623945, hU']
    fin_cases i
    · simp [w176595, w094317]
    · simp [w176595, w917920, w094317, w144442]
  exact w063112.w366782 (w063112.w866709 _) hM

theorem w886233 (l : Bool × 𝓞 L) :
    ((T.v276258 P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) = (T.w927159 P n)⁻¹ * w.w293067 P (n + 1) (T.v272779 l) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  simp only [v276258, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem w789059 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (o : w131897) :
    T.H * T.w249891 β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hmem : T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
    ((T.w605991 β N').choose_spec (v724479 Y 0 o) (v724479 Y 0 o) (v724479 (w.w116540 Y N') 2 o)
      (v724479 (w.w116540 Y N') 1 o)).2 rfl
  have hd := T.dvd _ hmem
  simp only [w249891, dif_pos hd]
  exact hd.choose_spec.symm

theorem w320403 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) (o : w131897) :
    T.H * (T.w174256 β N' l o - T.U β N' o) = T.v272779 l * (T.U' β N' o - T.U β N' o) := by
  have hY := T.w789059 β N' o
  rcases l with ⟨b, u⟩
  cases b
  · show T.H * (T.U β N' o + u * T.w249891 β N' o - T.U β N' o) = (T.m₀ : 𝓞 L) * u * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY
  · show T.H * (T.U' β N' o + u * T.w249891 β N' o - T.U β N' o) =
      (T.H + (T.m₀ : 𝓞 L) * u) * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY

theorem w898552 (hIn : w.w231743 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) :
    IsUnit (T.w927159 P n) ∧ w.w293067 P (n + 1) (T.w304344 P) = ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * T.w927159 P n := by
  have hS : P ∈ w.w467740 := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.w680422 hS (show 1 ≤ n + 1 by omega) (T.w304344 P)
  have h2 := w.w680422 hS (show 2 ≤ n + 1 by omega) (T.w304344 P)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1 h2
  have e1 : w.w293067 P 1 (T.w304344 P) = 0 := T.w231350 P hP
  have e2 : w.w293067 P 2 (T.w304344 P) ≠ 0 := T.w898751 P hP
  rw [← h1, ZMod.natCast_eq_zero_iff, pow_one] at e1
  rw [← h2, Ne, ZMod.natCast_eq_zero_iff] at e2
  obtain ⟨k, hk⟩ := e1
  have w370123 : (w.w293067 P (n + 1) (T.w304344 P)).val / (P : ℕ) = k := by
    rw [hk]; exact Nat.mul_div_cancel_left k hp.pos
  have w528198 : T.w927159 P n = (k : ZMod ((P : ℕ) ^ (n + 1))) := by
    unfold w927159; rw [w370123]
  refine ⟨?_, ?_⟩
  · rw [w528198, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    rintro ⟨j, rfl⟩
    apply e2
    rw [hk]
    exact ⟨j, by ring⟩
  · rw [w528198, ← ZMod.natCast_zmod_val (w.w293067 P (n + 1) (T.w304344 P)), hk, Nat.cast_mul]

theorem w663480 (hIn : w.w231743 ω) (hP : P ∈ ω.S) : IsUnit (T.v674267 P n) := by
  have hS : P ∈ w.w467740 := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.w680422 hS (show 1 ≤ n + 1 by omega) T.H
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  have hu := T.unit P hP
  rw [← h1, Ne, ZMod.natCast_eq_zero_iff, pow_one] at hu
  unfold v674267
  rw [← ZMod.natCast_zmod_val (w.w293067 P (n + 1) T.H), ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))

theorem w164992 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hIn : w.w231743 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (l : Bool × 𝓞 L) (o : w131897) :
    w.w293067 P (n + 1) (T.w174256 β N' l o) =
      w.w293067 P (n + 1) (T.U β N' o) + ((T.v276258 P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) * T.w917920 β N' P n o := by
  have hS : P ∈ w.w467740 := hIn hP
  have e1 := ZMod.inv_mul_of_unit _ (T.w898552 hIn hP hn).1
  have e2 := ZMod.inv_mul_of_unit _ (T.w663480 (n := n) hIn hP)
  have hL := congrArg (w.w834790 P hS (n + 1)) (T.w320403 β N' l o)
  simp only [map_mul, map_sub] at hL
  rw [T.w886233]
  simp only [w917920, v674267, w.w191849 hS, map_sub] at e2 ⊢
  linear_combination
    (-(w.w834790 P hS (n + 1) (T.w174256 β N' l o) - w.w834790 P hS (n + 1) (T.U β N' o)) *
        (w.w834790 P hS (n + 1) T.H)⁻¹ * w.w834790 P hS (n + 1) T.H) * e1 +
      (-(w.w834790 P hS (n + 1) (T.w174256 β N' l o) - w.w834790 P hS (n + 1) (T.U β N' o))) * e2 +
      ((T.w927159 P n)⁻¹ * T.w927159 P n * (w.w834790 P hS (n + 1) T.H)⁻¹) * hL

theorem w294785 (u : 𝓞 L) : T.v272779 (true, u + T.u P) = T.v272779 (false, u) + T.w304344 P := by
  show T.H + (T.m₀ : 𝓞 L) * (u + T.u P) = (T.m₀ : 𝓞 L) * u + (T.H + (T.m₀ : 𝓞 L) * T.u P)
  ring

theorem w669466 (hIn : w.w231743 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (u : 𝓞 L) :
    ((T.v276258 P n (true, u + T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.v276258 P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
  have e1 := ZMod.inv_mul_of_unit _ (T.w898552 hIn hP hn).1
  rw [T.w886233, T.w886233, T.w294785, map_add, (T.w898552 hIn hP hn).2]
  linear_combination ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * e1

theorem w115302 (hS : P ∈ w.w467740) (a : 𝓞 L) :
    w.ι P hS a = ZMod.castHom (dvd_pow_self (P : ℕ) (Nat.succ_ne_zero n)) (w637941 P) (w.w293067 P (n + 1) a) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.w680422 hS (show 1 ≤ n + 1 by omega) a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.w850014 P hS a, ← w.w191849 hS, ← h1, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, pow_one,
    ← CharP.cast_eq_mod (w637941 P) (P : ℕ)]

theorem w122054 (hIn : w.w231743 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (l : Bool × 𝓞 L) :
    w.ι P (hIn hP) (T.v272779 l) = (((T.w927159 P n).val : ℕ) : w637941 P) * ((T.v276258 P n l : ℤ) : w637941 P) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have e1 := ZMod.mul_inv_of_unit _ (T.w898552 hIn hP hn).1
  have hsplit : w.w293067 P (n + 1) (T.v272779 l) =
      T.w927159 P n * ((T.w927159 P n)⁻¹ * w.w293067 P (n + 1) (T.v272779 l)) := by
    linear_combination (-(w.w293067 P (n + 1) (T.v272779 l))) * e1
  rw [w115302 (n := n) (hIn hP), hsplit, map_mul, ZMod.castHom_apply, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.cast_eq_val, v276258, Int.cast_natCast]

theorem w081788 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] [NeZero ((P : ℕ) ^ n)] (hIn : w.w231743 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {τ : ℝ} {E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n)}
    (hE : w.w098394 P n τ E (T.V β N')) :
    w883580.w098394 τ ![E 0, T.w311448 P n (E 1)] (T.w176595 β N' P n) := by
  have hS : P ∈ w.w467740 := hIn hP
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hk := (T.w898552 hIn hP hn).1
  have hh := T.w663480 (n := n) hIn hP
  have hcu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.w927159 P n * (T.v674267 P n)⁻¹)) :=
    (hk.mul ⟨⟨(T.v674267 P n)⁻¹, T.v674267 P n, ZMod.inv_mul_of_unit _ hh, ZMod.mul_inv_of_unit _ hh⟩, rfl⟩).map
      (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)))
  have hcomp : ∀ a : 𝓞 L, (((w.w293067 P (n + 1) a).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.w293067 P n a := by
    intro a
    rw [Int.cast_natCast, w.w191849 hS, w.w191849 hS, w.w088361 P hS n a]
  have hy : ∀ o, (((T.w917920 β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.w927159 P n * (T.v674267 P n)⁻¹) *
        w.w293067 P n (T.U' β N' o - T.U β N' o) := by
    intro o
    rw [Int.cast_natCast, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := pow_dvd_pow (P : ℕ) (Nat.le_succ n))]
    simp only [w917920, map_mul]
    rw [w.w680422 hS (Nat.le_succ n)]
  refine ⟨w369767.w461396 hE.1 fun o o' => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, w311448]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, by rw [h1]⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, hcu.mul_left_cancel h1⟩
  · refine le_trans (w357961.w080701.v724198.w344807 ?_) (hE.2 0)
    intro o ho h0
    apply ho
    show E 0 o = (((w.w293067 P (n + 1) (T.U β N' o)).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hcomp, h0]
    rfl
  · refine le_trans (w357961.w080701.v724198.w344807 ?_) (hE.2 1)
    intro o ho h1
    apply ho
    show ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.w927159 P n * (T.v674267 P n)⁻¹) *
        E 1 o = (((T.w917920 β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hy, h1]
    rfl

end w178017.w874671

end w883580.Field.v690086
