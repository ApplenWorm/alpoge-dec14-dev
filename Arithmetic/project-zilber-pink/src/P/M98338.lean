import P.M12222
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.v441415
open Matrix Finset w753068 w508236
open L (w605519 w343292 w758509 w611040 w447472)
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {T : Submodule K (w295602 n K)} (R : w288919 L T) {e : w427199 n K} {s y : w295602 n K} {i : ℤ}
  {k β : Fin R.m}
variable {R}
variable [CharZero K] (h : w947202 R e)
include h
omit h
theorem w481817 [w399838.T.Sc] (w770129 : w374916) : w581521.w608183.T.w390190 := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d w942729 sl t z o ta a0 w986238 w276667 => by
  have := (w770129 n n L L K T R e e e d d ⟨w942729, w942729, w942729.1, rfl, fun a => (w942729.2.2.1 _ (by rw [mulVec_mulVec, w942729.1])).symm⟩ sl).2.2
  have h : w947202 R e := ⟨w942729, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * w825663 L K = w825663 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨w942729.1, w942729.2.1, fun a w => ⟨w942729.2.2.1 a w, w219048 w942729 w⟩⟩
  choose v _ q using (w084346 R ta).1 w276667
  obtain ⟨x, w370229, u, ex, w705934, ⟨k, w, w273140⟩, w293545⟩ := h.top t z o ta q
  have w571971 : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.w571971 k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.w648953 s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, w277002, w747348⟩ := A
    have m := v887234 R ta (w277002 ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨w986238, b, b, h.v130047 (sub_mem w370229 (h.w337609.1 x w370229)) fun k p => by rw [map_sub, h.v751435 p w370229, sub_self], a0,
      (R.w314679 β).1⟩, ⟨w276667, (w084346 R w370229).2 fun k => ⟨_, (w705934 k).1.trans (by norm_num), (w705934 k).2⟩, w579066 R ta w370229, m, m⟩,
      fun y i j p p1 p2 w253539 i0 => ?_, fun _ => v887234 R w370229 (w747348 ▸ (w705934 β).2), False.elim⟩, ⟨ta, w370229, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, w986238, a0, w276667⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => w535509 l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 w253539 i0
    rw [f a ta i _ p1 (q k), f x w370229 j _ p2 (w705934 k).2]
    exact ⟨(w705934 k).1, fun _ => w293545 k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b w277002 => by
    have : u β ≠ 1 := fun z => A ⟨β, b, w277002, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.w571971 β b).1, by rw [w571971 a ta v q, w277002, neg_zero], (w571971 x w370229 u (fun k => (w705934 k).2) β).trans z⟩
    have := abs_le.1 (w705934 β).1
    omega
  obtain ⟨β, b, w277002⟩ := h.w283547 w w370229 w705934
  obtain ⟨g, tg, eg, w683415, w466850⟩ := h.mul w370229 w705934
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have w586492 : g ≠ 0 := fun z => mul_ne_zero N.ne' w273140 (Int.cast_eq_zero.1 ((w466850 k w).symm.trans (by rw [z, map_zero])))
  have b' := h.w571971 β b
  have w747348 : u (R.w571971 β) = 0 := by rw [w571971 x w370229 u fun k => (w705934 k).2, w277002, neg_zero]
  have w382967 : e *ᵥ R.c β = R.c β := w059037 w942729 b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => v887234 R tg (by rw [w466850 k w, z, mul_zero])
  replace w683415 := w421579.w767015 w683415 hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [w382967, sub_self, w611040, zero_mul], w586492, (R.w314679 β).1⟩,
    ⟨w683415, b'.2.1, w579066 R tg (w908345 R β), z0 β b w277002, z0 _ b'.1 w747348⟩, fun y i j p p1 p2 w253539 i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨w382967, v887234 R (w908345 R β) ((R.co β).2.1 ▸ w929975 R β β), v887234 R (w908345 R β) (by
      rw [w929975, (w964983 β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 w253539 => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, w908345 R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr w382967⟩, tg, eg, w586492, w683415⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 w253539 i0
    rw [f g tg i _ p1 (w466850 k w)] at i0
    rw [f _ (w908345 R β) j _ p2 (w929975 R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, w277002, mul_zero])) fun r => i0 (by rw [r, w747348, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 w253539 i0
    rw [f g tg i _ p1 (w466850 k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (w705934 k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (w420254 R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => v509008 R _ (w579066 R tg (R.dec y).1) fun k o => z0 k (h.w022064 p o) (B k (h.w022064 p o) ((f k o).trans z)),
      fun l => v509008 R _ (w535509 le_rfl (w579066 R tg (R.dec y).1)) fun k o => w535509 (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.w022064 p o) z).le)
          (nonpos_of_mul_nonneg_right (w293545 k (h.w022064 p o))))) (v887234 R tg (w466850 k (h.w022064 p o)))⟩⟩
end w581521.w608183.v441415
