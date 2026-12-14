module
public import P.M65123
public import P.M87564

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w932345
open w357961 w357961.w080701 w883580.Field

private theorem w313890 {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℤ O) {q : ℕ} (x : w778835 D q) (j : D) (z : ZMod q) :
    w136914 b (x + Pi.single j z) = w136914 b x + (((x j + z).val : ℤ) - ((x j).val : ℤ)) • b j := by
  unfold w136914
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp [sub_smul]
  · intro c _ hc
    simp [Pi.single_eq_of_ne hc]
  · intro h
    exact absurd (Finset.mem_univ j) h

private theorem w563481 {q Y : ℕ} [NeZero q] (w166180 : Y ∣ q) (a z : ZMod q) (hz : Y ∣ z.val) :
    (Y : ℤ) ∣ ((a + z).val : ℤ) - (a.val : ℤ) := by
  rw [ZMod.val_add]
  have h := Nat.mod_add_div (a.val + z.val) q
  have h' : (((a.val + z.val) % q : ℕ) : ℤ) + (q : ℤ) * ((a.val + z.val) / q : ℕ) = a.val + z.val := by
    exact_mod_cast h
  have e : (((a.val + z.val) % q : ℕ) : ℤ) - (a.val : ℤ) =
      (z.val : ℤ) - (q : ℤ) * ((a.val + z.val) / q : ℕ) := by
    linarith
  rw [e]
  exact dvd_sub (Int.natCast_dvd_natCast.2 hz) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 w166180) _)

private theorem w053383 {Y N' r s : ℕ} (hr : r < Y) (hN : 0 < N') :
    (r + Y * s) % (Y * N') = r + Y * (s % N') := by
  have h := Nat.mod_add_div s N'
  have e : r + Y * s = (r + Y * (s % N')) + (Y * N') * (s / N') := by
    conv_lhs => rw [← h]
    ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have hk : s % N' + 1 ≤ N' := Nat.mod_lt s hN
  calc r + Y * (s % N') < Y + Y * (s % N') := Nat.add_lt_add_right hr _
    _ = Y * (s % N' + 1) := by ring
    _ ≤ Y * N' := Nat.mul_le_mul_left Y hk

private theorem w076174 {m N' : ℕ} [NeZero m] [NeZero N'] (c v : ZMod m) (w573381 : IsUnit v)
    (S : Finset (ZMod m)) :
    ((Finset.univ.filter fun t : ZMod N' => c + ((t.val : ℕ) : ZMod m) * v ∈ S).card : ℝ) ≤
      S.card * ((N' : ℝ) / m + 1) := by
  classical
  have hsub : (Finset.univ.filter fun t : ZMod N' => c + ((t.val : ℕ) : ZMod m) * v ∈ S) ⊆
      S.biUnion fun z => Finset.univ.filter fun t : ZMod N' => ((t.val : ℕ) : ZMod m) = (z - c) * ↑w573381.unit⁻¹ := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨_, ht, ?_⟩
    rw [add_sub_cancel_left]
    rw [mul_assoc, w573381.mul_val_inv, mul_one]
  have w313712 : ∀ z : ZMod m,
      ((Finset.univ.filter fun t : ZMod N' => ((t.val : ℕ) : ZMod m) = z).card : ℝ) ≤ (N' : ℝ) / m + 1 := by
    intro z
    have hle : (Finset.univ.filter fun t : ZMod N' => ((t.val : ℕ) : ZMod m) = z).card ≤
        (Finset.range (N' / m + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun t => t.val / m) ?_ ?_
      · intro t _
        simp only [Finset.coe_range, Set.mem_Iio]
        have := Nat.div_le_div_right (c := m) (ZMod.val_lt t).le
        omega
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
        have hxy' : x.val / m = y.val / m := hxy
        have w245098 : x.val % m = y.val % m := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hx.trans hy.symm)
        have h1 := Nat.div_add_mod x.val m
        have h2 := Nat.div_add_mod y.val m
        exact ZMod.val_injective _ (by rw [← h1, ← h2, hxy', w245098])
    rw [Finset.card_range] at hle
    have h3 : ((N' / m : ℕ) : ℝ) ≤ (N' : ℝ) / m := Nat.cast_div_le
    calc _ ≤ ((N' / m + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      _ ≤ _ := by push_cast; linarith
  calc _ ≤ ((S.biUnion fun z => Finset.univ.filter fun t : ZMod N' =>
          ((t.val : ℕ) : ZMod m) = (z - c) * ↑w573381.unit⁻¹).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ z ∈ S, ((Finset.univ.filter fun t : ZMod N' =>
          ((t.val : ℕ) : ZMod m) = (z - c) * ↑w573381.unit⁻¹).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ S, ((N' : ℝ) / m + 1) := Finset.sum_le_sum fun z _ => w313712 _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem w383167 {G : Type} [AddGroup G] [Fintype G] [DecidableEq G] (R : G → Prop)
    [DecidablePred R] (g : G) :
    (Finset.univ.filter fun t => R (t + g)).card = (Finset.univ.filter R).card := by
  refine Finset.card_bij (fun t _ => t + g) ?_ ?_ ?_
  · intro t ht
    simpa using ht
  · intro a _ b _ h
    exact add_right_cancel h
  · intro y hy
    exact ⟨y - g, by simpa using hy, by simp⟩

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}

theorem w831197 (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    [NeZero (w.w116540 Y N')] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ w.w467740) (w498202 : Y < (P : ℕ))
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] (a : ZMod Y) (s : ZMod ((P : ℕ) ^ n)) (S : Finset (ZMod ((P : ℕ) ^ n))) :
    ((Finset.univ.filter fun t : ZMod (w.w116540 Y N') =>
        w.w293067 P n (w136914 (w.v072991 β) (T.v034202 β N' (a, t))) - s ∈ S).card : ℝ) / Fintype.card (ZMod (w.w116540 Y N')) ≤
      (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  have hψ : ∀ a a' x x', w136914 (w.v072991 β) (T.v034202 β N' (a, x)) - w136914 (w.v072991 β) (T.v034202 β N' (a', x')) ∈ T.𝔞 ↔
      a = a' := (T.w605991 β N').choose_spec
  obtain ⟨j, hj⟩ := w.w084876 hP β n
  obtain ⟨C, hC⟩ : ∃ C : Finset (w778835 w.D (Y * N')),
      C = Finset.univ.filter fun x => ((T.v034202 β N').symm x).1 = a := ⟨_, rfl⟩
  have w485066 : ∀ x, x ∈ C ↔ ((T.v034202 β N').symm x).1 = a := by
    intro x
    rw [hC]
    simp
  have w402071 : ∀ x, x ∈ C ↔ w136914 (w.v072991 β) x - w136914 (w.v072991 β) (T.v034202 β N' (a, 0)) ∈ T.𝔞 := by
    intro x
    have h := hψ ((T.v034202 β N').symm x).1 a ((T.v034202 β N').symm x).2 0
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
    rw [w485066]
    exact h.symm
  have w208364 : ∀ (R : w778835 w.D (Y * N') → Prop) [DecidablePred R],
      (Finset.univ.filter fun t : ZMod (w.w116540 Y N') => R (T.v034202 β N' (a, t))).card = (C.filter R).card := by
    intro R _
    refine Finset.card_bij (fun t _ => T.v034202 β N' (a, t)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨(w485066 _).2 (by simp), ht⟩
    · intro t₁ _ t₂ _ h
      exact (Prod.mk.inj ((T.v034202 β N').injective h)).2
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hx1 := (w485066 x).1 hx.1
      have hxe : T.v034202 β N' (a, ((T.v034202 β N').symm x).2) = x := by
        rw [← hx1, Prod.mk.eta, Equiv.apply_symm_apply]
      refine ⟨((T.v034202 β N').symm x).2, ?_, hxe⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hxe]
      exact hx.2
  have w179568 : (C.card : ℝ) = w.w116540 Y N' := by
    have h := w208364 (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.card_univ, ZMod.card] at h
    exact_mod_cast h.symm
  have w703501 : ((Y : ℕ) : 𝓞 L) ∈ T.𝔞 := by
    have h := Ideal.absNorm_mem T.𝔞
    rwa [T.absNorm_eq] at h
  obtain ⟨e, he⟩ : ∃ e : ZMod N' → w778835 w.D (Y * N'),
      e = fun t => Pi.single j ((t.val * Y : ℕ) : ZMod (Y * N')) := ⟨_, rfl⟩
  have het : ∀ t, e t = Pi.single j ((t.val * Y : ℕ) : ZMod (Y * N')) := fun t => by rw [he]
  have hinv : ∀ x t, w136914 (w.v072991 β) (x + e t) - w136914 (w.v072991 β) x ∈ T.𝔞 := by
    intro x t
    rw [het, w313890, add_sub_cancel_left]
    have hd : (Y : ℤ) ∣ (((x j + ((t.val * Y : ℕ) : ZMod (Y * N'))).val : ℤ) - ((x j).val : ℤ)) := by
      apply w563481 (dvd_mul_right Y N')
      rw [ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (dvd_mul_right Y N')).2 (dvd_mul_left Y t.val)
    obtain ⟨k, hk⟩ := hd
    rw [hk, zsmul_eq_mul]
    push_cast
    exact T.𝔞.mul_mem_right _ (T.𝔞.mul_mem_right _ w703501)
  have w335100 : ∀ x t, x + e t ∈ C ↔ x ∈ C := by
    intro x t
    rw [w402071, w402071]
    constructor
    · intro h
      have h' := T.𝔞.sub_mem h (hinv x t)
      rwa [sub_sub_sub_cancel_left] at h'
    · intro h
      have h' := T.𝔞.add_mem (hinv x t) h
      rwa [sub_add_sub_cancel] at h'
  have hshift : ∀ t, (C.filter fun x => w.w293067 P n (w136914 (w.v072991 β) (x + e t)) - s ∈ S).card =
      (C.filter fun x => w.w293067 P n (w136914 (w.v072991 β) x) - s ∈ S).card := by
    intro t
    refine Finset.card_bij (fun x _ => x + e t) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨(w335100 x t).2 hx.1, hx.2⟩
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨y - e t, ?_, sub_add_cancel y (e t)⟩
      simp only [Finset.mem_filter, sub_add_cancel]
      exact ⟨(w335100 (y - e t) t).1 (by rw [sub_add_cancel]; exact hy.1), hy.2⟩
  have hsum : (N' : ℝ) * (C.filter fun x => w.w293067 P n (w136914 (w.v072991 β) x) - s ∈ S).card =
      ∑ x ∈ C, ((Finset.univ.filter fun t : ZMod N' => w.w293067 P n (w136914 (w.v072991 β) (x + e t)) - s ∈ S).card : ℝ) := by
    have h : ∑ t : ZMod N', ((C.filter fun x => w.w293067 P n (w136914 (w.v072991 β) (x + e t)) - s ∈ S).card : ℝ) =
        (N' : ℝ) * (C.filter fun x => w.w293067 P n (w136914 (w.v072991 β) x) - s ∈ S).card := by
      simp only [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← h]
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  have hcop : Nat.Coprime Y (P : ℕ) :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt (NeZero.pos Y) w498202))
  have w519093 : IsUnit ((Y : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime Y ((P : ℕ) ^ n)).2 (Nat.Coprime.pow_right n hcop)
  obtain ⟨u, hu⟩ : ∃ u, u = w.w293067 P n (w.v072991 β j) := ⟨_, rfl⟩
  obtain ⟨v, w961853⟩ : ∃ v : ZMod ((P : ℕ) ^ n), v = (Y : ZMod ((P : ℕ) ^ n)) * u := ⟨_, rfl⟩
  have w573381 : IsUnit v := by
    rw [w961853, hu]
    exact w519093.mul hj
  have w167635 : ∀ x, ((Finset.univ.filter fun t : ZMod N' => w.w293067 P n (w136914 (w.v072991 β) (x + e t)) - s ∈ S).card : ℝ) ≤
      S.card * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1) := by
    intro x
    obtain ⟨r, w125413⟩ : ∃ r, r = (x j).val % Y := ⟨_, rfl⟩
    obtain ⟨s0, w333378⟩ : ∃ s0, s0 = (x j).val / Y := ⟨_, rfl⟩
    have w447083 : (x j).val = r + Y * s0 := by
      rw [w125413, w333378]
      exact (Nat.mod_add_div _ _).symm
    have hr : r < Y := w125413 ▸ Nat.mod_lt _ (NeZero.pos Y)
    have hs0 : s0 < N' := w333378 ▸ Nat.div_lt_of_lt_mul (ZMod.val_lt _)
    obtain ⟨c0, hc0⟩ : ∃ c0 : ZMod ((P : ℕ) ^ n),
        c0 = w.w293067 P n (w136914 (w.v072991 β) x) - s - ((Y * s0 : ℕ) : ZMod ((P : ℕ) ^ n)) * u := ⟨_, rfl⟩
    have key : ∀ t : ZMod N', w.w293067 P n (w136914 (w.v072991 β) (x + e t)) - s ∈ S ↔
        c0 + (((t + (s0 : ZMod N')).val : ℕ) : ZMod ((P : ℕ) ^ n)) * v ∈ S := by
      intro t
      have w107972 : (x j + ((t.val * Y : ℕ) : ZMod (Y * N'))).val = r + Y * (t + (s0 : ZMod N')).val := by
        rw [ZMod.val_add (x j), ZMod.val_natCast, Nat.add_mod_mod, ZMod.val_add t, ZMod.val_cast_of_lt hs0, w447083,
          show r + Y * s0 + t.val * Y = r + Y * (t.val + s0) by ring]
        exact w053383 hr (NeZero.pos N')
      have hrd : w.w293067 P n (w136914 (w.v072991 β) (x + e t)) - s =
          c0 + (((t + (s0 : ZMod N')).val : ℕ) : ZMod ((P : ℕ) ^ n)) * v := by
        rw [het, w313890, map_add, map_zsmul, w107972, w447083, zsmul_eq_mul, hc0, w961853, hu]
        push_cast
        ring
      rw [hrd]
    rw [Finset.filter_congr (fun t _ => key t)]
    have h := w383167 (fun t : ZMod N' => c0 + ((t.val : ℕ) : ZMod ((P : ℕ) ^ n)) * v ∈ S)
      (s0 : ZMod N')
    rw [h]
    exact w076174 c0 v w573381 S
  have hM : (0 : ℝ) < w.w116540 Y N' := by exact_mod_cast NeZero.pos _
  have w595136 : (0 : ℝ) < N' := by exact_mod_cast NeZero.pos _
  have hm0 : (0 : ℝ) < ((P : ℕ) ^ n : ℕ) := by exact_mod_cast NeZero.pos _
  have w898539 : (S.card : ℝ) ≤ ((P : ℕ) ^ n : ℕ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card] at h
    exact_mod_cast h
  have hbound : (N' : ℝ) * (C.filter fun x => w.w293067 P n (w136914 (w.v072991 β) x) - s ∈ S).card ≤
      (w.w116540 Y N' : ℝ) * (S.card * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1)) := by
    rw [hsum]
    calc _ ≤ ∑ _x ∈ C, ((S.card : ℝ) * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1)) := Finset.sum_le_sum fun x _ => w167635 x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, w179568]
  have hF : ((Finset.univ.filter fun t : ZMod (w.w116540 Y N') =>
      w.w293067 P n (w136914 (w.v072991 β) (T.v034202 β N' (a, t))) - s ∈ S).card : ℝ) =
      (C.filter fun x => w.w293067 P n (w136914 (w.v072991 β) x) - s ∈ S).card := by
    exact_mod_cast w208364 (fun x => w.w293067 P n (w136914 (w.v072991 β) x) - s ∈ S)
  rw [hF, ZMod.card, ZMod.card, div_le_iff₀ hM]
  have w835561 : (((P : ℕ) : ℝ) ^ n) = (((P : ℕ) ^ n : ℕ) : ℝ) := by push_cast; rfl
  rw [w835561]
  generalize ((C.filter fun x => w.w293067 P n (w136914 (w.v072991 β) x) - s ∈ S).card : ℝ) = K at hbound ⊢
  generalize (((P : ℕ) ^ n : ℕ) : ℝ) = m at hbound w898539 hm0 ⊢
  generalize (S.card : ℝ) = c at hbound w898539 ⊢
  generalize (w.w116540 Y N' : ℝ) = M at hbound hM ⊢
  have w759487 : M * (c * ((N' : ℝ) / m + 1)) = (M * (c / m + c / N')) * N' := by
    field_simp
  rw [w759487] at hbound
  have h2 : K ≤ M * (c / m + c / N') := by
    rw [mul_comm] at hbound
    exact le_of_mul_le_mul_right hbound w595136
  have h3 : c / N' ≤ m / N' := div_le_div_of_nonneg_right w898539 w595136.le
  calc K ≤ M * (c / m + c / N') := h2
    _ ≤ M * (c / m + m / N') := mul_le_mul_of_nonneg_left (by linarith) hM.le
    _ = (c / m + m / N') * M := by ring

end w883580.Field.v690086.w932345
