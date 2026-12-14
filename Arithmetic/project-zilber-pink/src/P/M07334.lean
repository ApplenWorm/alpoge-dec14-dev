module
public import P.M45933
public import P.M80765
public import P.M87564
public import P.M59972
public import P.M28145

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

def w418732 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : 𝓞 L := ∑ c, (((j c : ℕ) + 1 : ℕ) : ℤ) • w.v072991 β c

def w716396 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (θ : Bool × (w.D → Fin H')) : Bool × 𝓞 L := (θ.1, w.w418732 β θ.2)

def w967804 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (false, w.w418732 β j)

end w178017

namespace w178017.w874671
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}
  (T : w.w874671 ω Y ζ)

def w900871 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (true, w.w418732 β j + T.u P)

def w677112 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) : Finset (ZMod P) :=
  Finset.univ.image fun θ : Bool × (w.D → Fin H') => ((T.v276258 P n (w.w716396 β θ) : ℤ) : ZMod P)

theorem w040106 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : (T.w677112 β P n H').card + k ≤ (P : ℕ)) :
    ∃ N' : Finset (ZMod P), N'.card = k ∧ Disjoint N' (T.w677112 β P n H') := by
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hc : k ≤ (Finset.univ \ T.w677112 β P n H').card := by
    rw [Finset.card_univ_diff, ZMod.card]
    omega
  obtain ⟨N', w884834, w761541⟩ := Finset.exists_subset_card_eq hc
  exact ⟨N', w761541, Finset.disjoint_left.2 fun x hx hm => (Finset.mem_sdiff.1 (w884834 hx)).2 hm⟩

open Classical in
def w440205 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ) : Finset (ZMod P) :=
  if h : (T.w677112 β P n H').card + k ≤ (P : ℕ) then (T.w040106 β P n H' k h).choose else ∅

theorem w610745 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) :
    (T.w677112 β P n H').card ≤ 2 * H' ^ Fintype.card w.D := by
  unfold w677112
  refine Finset.card_image_le.trans ?_
  simp

theorem w555492 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : 2 * H' ^ Fintype.card w.D + k ≤ (P : ℕ)) :
    (T.w440205 β P n H' k).card = k ∧
      ∀ θ : Bool × (w.D → Fin H'), ((T.v276258 P n (w.w716396 β θ) : ℤ) : ZMod P) ∉ T.w440205 β P n H' k := by
  have h' : (T.w677112 β P n H').card + k ≤ (P : ℕ) := by
    have := T.w610745 β P n H'
    omega
  have hoff : T.w440205 β P n H' k = (T.w040106 β P n H' k h').choose := by
    unfold w440205
    rw [dif_pos h']
  obtain ⟨h1, h2⟩ := (T.w040106 β P n H' k h').choose_spec
  refine ⟨by rw [hoff]; exact h1, fun θ hθ => ?_⟩
  rw [hoff] at hθ
  have hm : ((T.v276258 P n (w.w716396 β θ) : ℤ) : ZMod P) ∈ T.w677112 β P n H' := by
    unfold w677112
    exact Finset.mem_image.2 ⟨θ, Finset.mem_univ _, rfl⟩
  exact Finset.disjoint_left.1 h2 hθ hm

theorem w018557 (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hIn : w.w231743 ω) (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc : w.w809109 ^ 10 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) (w837062 : 1 ≤ w.w481891 Y S) (f : Bool × 𝓞 L → ℝ) (C : ℝ)
    (hf : ∀ l, |f l| ≤ C) :
    𝔼 θ : Bool × (w.D → Fin (w.w481891 Y S)), f (w.w716396 β θ) ≤
      𝔼 j : w.D → Fin (w.w481891 Y S), (f (w.w967804 β j) + f (T.w900871 β P j)) / 2 + C * w.w190365 Y S := by
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.v072991 β).index_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf (true, 0))
  have hc0 : 0 ≤ w.w809109 := by linarith [w.w949725.hundred]
  have hr0 : 0 ≤ w.w962793 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold w178017.w190365
  set H' := w.w481891 Y S with w155154
  have w128272 : (1 : ℝ) ≤ H' := by exact_mod_cast w837062
  have w231329 : (0 : ℝ) < H' := by linarith
  set t : w.D → ℤ := fun c => (w.v072991 β).repr (T.u P) c with ht
  set g : (w.D → ℤ) → ℝ := fun x => f (true, ∑ c, (x c + 1) • w.v072991 β c) with hg
  have e1 : ∀ j : w.D → Fin H', f (true, w.w418732 β j) = g (fun c => (j c : ℤ)) := by
    intro j
    simp only [hg, w178017.w418732]
    congr 2
  have e2 : ∀ j : w.D → Fin H', f (T.w900871 β P j) = g (fun c => (j c : ℤ) + t c) := by
    intro j
    simp only [hg, w178017.w874671.w900871, w178017.w418732]
    congr 2
    conv_lhs => rw [← (w.v072991 β).sum_repr (T.u P)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_smul]
    congr 1
    simp only [ht]
    push_cast
    ring
  have w046396 := w065411.w353081 H' g (fun x => hf _) t
  have hT : ∑ c, |(t c : ℝ)| ≤ Fintype.card w.D * (w.w809109 * (S⁻¹ ^ 300 * w.w962793 Y)) := by
    have hu := T.w342745 P hP
    have hzr : ζ * w.w962793 Y ≤ S⁻¹ ^ 300 * w.w962793 Y := mul_le_mul_of_nonneg_right hζ hr0
    calc ∑ c, |(t c : ℝ)| ≤ ∑ _c : w.D, w.w809109 * (S⁻¹ ^ 300 * w.w962793 Y) := by
          apply Finset.sum_le_sum
          intro c _
          exact ((w.w949725.house β (T.u P)).1 c).trans (mul_le_mul_of_nonneg_left (hu.trans hzr) hc0)
      _ = _ := by simp
  have hL : 𝔼 θ : Bool × (w.D → Fin H'), f (w.w716396 β θ) =
      (∑ j : w.D → Fin H', g (fun c => (j c : ℤ)) + ∑ j : w.D → Fin H', f (w.w967804 β j)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [w178017.w716396, w178017.w967804, e1, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hR : 𝔼 j : w.D → Fin H', (f (w.w967804 β j) + f (T.w900871 β P j)) / 2 =
      (∑ j : w.D → Fin H', f (w.w967804 β j) + ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [e2, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [hL, hR]
  set A := ∑ j : w.D → Fin H', f (w.w967804 β j)
  set B := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ))
  set B' := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)
  set M := (H' : ℝ) ^ (Fintype.card w.D - 1)
  set w687485 := ∑ c, |(t c : ℝ)|
  have hN : (H' : ℝ) ^ Fintype.card w.D = H' * M := by
    rw [← pow_succ']
    congr 1
    omega
  have hM : 0 < M := by positivity
  have habs : B - B' ≤ 2 * C * w687485 * M := (le_abs_self _).trans w046396
  rw [hN]
  have key : (B + A) / (2 * (H' * M)) - (A + B') / (2 * (H' * M)) = (B - B') / (2 * (H' * M)) := by ring
  have w475049 : (B - B') / (2 * (H' * M)) ≤ C * w687485 / H' := by
    rw [div_le_div_iff₀ (by positivity) w231329]
    have := mul_le_mul_of_nonneg_right habs w231329.le
    nlinarith
  have w303567 : C * w687485 / H' ≤ C * ((Fintype.card w.D : ℝ) * w.w809109 * S⁻¹ ^ 300 * w.w962793 Y / H') := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    apply div_le_div_of_nonneg_right _ w231329.le
    linarith [hT]
  linarith

private theorem w063151 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.v072991 β).repr (w.w418732 β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  unfold w178017.w418732
  exact congrFun ((w.v072991 β).repr_sum_self _) c

open Classical in
theorem w034677 (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n H' : ℕ} (hIn : w.w231743 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (w837062 : 1 ≤ H') (hc : 1 ≤ w.w809109) (w767865 : (2 * w.w809109 ^ 3 * H') ^ Fintype.card w.D < P) (c : ZMod P) :
    ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') => ((T.v276258 P n (w.w716396 β θ) : ℤ) : ZMod P) = c).card : ℝ) /
      Fintype.card (Bool × (w.D → Fin H')) ≤ 1 / H' := by
  have w572634 : P ∈ w.w467740 := hIn hP
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.v072991 β).index_nonempty
  have w128272 : (1 : ℝ) ≤ H' := by exact_mod_cast w837062
  have hc3 : 1 ≤ w.w809109 ^ 3 := one_le_pow₀ hc
  have hcc : w.w809109 ≤ w.w809109 ^ 3 := le_self_pow₀ hc (by norm_num)
  have hbase : (1 : ℝ) ≤ 2 * w.w809109 ^ 3 * H' := by nlinarith
  have w442655 : 2 * w.w809109 ^ 3 * H' ≤ (2 * w.w809109 ^ 3 * H') ^ Fintype.card w.D := le_self_pow₀ hbase (by omega)
  have w856557 : (T.m₀ : ℝ) < (P : ℕ) := by
    have : w.w809109 ≤ 2 * w.w809109 ^ 3 * H' := by nlinarith
    linarith [T.w037656]
  have key : ∀ (b : Bool) (j j' : w.D → Fin H'),
      ((T.v276258 P n (w.w716396 β (b, j)) : ℤ) : ZMod P) = ((T.v276258 P n (w.w716396 β (b, j')) : ℤ) : ZMod P) → j = j' := by
    intro b j j' w005232
    have hι : w.ι P w572634 (T.v272779 (w.w716396 β (b, j))) = w.ι P w572634 (T.v272779 (w.w716396 β (b, j'))) := by
      rw [T.w122054 hIn hP hn, T.w122054 hIn hP hn]
      congr 1
      have := congrArg (algebraMap (ZMod (P : ℕ)) (w637941 P)) w005232
      simpa only [map_intCast] using this
    have w925635 : T.v272779 (w.w716396 β (b, j)) - T.v272779 (w.w716396 β (b, j')) =
        (T.m₀ : 𝓞 L) * (w.w418732 β j - w.w418732 β j') := by
      cases b <;> simp only [w178017.w874671.v272779, w178017.w716396, if_true, if_false, Bool.false_eq_true] <;> ring
    have hm : w.ι P w572634 ((T.m₀ : 𝓞 L) * (w.w418732 β j - w.w418732 β j')) = 0 := by
      rw [← w925635, map_sub, hι, sub_self]
    have hx : w.w293067 P 1 (w.w418732 β j - w.w418732 β j') = 0 := by
      rw [map_mul] at hm
      rcases mul_eq_zero.1 hm with h | h
      · exfalso
        rw [w.v420115 w572634, w.w541811 w572634] at h
        have w672845 := (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) T.m₀).1 h
        rw [pow_one] at w672845
        have := Nat.le_of_dvd T.w373998 w672845
        have : ((P : ℕ) : ℝ) ≤ T.m₀ := by exact_mod_cast this
        linarith
      · exact (w.v420115 w572634 _).1 h
    by_contra w713276
    have hx0 : w.w418732 β j - w.w418732 β j' ≠ 0 := by
      intro h0
      apply w713276
      funext c
      apply Fin.ext
      have := congrArg (fun v => (w.v072991 β).repr v c) h0
      simp only [map_sub, Finsupp.sub_apply, w063151, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hdvd := w.w250257 w572634 hx
    have w510773 : Algebra.norm ℤ (w.w418732 β j - w.w418732 β j') ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
    have w704251 : ((P : ℕ) : ℝ) ≤ Ideal.absNorm (Ideal.span {w.w418732 β j - w.w418732 β j'}) := by
      rw [Ideal.absNorm_span_singleton]
      have := Int.natAbs_le_of_dvd_ne_zero hdvd w510773
      rw [Int.natAbs_natCast] at this
      exact_mod_cast this
    have w639332 : ∀ c, |(((w.v072991 β).repr (w.w418732 β j - w.w418732 β j') c : ℤ) : ℝ)| ≤ H' := by
      intro c
      rw [map_sub, Finsupp.sub_apply, w063151, w063151]
      have h1 : ((j c : ℕ) : ℝ) < H' := by exact_mod_cast (j c).isLt
      have h2 : ((j' c : ℕ) : ℝ) < H' := by exact_mod_cast (j' c).isLt
      have h3 : (0 : ℝ) ≤ ((j c : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ ((j' c : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      push_cast
      constructor <;> linarith
    have hsum : ∑ c, |(((w.v072991 β).repr (w.w418732 β j - w.w418732 β j') c : ℤ) : ℝ)| ≤ w.w809109 * H' := by
      calc ∑ c, |(((w.v072991 β).repr (w.w418732 β j - w.w418732 β j') c : ℤ) : ℝ)| ≤ ∑ _c : w.D, (H' : ℝ) :=
            Finset.sum_le_sum fun c _ => w639332 c
        _ = (Fintype.card w.D : ℝ) * H' := by simp
        _ ≤ w.w809109 * H' := mul_le_mul_of_nonneg_right w.w949725.w242273 (by linarith)
    have w115161 : NumberField.house ((w.w418732 β j - w.w418732 β j' : 𝓞 L) : L) ≤ 2 * w.w809109 ^ 3 * H' := by
      have h1 := (w.w949725.house β (w.w418732 β j - w.w418732 β j')).2
      have h2 : w.w809109 * ∑ c, |(((w.v072991 β).repr (w.w418732 β j - w.w418732 β j') c : ℤ) : ℝ)| ≤ w.w809109 * (w.w809109 * H') :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
      have h3 : w.w809109 * (w.w809109 * H') ≤ 2 * w.w809109 ^ 3 * H' := by nlinarith
      linarith
    have w462571 := pow_le_pow_left₀ (NumberField.house_nonneg _) w115161 (Fintype.card w.D)
    have hN := w634323 (w.v072991 β) (w.w418732 β j - w.w418732 β j')
    linarith
  have hcard : (Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.v276258 P n (w.w716396 β θ) : ℤ) : ZMod P) = c).card ≤ 2 := by
    have w456038 : ∀ b : Bool, ∑ j : w.D → Fin H',
        (if ((T.v276258 P n (w.w716396 β (b, j)) : ℤ) : ZMod P) = c then 1 else 0) ≤ 1 := by
      intro b
      rw [← Finset.card_filter, Finset.card_le_one]
      intro j hj j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      exact key b j j' (hj.trans hj'.symm)
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have := w456038 true
    have := w456038 false
    omega
  have w462571 : (H' : ℝ) ≤ (H' : ℝ) ^ Fintype.card w.D := le_self_pow₀ w128272 (by omega)
  have h2 : ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.v276258 P n (w.w716396 β θ) : ℤ) : ZMod P) = c).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  nlinarith

end w178017.w874671

end w883580.Field.v690086
