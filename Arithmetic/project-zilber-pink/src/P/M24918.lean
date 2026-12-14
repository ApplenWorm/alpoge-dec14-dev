module

public import P.M91343

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.w961856
open w357961 w903466 w357961.w080701 w731463

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w996979 {D a b x y : ℕ} (hD : 0 < D) (hx : x < D) (hy : y < D)
    (h : a * D + x = b * D + y) : a = b ∧ x = y := by
  have h1 : (a * D + x) / D = (b * D + y) / D := by rw [h]
  have h2 : (a * D + x) % D = (b * D + y) % D := by rw [h]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * D), Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * D), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

theorem w583152 {D m a x : ℕ} (ha : a < m) (hx : x < D) : a * D + x < D * m := by
  have h1 : (a + 1) * D ≤ m * D := Nat.mul_le_mul_right D ha
  nlinarith

theorem w048889 {n a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem w514835 {h : ℕ} {D w166199 : σ → ℕ} [NeZero h] [∀ α, NeZero (D α)] [∀ α, NeZero (w166199 α)]
    [∀ α, NeZero (D α * h ^ 2)] {U : w131897 → ∀ α, ZMod (w166199 α)} {V₀ : w131897 → ∀ _ : σ, ZMod (h ^ 2)}
    {w391041 : w131897 → ∀ _ : σ, ZMod h} {L : w131897 → ∀ α, ZMod (D α)} (hG : w369767 (v908891 U (v908891 V₀ (v908891 w391041 L)))) :
    w369767 fun ω α => (((V₀ ω α + (((w391041 ω α).val : ℕ) : ZMod (h ^ 2))).val * D α + (L ω α).val : ℕ) :
      ZMod (D α * h ^ 2)) := by
  let f : ((∀ α, ZMod (w166199 α)) × ((∀ _ : σ, ZMod (h ^ 2)) × ((∀ _ : σ, ZMod h) × (∀ α, ZMod (D α))))) →
      (∀ α, ZMod (D α * h ^ 2)) × ((∀ α, ZMod (w166199 α)) × (∀ _ : σ, ZMod h)) := fun p =>
    (fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (h ^ 2))).val * D α + (p.2.2.2 α).val : ℕ) :
      ZMod (D α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, w502788⟩ := he
      subst hu w502788
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have := w048889 (w583152 (ZMod.val_lt _) (l α).val_lt)
          (w583152 (ZMod.val_lt _) (l' α).val_lt) e1
        obtain ⟨h1, h2⟩ := w996979 hD (l α).val_lt (l' α).val_lt this
        exact ⟨add_right_cancel (ZMod.val_injective _ h1), ZMod.val_injective _ h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => (key α).1, trivial, funext fun α => (key α).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have := w063112.w812984 (w063112.w523873 hG (Equiv.ofBijective f hf))
  exact this

theorem w173672 {n : ℕ} [NeZero n] {E : w131897 → ZMod n} (hE : w369767 E) (c : ℕ) :
    v780494 (fun ω => (E ω).val < c) ≤ (c : ℝ) / n := by
  classical
  rw [w063112.w134808 hE (fun u => u.val < c), w932335.v780494, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => u.val < c).card ≤ (Finset.range c).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simpa using hu
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Finset.card_range] at hcard
  have h' : ((Finset.univ.filter fun u : ZMod n => u.val < c).card : ℝ) ≤ c := by exact_mod_cast hcard
  convert h'

theorem w112160 {n : ℕ} [NeZero n] {E : w131897 → ZMod n} (hE : w369767 E) (c : ℕ) :
    v780494 (fun ω => n ≤ (E ω).val + c) ≤ (c : ℝ) / n := by
  classical
  rw [w063112.w134808 hE (fun u => n ≤ u.val + c), w932335.v780494, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card ≤ (Finset.Ico (n - c) n).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, u.val_lt⟩
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Nat.card_Ico] at hcard
  have : n - (n - c) ≤ c := by omega
  have h' : ((Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card : ℝ) ≤ c := by
    exact_mod_cast hcard.trans this
  convert h'

theorem w444506 {q w166199 N : ℕ} [NeZero q] [NeZero w166199] [NeZero N] {P : ℕ} {τ₁ τ₂ : ℝ}
    {Z X : w131897 → ZMod q} {U : w131897 → ZMod w166199} {Y : w131897 → ZMod N} (w512847 : w369767 Z) (hU : w369767 U)
    (hX : ∀ ω, X ω = Z ω + (((U ω).val : ℕ) : ZMod q) - ((P * (Y ω).val : ℕ) : ZMod q))
    (h1 : (P : ℝ) * N ≤ τ₁ * w166199) (h2 : (w166199 : ℝ) ≤ τ₂ * q) :
    v780494 (fun ω => w136914 X ω ≠ w136914 Z ω + w136914 (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod w166199)) ω) ≤ τ₁ + τ₂ := by
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have w908310 : (0 : ℝ) < w166199 := Nat.cast_pos.mpr (NeZero.pos w166199)
  have hA := w173672 hU (P * N)
  have hB := w112160 w512847 w166199
  have hmono : v780494 (fun ω => w136914 X ω ≠ w136914 Z ω + w136914 (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod w166199)) ω) ≤
      v780494 (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + w166199) := by
    unfold v780494
    refine MeasureTheory.measureReal_mono (fun ω w373821 => ?_) (MeasureTheory.measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at w373821 ⊢
    by_contra hc
    push Not at hc
    obtain ⟨hc1, w009678⟩ := hc
    apply w373821
    have hy : P * (Y ω).val ≤ (U ω).val := le_trans (Nat.mul_le_mul_left P (Y ω).val_lt.le) hc1
    have w416294 : U ω - ((P * (Y ω).val : ℕ) : ZMod w166199) = (((U ω).val - P * (Y ω).val : ℕ) : ZMod w166199) := by
      rw [Nat.cast_sub hy, ZMod.natCast_zmod_val]
    have w225579 : (U ω).val - P * (Y ω).val < w166199 := lt_of_le_of_lt (Nat.sub_le _ _) (U ω).val_lt
    have w135205 : (U ω - ((P * (Y ω).val : ℕ) : ZMod w166199)).val = (U ω).val - P * (Y ω).val := by
      rw [w416294, ZMod.val_natCast, Nat.mod_eq_of_lt w225579]
    have hX' : X ω = (((Z ω).val + ((U ω).val - P * (Y ω).val) : ℕ) : ZMod q) := by
      rw [hX ω, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_zmod_val]
      ring
    have hlt : (Z ω).val + ((U ω).val - P * (Y ω).val) < q := by omega
    show ((X ω).val : ℤ) = ((Z ω).val : ℤ) + ((U ω - ((P * (Y ω).val : ℕ) : ZMod w166199)).val : ℤ)
    rw [w135205, hX', ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have w574403 : v780494 (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + w166199) ≤
      v780494 (fun ω => (U ω).val < P * N) + v780494 (fun ω => q ≤ (Z ω).val + w166199) := by
    unfold v780494
    rw [Set.ofPred_or]
    exact MeasureTheory.measureReal_union_le _ _
  have e1 : (((P * N : ℕ) : ℝ)) / w166199 ≤ τ₁ := by
    rw [div_le_iff₀ w908310]
    push_cast
    linarith
  have e2 : (w166199 : ℝ) / q ≤ τ₂ := by
    rw [div_le_iff₀ hq]
    linarith
  linarith

theorem w283086 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem w386162 {N : ℕ} [NeZero N] {Y : w131897 → ZMod N} (hY : w369767 Y) (t : ℕ) :
    v780494 (fun ω => t ≤ (Y ω).val) ≤ ((N - t : ℕ) : ℝ) / N := by
  rw [w063112.w134808 hY (fun y => t ≤ y.val)]
  unfold w932335.v780494
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card ≤ (Finset.Ico t N).card := by
    apply Finset.card_le_card_of_injOn (fun y : ZMod N => y.val)
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨hy, ZMod.val_lt y⟩
    · intro a _ b _ hab
      exact ZMod.val_injective N hab
  rw [Nat.card_Ico] at hc
  have hc' : ((Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card : ℝ) ≤ ((N - t : ℕ) : ℝ) := by
    exact_mod_cast hc
  convert hc'

theorem w503036 {h : ℕ} [NeZero h] {Y : w131897 → ZMod h} (hY : w369767 Y) :
    v780494 (fun ω => Y ω = 0) ≤ 1 / h := by
  rw [w063112.w134808 hY (fun y => y = 0)]
  unfold w932335.v780494
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod h => y = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha, hb]
  have hc' : ((Finset.univ.filter (fun y : ZMod h => y = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  convert hc'

theorem w276707 {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] {P : ℕ} {τ : ℝ}
    {X X' : w131897 → ZMod q} {Y : w131897 → ZMod N} {W : w131897 → ZMod M} (hY : w369767 Y)
    (hX' : ∀ ω, X' ω = X ω + ((P * (Y ω).val : ℕ) : ZMod q) -
      ((P * (Y ω + (((W ω).val : ℕ) : ZMod N)).val : ℕ) : ZMod q))
    (hM : (M : ℝ) ≤ τ * N) :
    v780494 (fun ω => X' ω ≠ v156606 X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω) ≤ τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ v156606 X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω → N - M ≤ (Y ω).val := by
    intro ω w713276
    by_contra hlt'
    have hlt := not_le.mp hlt'
    apply w713276
    have hW : (W ω).val < M := ZMod.val_lt _
    have hsum : (Y ω).val + (W ω).val < N := by omega
    have w556780 : (W ω).val < N := by omega
    have w573381 : (Y ω + (((W ω).val : ℕ) : ZMod N)).val = (Y ω).val + (W ω).val := by
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt w556780]
      exact hsum
    rw [hX' ω, w573381]
    simp only [v156606]
    push_cast
    ring
  have hMN : N - (N - M) ≤ M := by omega
  calc v780494 _ ≤ v780494 (fun ω => N - M ≤ (Y ω).val) := w283086 key
    _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := w386162 hY _
    _ ≤ (M : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast hMN
    _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM

theorem w924853 {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] [NeZero (h * D)]
    {V₀ : w131897 → ZMod (h ^ 2)} {w391041 : w131897 → ZMod h} {L Y₀ : w131897 → ZMod D} (hH : w369767 w391041) :
    v780494 (fun ω => (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
             (((((((w391041 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
               ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((w391041 ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2))) ≤ 1 / h := by
  have key : ∀ ω, (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
        (((((((w391041 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
          ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((w391041 ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2)) → w391041 ω = 0 := by
    intro ω w713276
    by_contra h0
    apply w713276
    have w420040 : 1 ≤ (w391041 ω).val := Nat.one_le_iff_ne_zero.mpr fun e => h0 ((ZMod.val_eq_zero _).mp e)
    have w502788 : (w391041 ω).val < h := ZMod.val_lt _
    have hy : (Y₀ ω).val < D := ZMod.val_lt _
    have hl : (L ω).val < D := ZMod.val_lt _
    have hD1 : D ≤ (w391041 ω).val * D := Nat.le_mul_of_pos_left D w420040
    have hle : (Y₀ ω).val ≤ (w391041 ω).val * D + (L ω).val := by omega
    have w361625 : ((w391041 ω).val + 1) * D ≤ h * D := Nat.mul_le_mul_right D w502788
    have hlt : (w391041 ω).val * D + (L ω).val - (Y₀ ω).val < h * D := by
      have : (w391041 ω).val * D + (L ω).val < ((w391041 ω).val + 1) * D := by rw [add_mul, one_mul]; omega
      omega
    have hW : ((((w391041 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val =
        (w391041 ω).val * D + (L ω).val - (Y₀ ω).val := by
      rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have w004599 : (w391041 ω).val < h ^ 2 := lt_of_lt_of_le w502788 (Nat.le_self_pow two_ne_zero h)
    have hV : (V₀ ω + (((w391041 ω).val : ℕ) : ZMod (h ^ 2))).val = ((V₀ ω).val + (w391041 ω).val) % h ^ 2 := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt w004599]
    have w245098 : ((((V₀ ω).val + (w391041 ω).val) % h ^ 2 * D : ℕ) : ZMod (D * h ^ 2)) =
        ((((V₀ ω).val + (w391041 ω).val) * D : ℕ) : ZMod (D * h ^ 2)) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mul_comm D (h ^ 2), Nat.mul_mod_mul_right, Nat.mul_mod_mul_right,
        Nat.mod_mod]
    have hsum : (V₀ ω).val * D + (Y₀ ω).val + ((w391041 ω).val * D + (L ω).val - (Y₀ ω).val) =
        ((V₀ ω).val + (w391041 ω).val) * D + (L ω).val := by
      rw [add_assoc, Nat.add_sub_cancel' hle]
      ring
    rw [hW, hV, ← Nat.cast_add, hsum, Nat.cast_add, Nat.cast_add, w245098]
  calc v780494 _ ≤ v780494 (fun ω => w391041 ω = 0) := w283086 key
    _ ≤ 1 / h := w503036 hH

end w883580.w961856
