module

public import P.M65327
public import P.M23067
public import P.M59365
public import P.M67785
public import P.M69813
public import P.M19419

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

private def w387205 (f : ℝ≥0 → ℝ≥0) (P : w189047) : w189047 := fun j k => f (P j k)

private theorem w446601 {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : w189047) (h η : ℝ) :
    (w387205 f P).w321324 h η = fun j μ => f (P.w321324 h η j μ) := by
  funext j μ
  simp only [w189047.w321324, w387205]; split_ifs <;> simp [hf]

private def w782862 {σ : Type} (κ : ℝ≥0) (P : σ → w189047) (α : σ) : w189047 :=
  w387205 (fun x => (1 / 2 : ℝ≥0) * (x + κ * x)) (P α)

private theorem w803653 {σ : Type} (κ : ℝ≥0) (P : σ → w189047) (α : σ) (h η : ℝ) :
    (w773381 κ P α).w321324 h η = κ • (P α).w321324 h η := by
  have e := w446601 (f := fun x => κ * x) (by simp) (P α) h η
  funext j μ
  show (w387205 (fun x => κ * x) (P α)).w321324 h η j μ = κ * (P α).w321324 h η j μ
  rw [e]

private theorem w428714 {σ : Type} (κ : ℝ≥0) (P : σ → w189047) (α : σ) (h η : ℝ) :
    (w782862 κ P α).w321324 h η = (1 / 2 : ℝ≥0) • ((P α).w321324 h η + (w773381 κ P α).w321324 h η) := by
  rw [w803653]
  funext j μ
  simp only [w782862, w387205, w189047.w321324, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem w913452 {σ : Type} {κ : ℝ≥0} {P : σ → w189047} {α : σ} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : (P α).v364617 m k₀ k₁) (hκ : (w773381 κ P α).v364617 m k₀ k₁) : (w782862 κ P α).v364617 m k₀ k₁ := by
  obtain ⟨ha, hl, hz, hs⟩ := hP
  obtain ⟨ha', hl', -, -⟩ := hκ
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => hs j k fun h0 => w713276 ?_⟩
  · simp only [w782862, w387205]
    exact mul_le_mul_of_nonneg_left (add_le_add (ha k hab) (ha' k hab)) zero_le
  · simp only [w782862, w387205]
    calc (1 / 2 : ℝ≥0) * (P α j k + κ * P α j k) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (hl j k) (hl' j k)) zero_le
      _ = 1 := by norm_num
  · simp [w782862, w387205, hz j k hj]
  · simp [w782862, w387205, h0]

private theorem w699650 {w : w883580.w178017} {sc : w816080} {q Q : ℕ} [NeZero q] [NeZero Q]
    {a b mm : ℕ → ℝ → ℝ≥0} {c : ℝ≥0} (hb : b = c • a) (hm : mm = (1 / 2 : ℝ≥0) • (a + b))
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w648824.w841544 sc)
    (w173335 : w.w514595 sc Q a) (w961230 : w.w514595 sc Q b) (w473444 : w.w514595 sc Q mm) {w872185 : w551197 w sc q mm}
    (w124710 : w648824.w464626 w872185) {w821149 : w551197 w sc q a} {w154145 : w551197 w sc q b} (ha : w648824.w464626 w821149)
    (hb' : w648824.w464626 w154145) : w623087 (w889322.smul c w821149.tow889322) w154145.tow889322 ((1 + c) * w648824.v670591 sc 2) := by
  subst hm; subst hb
  exact w920300.w648824.w276882 c hQ w869645 hT w173335 w961230 w473444 w124710 ha hb'

private theorem w836603 {sc : w816080} {κ : ℝ≥0} (hT : 1 ≤ sc.T)
    (hκ : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ)) {k : ℕ} (hk : k ≤ 2) :
    (1 + (κ : ℝ)) * w648824.v670591 sc k ≤ o₁ sc := by
  have w404670 : 0 < sc.T := by linarith
  have he : 0 ≤ w648824.v670591 sc k := by unfold w648824.v670591; positivity
  have hp : (1 / 3 : ℝ) ^ 2 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h2 : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
  have h5 : (1 / 3 : ℝ) ^ 5 = 1 / 243 := by norm_num
  calc (1 + (κ : ℝ)) * w648824.v670591 sc k ≤ sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc k :=
        mul_le_mul_of_nonneg_right hκ he
    _ = sc.T ^ ((1 / 100 : ℝ) + -((1 / 3 : ℝ) ^ k)) := by unfold w648824.v670591; rw [Real.rpow_add w404670]
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    _ = o₁ sc := rfl

private def w958344 (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem w020891 (x : ℝ) : 0 < w958344 x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem w038496 (x : ℝ) : x ≤ Real.log (w958344 x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast w020891 x)]
  exact Nat.le_ceil _

private theorem w223960 {x : ℝ} (hx : 0 ≤ x) : Real.log (w958344 x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast w020891 x), Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((w958344 x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

theorem w705097 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ w480636 : ℝ}
    (κ : ℝ≥0),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (w773381 κ P α).v364617 m k₀ k₁) → (κ : ℝ) ≤ S₁ → 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → 1 ≤ Fintype.card σ →
    ∀ s : v568754 w sc h η P q D R o ε,
      ∃ s' : v568754 w sc h η (w773381 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + w480636) (κ * o + w480636)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (w773381 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ w480636 κ hT _ hS hP w100591 hz w922698 hcz hr hR w569872 hD w908310
    hlo _ w015004 w857107 w739943 w544534 _ s
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w154330 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le w404670]
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 :=
      le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have w977972 : (3 : ℝ) ≤ sc.T := h3.trans hT.1
    linarith [Real.exp_one_lt_d9]
  have w094685 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have w142431 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [w908310 α]
  have w888618 : lo + 30 * Real.log sc.T ≤ U := by push_cast at hlo; linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w922698) hcz
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have w646646 : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (w094685 α)) (by linarith))
  obtain ⟨w553413, hQf⟩ : ∃ w553413 : σ → ℕ, ∀ α, w553413 α = w958344 (M α) := ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (w553413 α) := fun α => ⟨by rw [hQf]; exact (w020891 _).ne'⟩
  have w957931 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log w404670]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ w553413 α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [w094685 α]), w957931]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ w553413 α := by rw [hQf]; exact Nat.le_ceil _
  have w328297 : ∀ α, lo ≤ Real.log (w553413 α) := fun α => by
    rw [hQf]; exact le_trans (by rw [hM]; exact le_max_left _ _) (w038496 (M α))
  have w109546 : ∀ α, Real.log (w553413 α) ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hQf]
    refine le_trans (w223960 (w646646 α)) ?_
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [w908310 α]
    · rw [max_eq_left hle]; linarith
  have w869645 : ∀ α, Real.log (w553413 α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (w109546 α).trans w015004
  choose ζ' hζ' using fun α => (hS _ (w857107 α)).2 (q α) (w100591 α) (w142431 α)
  choose w872185 w124710 using fun α => (hS _ (w913452 (hP α) (w857107 α))).2 (q α) (w100591 α) (w142431 α)
  have hcell : ∀ α, w623087 (w889322.smul κ (s.ζ α).tow889322) (ζ' α).tow889322 ((1 + κ) * w648824.v670591 sc 2) := fun α =>
    w699650 (w803653 κ P α h η) (w428714 κ P α h η) (hQ α) (w869645 α) hT
      ((hS _ (hP α)).1 (w553413 α) (w328297 α) (w109546 α)).some
      ((hS _ (w857107 α)).1 (w553413 α) (w328297 α) (w109546 α)).some
      ((hS _ (w913452 (hP α) (w857107 α))).1 (w553413 α) (w328297 α) (w109546 α)).some
      (w124710 α) (s.good α) (hζ' α)
  have hpi := v477383.w623087.v361912 hcell
  have w441559 : 0 ≤ (1 + (κ : ℝ)) * w648824.v670591 sc 2 := by unfold w648824.v670591; positivity
  have hsq : Real.sqrt (∑ _α : σ, ((1 + (κ : ℝ)) * w648824.v670591 sc 2) ^ 2) =
      (1 + (κ : ℝ)) * w648824.v670591 sc 2 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq w441559, mul_comm]
  have w966771 := w836603 w857782 w544534 (k := 2) le_rfl
  have w400666 : ∀ X : w131897 → (∀ α, ZMod (q α)),
      ((w889322.v361912 fun α => (s.ζ α).tow889322).smul κ).Y X = (w889322.v361912 fun α => w889322.smul κ (s.ζ α).tow889322).Y X :=
    fun X => w357961.w080701.w024786 κ Finset.univ _
  refine ⟨⟨ζ', hζ', s.y.smul κ, ?_, ?_⟩, rfl, ?_⟩
  · exact v477383.w949402 hr κ w739943 (by linarith [hr.w890057])
      (le_trans hD (div_le_div_of_nonneg_left (by linarith [hr.w414919]) (by norm_num) (by norm_num)))
      s.rat
  · intro X hX
    have a1 := w623087.smul κ s.w305471 X hX
    have a2 := hpi X hX
    rw [hsq, ← w400666 X] at a2
    have t := dist_triangle ((s.y.smul κ).Y X) (((w889322.v361912 fun α => (s.ζ α).tow889322).smul κ).Y X)
      ((w889322.v361912 fun α => (ζ' α).tow889322).Y X)
    have hs0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := mul_le_mul_of_nonneg_right w966771 hs0
    nlinarith
  · intro δ hA
    have h1 := w648824.w946291 hT hcard w015004 κ s.y
      (fun Q _ _ hl α => (hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2) hA
    have heq : w858600 h η (w773381 κ P) = fun α => κ • w858600 h η P α :=
      funext fun α => w803653 κ P α h η
    have w032394 := w836603 w857782 w544534 (k := 1) (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact v477383.w879698 (h1 Q hQ' (fun α => ⟨(hl α).1, (hl α).2.trans (by linarith)⟩) J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end w920300.w502244
