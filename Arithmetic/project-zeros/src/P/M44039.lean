module
public import P.M26065
public import P.M86618
public import P.M52190
public import P.M70088
public import P.M37519
public import P.M90875
public import P.M67785
public import P.M18009
public import P.M17708
public import P.M40412
public import P.M78314
public import P.M11689
public import P.M41230

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w664613
open w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

theorem w175903 (hTS : v193216.w103517) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ (q q' N₁ R : ℕ) [NeZero q] [NeZero q'] [NeZero N₁],
      Θ ^ ((c : ℝ) * Θ) ≤ N₁ → (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q' → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q ^ c ≤ sc.T → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ →
      (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 3 →
    ∀ (J : w.w514595 sc q (w501028 g f))
      (w667423 : ∀ α : Unit × Fin (m + 1),
        w.w514595 sc N₁ (v193216.w715442 g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Le w961946 (w002081 m k J q' ϖ R)
        (w889322.w883630 (w889322.v361912 fun _ : Unit × Fin (m + 1) => w889322.w780036 ((5 * r - k : ℕ) : ℝ≥0))
          (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (w667423 α).tow223076.tow889322))) (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hE⟩ := v193216.w219615 hTS
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C₀, w110973, w879939, hE⟩ := hE ce hce
  let C : ℕ := 2 * (A + C₀ + w110973 + 10)
  let c : ℕ := 10 ^ 5 * (A + C₀ + C + w110973 + w879939 + 10) ^ 2
  refine ⟨C, c, ?_⟩
  intro w sc g w106278 w643445 w465659 w889606 w528228 he Θ r m k hm w969453 hrn w156941 hΘ w671688 w981415 w813904 hη ϖ i₀ hi₀ w339800 hϖ f w044520 hf
    q q' N₁ R _ _ _ hN₁ hq' hq w142431 w222804 w178859 hR w889387 J w667423
  let ε : ℝ := Θ ^ (-(C : ℝ))
  let κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊
  let w223361 : ℝ := max (Real.log q) (Θ ^ (2 * C + 2 + w110973))
  let ρ : v617641 → ℕ := fun v => match v with
    | none => k
    | some _ => 0
  have hρ : ∀ v, ((ρ v : ℕ) : ℝ≥0) = w794213 k v := by
    intro v; cases v <;> simp [ρ, w794213]
  let kl : ℕ := ⌈(C : ℝ) * Real.log Θ / g.η⌉₊
  let w202795 : ℕ := ⌈Real.log 2 / g.η⌉₊
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w889606.1
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have hX1 : 1 ≤ A + C₀ + C + w110973 + w879939 + 10 := by omega
  have w562137 : 10 ^ 5 * (A + C₀ + C + w110973 + w879939 + 10) ≤ c := by
    show _ ≤ 10 ^ 5 * (A + C₀ + C + w110973 + w879939 + 10) ^ 2
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have w785700 : c = 10 ^ 5 * (A + C₀ + C + w110973 + w879939 + 10) ^ 2 := rfl
  have w477127 : ∀ a b : ℕ, a ≤ 10 ^ 4 * (A + C₀ + C + w110973 + w879939 + 10) → b ≤ A + C₀ + C + w110973 + w879939 + 10 → a * b ≤ c := by
    intro a b ha hb
    calc a * b ≤ (10 ^ 4 * (A + C₀ + C + w110973 + w879939 + 10)) * (A + C₀ + C + w110973 + w879939 + 10) := Nat.mul_le_mul ha hb
      _ ≤ c := by
        rw [w785700, sq, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
  have w800240 : (2 * C + 2 + w110973) * w879939 ≤ c := w477127 _ _ (by omega) (by omega)
  have w021979 : (4 * C + 6) * w110973 + 2 * C + 2 * w879939 ≤ c := by
    have e1 : (4 * C + 6) * w110973 ≤ (6 * C + 2 * w879939 + 6) * w110973 := Nat.mul_le_mul_right _ (by omega)
    have e2 : (6 * C + 2 * w879939 + 6) * (w110973 + 1) = (6 * C + 2 * w879939 + 6) * w110973 + (6 * C + 2 * w879939 + 6) := by ring
    have w694113 := w477127 (6 * C + 2 * w879939 + 6) (w110973 + 1) (by omega) (by omega)
    omega
  have w375063 : 3 ^ 8 * (A + C₀ + 10) ≤ c := by omega
  have w147230 : 1000 * (2 * C + 2) ≤ c := by omega
  have w656391 : w879939 ≤ c := by omega
  have w031681 : 2000 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have w731313 : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
    have h := Real.rpow_le_rpow (pow_nonneg w423507.le c) w671688 (inv_nonneg.mpr hc0.le)
    rwa [Real.pow_rpow_inv_natCast w423507.le (by omega : c ≠ 0)] at h
  have w327218 : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    intro a ha
    have h1 : Θ ^ a ≤ (sc.T ^ ((c : ℝ)⁻¹)) ^ a := pow_le_pow_left₀ w423507.le w731313 a
    rw [← Real.rpow_natCast (sc.T ^ _) a, ← Real.rpow_mul w404670.le] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le w857782 ?_)
    rw [inv_mul_le_iff₀ hc0]
    have : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast ha
    push_cast at this; linarith
  have w048194 : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b h => pow_le_pow_right₀ w650868 h
  have w727141 : ε⁻¹ = Θ ^ C := by
    simp only [ε]; rw [Real.rpow_neg w423507.le, inv_inv, Real.rpow_natCast]
  have hε0 : 0 < ε := Real.rpow_pos_of_pos w423507 _
  have w316566 : ε ≤ 1 / 10 := by
    have h1 : (1 : ℝ) ≤ Θ ^ C := one_le_pow₀ w650868
    have h2 : (100 : ℝ) ≤ Θ ^ C := le_trans hΘ (by simpa using w048194 1 C (by omega))
    have : ε = (Θ ^ C)⁻¹ := by rw [← w727141, inv_inv]
    rw [this]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have w169478 : 1 ≤ κ := by
    have : (0 : ℝ) < ε⁻¹ ^ 2 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  have w215941 : (κ : ℝ) ≤ 2 * Θ ^ (2 * C) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε⁻¹ ^ 2 by positivity)
    have h2 : ε⁻¹ ^ 2 = Θ ^ (2 * C) := by rw [w727141, ← pow_mul, mul_comm]
    have h3 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ w650868
    simp only [κ]; rw [h2] at h1 ⊢; linarith
  have w947546 : Θ ^ (2 * C + 2 + w110973) ≤ w223361 := le_max_right _ _
  have w271674 : ∀ a : ℕ, a ≤ 2 * C + 2 + w110973 → Θ ^ a ≤ w223361 := fun a h => (w048194 a _ h).trans w947546
  have w689483 : Θ ≤ w223361 := by simpa using w271674 1 (by omega)
  have w670618 : (m : ℝ) ≤ r := by exact_mod_cast (show m ≤ r by omega)
  have hmn : m ≤ sc.n := by omega
  have w635969 : (m : ℝ) ≤ w223361 := by linarith
  have w002016 : (Fintype.card (v193216.w049437 Unit κ m) : ℝ) = κ * (m + 1) := by
    simp [v193216.w049437]
  have w130203 : (κ : ℝ) * (m + 1) ≤ Θ ^ (2 * C + 2) := by
    have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
    have h2 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    calc (κ : ℝ) * (m + 1) ≤ (2 * Θ ^ (2 * C)) * (2 * Θ) := by gcongr
      _ = 4 * Θ * Θ ^ (2 * C) := by ring
      _ ≤ Θ * Θ * Θ ^ (2 * C) := by gcongr; linarith
      _ = Θ ^ (2 * C + 2) := by ring
  have w552261 : (κ : ℝ) ≤ w223361 := by
    have : (κ : ℝ) ≤ κ * (m + 1) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    linarith [w271674 (2 * C + 2) (by omega)]
  have w223633 : (Fintype.card (v193216.w049437 Unit κ m) : ℝ) ≤ w223361 := by
    rw [w002016]; linarith [w271674 (2 * C + 2) (by omega)]
  have w145728 : ε⁻¹ ≤ w223361 := by rw [w727141]; exact w271674 C (by omega)
  have w698304 : sc.n * Real.log sc.Y ≤ w223361 := by linarith
  have w494068 : 100 ≤ w223361 := by linarith
  have w474451 : (w110973 : ℝ) ≤ w223361 := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) w110973
    have h2 : (w110973 : ℝ) ≤ 1 + w110973 * (Θ - 1) := by
      have h0 : (0 : ℝ) ≤ w110973 := Nat.cast_nonneg _
      have h4 : (w110973 : ℝ) * 1 ≤ w110973 * (Θ - 1) := mul_le_mul_of_nonneg_left (by linarith) h0
      linarith
    have h3 : (1 + (Θ - 1)) ^ w110973 = Θ ^ w110973 := by ring_nf
    linarith [w271674 w110973 (by omega)]
  have w794613 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊ := by
    rw [w727141, Real.log_pow]
  have w232560 : (Fintype.card Unit : ℝ) ≤ sc.T := by simpa using w857782
  have w795618 : ∀ v, (ρ v : ℝ) ≤ w223361 := by
    intro v; cases v
    · show (k : ℝ) ≤ w223361
      have : (k : ℝ) ≤ r := by exact_mod_cast (show k ≤ r by omega)
      linarith
    · show ((0 : ℕ) : ℝ) ≤ w223361
      simp; linarith
  have w394628 : (m : ℝ) ≤ Θ := by linarith
  obtain ⟨w402867, hQ, w463900, w626417, w943202, w557793⟩ :=
    w260021.w432481 w889606 w031681 w650868 (show m ≤ r by omega) hq' hq w142431
  obtain ⟨w108811, w300837, w014780⟩ := w211065.w403495 w656391 w106278 w889606 w643445 w465659 w528228
  obtain ⟨w070453, w482701⟩ := w211065.w930560 w106278 w889606 hϖ hR w889387
  have w706548 := w211065.w338500 w106278 w889606 w813904
  obtain ⟨w503052, w565499⟩ := w838099.w731566 (κ := κ) w021979 hΘ rfl w394628 w215941 w706548 hN₁ hq'
  have w611966 : w223361 ^ w879939 ≤ sc.T := by
    simp only [w223361]
    rcases max_choice (Real.log q) (Θ ^ (2 * C + 2 + w110973)) with h | h <;> rw [h]
    · exact w557793 w879939 w656391
    · rw [← pow_mul]; exact (w048194 _ c w800240).trans w671688
  have w334903 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (m : ℝ) + k = r := by exact_mod_cast w969453
    have h2 : Θ + 4 ≤ Θ ^ 2 := by
      have h4 : Θ * 100 ≤ Θ * Θ := mul_le_mul_of_nonneg_left hΘ w423507.le
      rw [sq]; linarith
    have h3 := w327218 2 (by omega)
    linarith
  have hnm : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) = κ * (m + 1) := by simp
    rw [h1]; exact w130203.trans (w327218 _ w147230)
  have w837519 : Real.log q ≤ w223361 := le_max_left _ _
  have hR₁ : Fintype.card (Unit × Fin κ) * R ≤ κ * R := by simp
  haveI : Nonempty (Unit × Fin κ) := ⟨((), ⟨0, w169478⟩)⟩
  have hcell : ∀ α : v193216.w049437 Unit κ m, ∃ z : w551197 w sc N₁ (v193216.w715442 g i₀ kl w202795 (α.1.2, α.2)),
      z.tow889322 = (w667423 ((), α.2)).tow223076.tow889322 ∧ w648824.w464626 z := fun α =>
    w648824.w985539 w889606 w626417 (w667423 ((), α.2))
  choose ζ hζ using hcell
  have w059889 := v359527.w150441 (w := w) w889606 (Φ := Unit × Fin κ) (m := m) (k := k) (q := q) (q' := q')
    (a := fun _ => w501028 g f) (fun _ => J.w321324) (fun _ => J.le_one) (fun _ => J) w334903 hnm hQ w463900 w222804 w070453 w482701
    (R' := R) (R₁ := κ * R) hR hR₁
  let Y : v617641 → w889322 w (v193216.w049437 Unit κ m → ZMod q) := fun v =>
    v173046.w782227 (Q := fun _ : v193216.w049437 Unit κ m => q) (w794213 k v) fun _ => J
  have w041158 : ∀ i : Fin 3, v477383.w790130 (w889322.smul (w364621 (w071925 i))
      (v173046.v493246 (fun _ : v193216.w049437 Unit κ m => q') (w071925 i) (ρ (w071925 i) : ℝ≥0) (Y (w071925 i))))
      ((κ * R : ℕ) / ϖ) (w648824.v670591 sc 5) := by
    intro i
    rw [hρ]
    refine w059889.2 (w071925 i) ?_
    intro u hu
    fin_cases i <;> simp [w071925] at hu <;> subst hu <;> norm_num
  have w561585 := hE w sc g w106278 w108811 w300837 w014780 he w889606 ε w223361 m κ hε0 w316566 hη rfl hm hmn w635969 w552261 w145728
    w698304 w494068 w474451 w611966 ϖ i₀ kl w202795 hi₀ w339800 hϖ rfl w794613 Unit q q' Y ρ w232560 w795618 w402867 w837519 w223633
    (κ * R) (w648824.v670591 sc 5) w041158 N₁ w565499 w503052 ζ (fun α => (hζ α).2)
  have hpc : (5 * m : ℝ≥0) + v193216.w218967 (w794213 k) = ((5 * r - k : ℕ) : ℝ≥0) := by
    have h5 : 5 * r - k = 5 * m + 4 * k := by omega
    rw [h5]
    simp [v193216.w218967, Fin.sum_univ_three, w071925, w364621, w794213]
  have hζ1 : ∀ α, (ζ α).tow889322 = (w667423 ((), α.2)).tow223076.tow889322 := fun α => (hζ α).1
  simp only [hρ, hζ1] at w561585
  have h1 := v477383.w257263 w561585 w059889.1
  rw [hpc] at h1
  have h2 := w950904.w955248 (w002081 m k J q' ϖ R) (fun β => (w667423 β).tow223076.tow889322) _ _ h1
  have h3 := v359527.w781607 w961946 _ _ w169478 h2
  refine v477383.w879698 h3 ?_
  exact w647883.w401922 (C := C) rfl w375063 hΘ w671688 rfl w394628 w169478

end w920300.v359527.w664613

end
