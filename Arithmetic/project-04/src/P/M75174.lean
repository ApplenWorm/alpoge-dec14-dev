module
public import P.M46644

@[expose] public section

namespace w387988.w875162.w457474

open w351061 Real Module Matrix Complex
open scoped Classical

namespace w970252

noncomputable def w778996 (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℂ := v 0 * Λ.ω₁ + v 1 * Λ.ω₂

theorem w101203 (Λ : PeriodPair) {v : Fin 2 → ℤ} (w573381 : v ≠ 0) : w778996 Λ v ≠ 0 := by
  intro h
  have h2 := (LinearIndependent.pair_iff.mp Λ.indep) (v 0 : ℝ) (v 1 : ℝ)
    (by simpa [Complex.real_smul, w778996] using h)
  apply w573381
  funext i
  fin_cases i
  · exact_mod_cast h2.1
  · exact_mod_cast h2.2

noncomputable def w404391 (Λ : PeriodPair) : (Fin 2 → ℤ) ≃ Λ.lattice :=
  Λ.latticeBasis.equivFun.symm.toEquiv

theorem w264828 (Λ : PeriodPair) (v : Fin 2 → ℤ) :
    ((w404391 Λ v : Λ.lattice) : ℂ) = w778996 Λ v := by
  simp [w404391, w778996, Basis.equivFun_symm_apply, Fin.sum_univ_two, zsmul_eq_mul]

def w194250 (p : ℕ) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => ((a i).val : ℤ) - p * m i

theorem w402600 (p : ℕ) [NeZero p] (Λ : PeriodPair) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    w030968 Λ a - w778996 Λ m = w778996 Λ (w194250 p a m) / p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [w030968, w778996, w194250]
  field_simp
  push_cast
  ring

theorem w675985 {p : ℕ} [NeZero p] {x y : ZMod p} {m n : ℤ}
    (h : (x.val : ℤ) - p * m = y.val - p * n) : x = y ∧ m = n := by
  have hx : (x.val : ℤ) < p := by exact_mod_cast ZMod.val_lt x
  have hy : (y.val : ℤ) < p := by exact_mod_cast ZMod.val_lt y
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hmn : m = n := by
    rcases lt_trichotomy m n with h1 | h1 | h1
    · have : m + 1 ≤ n := h1
      nlinarith
    · exact h1
    · have : n + 1 ≤ m := h1
      nlinarith
  subst hmn
  refine ⟨ZMod.val_injective p ?_, rfl⟩
  have : (x.val : ℤ) = y.val := by linarith
  exact_mod_cast this

theorem w098986 {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p} (ha : a ≠ 0) (m : Fin 2 → ℤ) :
    w194250 p a m ≠ 0 := by
  intro h
  apply ha
  funext i
  have hi := congrFun h i
  simp only [w194250, Pi.zero_apply] at hi
  exact (w675985 (p := p) (x := a i) (y := 0) (m := m i) (n := 0) (by
    rw [ZMod.val_zero]; push_cast; linarith)).1

theorem w569629 (p : ℕ) [NeZero p] :
    Function.Injective fun x : (Fin 2 → ZMod p) × (Fin 2 → ℤ) => w194250 p x.1 x.2 := by
  rintro ⟨a, m⟩ ⟨b, n⟩ h
  have hi : ∀ i, a i = b i ∧ m i = n i := fun i => w675985 (congrFun h i)
  simp only [Prod.mk.injEq]
  exact ⟨funext fun i => (hi i).1, funext fun i => (hi i).2⟩

noncomputable def v668546 (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℝ :=
  if (1 : ℝ) ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0

theorem v508280 (Λ : PeriodPair) (v : Fin 2 → ℤ) : 0 ≤ v668546 Λ v := by
  unfold v668546; split_ifs <;> positivity

theorem w280879 (Λ : PeriodPair) {v : Fin 2 → ℤ} (w573381 : v ≠ 0) :
    v668546 Λ v = ‖w778996 Λ v‖⁻¹ ^ 4 := by
  have h1 : (1 : ℝ) ≤ ‖v‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp w573381
    have hi' : (1 : ℝ) ≤ |(v i : ℝ)| := by
      have : 1 ≤ |v i| := Int.one_le_abs hi
      exact_mod_cast this
    calc (1 : ℝ) ≤ |(v i : ℝ)| := hi'
      _ = ‖v i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
  simp [v668546, h1, w778996]

theorem w772024 (Λ : PeriodPair) : Summable (v668546 Λ) := by
  have hL : Summable fun z : Λ.lattice => ‖z‖ ^ (-4 : ℤ) :=
    ZLattice.summable_norm_zpow Λ.lattice (-4) (by simp)
  have hc : Summable fun v : Fin 2 → ℤ => ‖w778996 Λ v‖ ^ (-4 : ℤ) := by
    have := (w404391 Λ).summable_iff.mpr hL
    refine this.congr fun v => ?_
    simp [Function.comp, w264828]
  refine Summable.of_nonneg_of_le (v508280 Λ) (fun v => ?_) hc
  unfold v668546
  split_ifs
  · simp [w778996, _root_.zpow_neg, inv_pow]
  · positivity

theorem w960042 (p : ℕ) [NeZero p] (a : Fin 2 → ZMod p) :
    Function.Injective (w194250 p a) := fun m n h =>
  congrArg Prod.snd (w569629 p (a₁ := (a, m)) (a₂ := (a, n)) h)

theorem w816044 (hS : w984954) (p : ℕ) [NeZero p] (Λ : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : ‖6 * Λ.weierstrassP (w030968 Λ a) ^ 2 - Λ.g₂ / 2‖ ≤
      6 * p ^ 4 * ∑' m, v668546 Λ (w194250 p a m) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hz : w030968 Λ a ∉ Λ.lattice := by
    intro hz
    obtain ⟨m, hm⟩ := (w404391 Λ).surjective ⟨_, hz⟩
    have h1 : w030968 Λ a - w778996 Λ m = 0 := by
      rw [← w264828, hm, sub_self]
    rw [w402600] at h1
    exact div_ne_zero (w101203 Λ (w098986 ha m)) hp h1
  have hsum := (w404391 Λ).hasSum_iff.mpr (hS Λ _ hz)
  have w220495 : ∀ m, ‖((fun ω : Λ.lattice => 6 / (w030968 Λ a - ω) ^ 4) ∘ w404391 Λ) m‖ =
      6 * p ^ 4 * v668546 Λ (w194250 p a m) := by
    intro m
    have hL := w101203 Λ (w098986 ha m)
    simp only [Function.comp, w264828]
    rw [w402600, w280879 Λ (w098986 ha m)]
    have hn : ‖w778996 Λ (w194250 p a m)‖ ≠ 0 := norm_ne_zero_iff.mpr hL
    simp only [div_pow, norm_div, norm_pow, Complex.norm_natCast, inv_pow]
    norm_num
    field_simp
  have w017395 : Summable fun m => 6 * (p : ℝ) ^ 4 * v668546 Λ (w194250 p a m) :=
    ((w772024 Λ).comp_injective (w960042 p a)).mul_left _
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  calc _ ≤ ∑' m, ‖((fun ω : Λ.lattice => 6 / (w030968 Λ a - ω) ^ 4) ∘ w404391 Λ) m‖ :=
        norm_tsum_le_tsum_norm (w017395.congr fun m => (w220495 m).symm)
    _ = _ := tsum_congr w220495

theorem w871798 (p : ℕ) [NeZero p] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) :
    ∑ a ∈ s, ∑' m, v668546 Λ (w194250 p a m) ≤ ∑' v, v668546 Λ v := by
  have hinj : Function.Injective fun x : s × (Fin 2 → ℤ) => w194250 p x.1.1 x.2 := by
    intro x y h
    have := w569629 p (a₁ := (x.1.1, x.2)) (a₂ := (y.1.1, y.2)) h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  have hG : Summable fun x : s × (Fin 2 → ℤ) => v668546 Λ (w194250 p x.1.1 x.2) :=
    (w772024 Λ).comp_injective hinj
  calc ∑ a ∈ s, ∑' m, v668546 Λ (w194250 p a m)
      = ∑' x : s × (Fin 2 → ℤ), v668546 Λ (w194250 p x.1.1 x.2) := by
        rw [hG.tsum_prod' (fun b => hG.prod_factor b), tsum_fintype]
        exact (Finset.sum_coe_sort s fun a => ∑' m, v668546 Λ (w194250 p a m)).symm
    _ ≤ _ := tsum_comp_le_tsum_of_inj (w772024 Λ) (v508280 Λ) hinj

end w970252

open w970252 in
theorem w414460 : w005707 := by
  intro w079452 w511009 p _ Λ s hΛ hs
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : ∑' v, v668546 Λ v ≤ 30 / ‖Λ.ω₁‖ ^ 4 :=
    le_of_le_of_eq ((w079452 Λ hΛ).2 1 le_rfl) (by ring)
  calc ∑ a ∈ s, ‖6 * Λ.weierstrassP (w030968 Λ a) ^ 2 - Λ.g₂ / 2‖
      ≤ ∑ a ∈ s, 6 * (p : ℝ) ^ 4 * ∑' m, v668546 Λ (w194250 p a m) :=
        Finset.sum_le_sum fun a ha => w816044 w511009 p Λ fun h => hs (h ▸ ha)
    _ = 6 * (p : ℝ) ^ 4 * ∑ a ∈ s, ∑' m, v668546 Λ (w194250 p a m) := (Finset.mul_sum _ _ _).symm
    _ ≤ 6 * (p : ℝ) ^ 4 * (30 / ‖Λ.ω₁‖ ^ 4) := by
        gcongr
        exact (w871798 p Λ s).trans hw
    _ = 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by ring

end w387988.w875162.w457474
