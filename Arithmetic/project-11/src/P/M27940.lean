import P.M21827
import P.M23914

noncomputable section

namespace w403962.w564828

open w357961 w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem w743701 [CharP K p] (n : ℕ) (F : MvPolynomial ι ℤ) :
    w199037 p (fun _ : ι => n) K (map (Int.castRingHom K) F) =
      (aeval (w317477 p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) := by
  have : CharP (v129527 K fun _ : ι => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (v129527 K fun _ : ι => n) p := ExpChar.prime Fact.out
  have h : (w199037 p (fun _ : ι => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (v129527 K fun _ : ι => n) p (n - 1)).comp
        (WittVector.constantCoeff.comp (aeval (w317477 p (fun _ : ι => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp [iterateFrobenius_def, w199037]
  exact RingHom.congr_fun h F

private def w553746 (m : ℕ) (l : ι) : v973332 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem w068503 (m : ℕ) (l : ι) :
    (w317477 p (fun _ : ι => m + 1) K l).coeff 0 = X (w553746 m l) := by
  simp only [w317477, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem w075015 (m : ℕ) (l : ι) :
    w199037 p (fun _ : ι => m + 1) K (X l) = X (w553746 m l) ^ p ^ m := by
  rw [w199037, aeval_X, w068503, Nat.add_sub_cancel]

private theorem w898096 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * w269440 p (w553746 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [w269440, w553746, Nat.cast_pow, zero_add, pow_succ]
  field_simp

theorem w125452 (m : ℕ) {κ : Type} (r : w300491 p κ (v129527 K fun _ : ι => m + 1)) (k : ℕ)
    (i : κ) (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ w439130.w783971 p K (m + 1) k r := by
  have hd : v957260 p (1 : κ → ℝ) (Finsupp.single (w553746 m i) (p ^ m)) = 1 := by
    rw [v957260, Finsupp.weight_single, nsmul_eq_mul]
    exact w898096 m 1 i
  have hs : ∀ a ∈ (X (w553746 m i) ^ p ^ m : v129527 K fun _ : κ => m + 1).support,
      a = Finsupp.single (w553746 m i) (p ^ m) := fun a ha => by
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (w553746 m i) ^ p ^ m,
    Submodule.mem_inf.2 ⟨w910113.2 fun a ha => ?_, w606670.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (w553746 m i) ^ p ^ m) = _
    rw [map_pow, ev, aeval_X]
    rfl

theorem w094907 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    w199037 p (fun _ : ι => m + 1) K F ∈ w271546 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine w606670.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w846084.w182281 (f := w553746 m)
    (e := fun _ => p ^ m) (fun l => w075015 m l) hb
  have hw : v957260 p τ (w846084.up (w553746 m) (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    w846084.w720822 (fun l => w898096 m τ l) a
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by exact_mod_cast le_totalDegree ha
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, t₀ * a l :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ ≤ t₀ * F.totalDegree := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hle ht

theorem w636162 [CharP K p] (m : ℕ) (F : MvPolynomial ι K) (z : ι → ℤ) :
    ev K (fun _ : ι => m + 1) (w664217 p K z) (w199037 p (fun _ : ι => m + 1) K F) =
      eval (fun l => (z l : K)) F := by
  have : ExpChar K p := ExpChar.prime Fact.out
  rw [← AlgHom.comp_apply, w199037, comp_aeval]
  refine (congrArg (fun x => aeval x F) (funext fun l => ?_)).trans rfl
  rw [w068503, Nat.add_sub_cancel, map_pow, ev, aeval_X]
  change WittVector.constantCoeff (z l : WittVector p K) ^ p ^ m = (z l : K)
  rw [map_intCast, ← iterateFrobenius_def, map_intCast]

theorem w077123 : w759676.w558050 := by
  intro p hp K hK hc ι hι n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun F => w743701 (m + 1) F, fun κ r k i hk => ?_,
    fun F τ t₀ ht hτ => w094907 m F τ t₀ ht hτ, fun F z => w636162 m F z⟩
  rw [Nat.add_sub_cancel]
  exact w125452 m r k i hk

end w403962.w564828
