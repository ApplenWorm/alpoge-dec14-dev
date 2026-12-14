module
public import P.M88599
public import P.M73365
import P.M90333
import P.M61091
import P.M22354
import P.M10997

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal Manifold

section Helpers

private lemma w998075 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma w781649 {p : ℕ} (b : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b := by
  simp

private lemma w290924 {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← w998075, mul_inv_cancel, w781649]

private lemma w342486 {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← w998075, inv_mul_cancel, w781649]

private lemma w052041 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := fun h =>
  hb (by rw [← w342486 g b, h, Matrix.mulVec_zero])

private lemma w168400 (w144036 : w341627) (k : Fin 3) {p : ℕ} [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (z : ℍ) :
    w709496 k p a (γ • z) = w709496 k p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z := by
  have h := w144036 k p γ ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z
  rwa [w290924] at h

private lemma w591827 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private theorem w299502 (p : ℕ) :
    w935909 p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem w935909.w550869 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : w935909 p B f φ) (c : ℂ) :
    w935909 p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem w935909.w956138 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : w935909 p B f φ) (u : ℂ) :
    w935909 p B (fun τ => u * f τ) fun n => u * φ n := by
  refine ⟨mdifferentiable_const.mul hf.1, fun τ => ?_⟩
  convert (hf.2 τ).mul_left u using 1
  · funext n
    ring
  · ring

private theorem w935909.v001741 {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : w935909 p a f φ) (hg : w935909 p b g ψ) :
    w935909 p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.w358625 (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private def w017355 (p : ℕ) (A : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧ w935909 p B f φ

private lemma w086036 (p : ℕ) (A : Subring ℂ) : w017355 p A fun _ => 1 :=
  ⟨0, fun n => if n = 0 then 1 else 0, fun n => by beta_reduce; split_ifs; exacts [A.one_mem, A.zero_mem],
    w299502 p⟩

private lemma w017355.mul {p : ℕ} {A : Subring ℂ} {f g : ℍ → ℂ}
    (hf : w017355 p A f) (hg : w017355 p A g) :
    w017355 p A fun z => f z * g z := by
  obtain ⟨B, φ, hφ, h⟩ := hf
  obtain ⟨B', ψ, hψ, h'⟩ := hg
  exact ⟨B + B', _, fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (hψ _), w935909.v001741 h h'⟩

private lemma w017355.pow {p : ℕ} {A : Subring ℂ} {f : ℍ → ℂ}
    (hf : w017355 p A f) (μ : ℕ) : w017355 p A fun z => f z ^ μ := by
  induction μ with
  | zero => simpa using w086036 p A
  | succ m ih => simpa only [pow_succ] using ih.mul hf

private lemma w979691 {p : ℕ} {A : Subring ℂ} {ι : Type} (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, w017355 p A (f i)) :
    w017355 p A fun z => ∏ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => simpa using w086036 p A
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma w331015 (w445303 : w032589) (k : Fin 3) {p : ℕ}
    [Fact p.Prime] (A : Subring ℂ) (hA : (w012249 p : Set ℂ) ⊆ A)
    (hM : ((w258430 k p : ℂ))⁻¹ ∈ A) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) {c : ℂ}
    (hc : c ∈ A) : w017355 p A fun z => w709496 k p v z - c := by
  obtain ⟨β, hβ, w354342⟩ := w445303 k p v w573381
  have w646646 : (w258430 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  refine ⟨p, fun n => ((w258430 k p : ℂ))⁻¹ *
    (β n - if n = p then (w258430 k p : ℂ) * c else 0), fun n => ?_, ?_⟩
  · refine A.mul_mem hM (A.sub_mem (hA (hβ n)) ?_)
    split_ifs
    exacts [A.mul_mem (natCast_mem A _) hc, A.zero_mem]
  · convert w935909.w956138 (w935909.w550869 w354342 ((w258430 k p : ℂ) * c))
      ((w258430 k p : ℂ))⁻¹ using 1
    funext τ
    field_simp

private lemma w502695 (w445303 : w032589) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    {b : Fin 2 → ZMod p} (hb : b ≠ 0) : MDiff (w709496 k p b) := by
  obtain ⟨β, -, w354342⟩ := w445303 k p b hb
  have w646646 : (w258430 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h := (w935909.w956138 w354342 ((w258430 k p : ℂ))⁻¹).1
  convert h using 1
  funext τ
  field_simp

private lemma w055094 {f : ℍ → ℂ} (hf : MDiff f) (z₀ : ℍ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ z : ℍ, dist z z₀ < ε → ‖f z - f z₀‖ ≤ C * dist z z₀ := by
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) (z₀ : ℂ) := UpperHalfPlane.mdifferentiableAt_iff.1 (hf z₀)
  obtain ⟨c, hc, hO⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hO.bound
  have w588651 := z₀.im_pos
  refine ⟨c * (2 * z₀.im), min 1 (ε / (4 * z₀.im)), by positivity,
    lt_min one_pos (by positivity), fun z hz => ?_⟩
  have w922698 : dist z z₀ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have hz2 : dist z z₀ < ε / (4 * z₀.im) := hz.trans_le (min_le_right _ _)
  have w579870 : 0 ≤ dist z z₀ := dist_nonneg
  have w354342 : Real.exp (dist z z₀) - 1 ≤ 2 * dist z z₀ := by
    have h := Real.abs_exp_sub_one_le (x := dist z z₀) (by rw [abs_of_nonneg w579870]; exact w922698)
    rw [abs_of_nonneg w579870] at h
    exact (le_abs_self _).trans h
  have hcoe : dist (z : ℂ) z₀ ≤ z₀.im * (2 * dist z z₀) :=
    (dist_coe_le z z₀).trans (mul_le_mul_of_nonneg_left w354342 w588651.le)
  have hlt : dist (z : ℂ) z₀ < ε := by
    refine hcoe.trans_lt ?_
    have : z₀.im * (2 * dist z z₀) < z₀.im * (2 * (ε / (4 * z₀.im))) := by gcongr
    refine this.trans_le (le_of_eq_of_le ?_ (half_le_self hε.le))
    field_simp
    ring
  have h := hball hlt
  simp only [Function.comp_apply, ofComplex_apply] at h
  calc ‖f z - f z₀‖ ≤ c * ‖(z : ℂ) - z₀‖ := h
    _ = c * dist (z : ℂ) z₀ := by rw [dist_eq_norm]
    _ ≤ c * (z₀.im * (2 * dist z z₀)) := mul_le_mul_of_nonneg_left hcoe hc.le
    _ = c * (2 * z₀.im) * dist z z₀ := by ring

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem w795433
    (w144036 : w341627) (w445303 : w032589) (w328628 : w786731) (w149453 : w198060)
    (w513829 : w207341) (w403273 : w356851) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) {τ : ℍ} {g : SL(2, ℤ)} (K : Subfield ℂ)
    (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (w855606 : w026095 ι w K hK v')
    (w014942 : w128397 K p c)
    (hm : w565782 ι w p (w944130 c) τ (w130661 c) g K v') (μ₀ : ℕ) :
    ∃ T : ℍ → ℂ,
      (∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T (γ • z) = T z) ∧
      (∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), w935909 p B (fun z => T (γ • z)) φ ∧
        ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) ∧
      (∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
          δ • g • w130661 c ≠ γ • g • w130661 c) →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (r : ℝ), r < r₀ → dist z (γ • g • w130661 c) ≤ r →
          ‖T z‖ ≤ C * r ^ μ₀) ∧
      ∃ h : T τ ∈ K, v' ⟨T τ, h⟩ = 1 := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  set A : Subring ℂ := (v'.integer).map K.subtype with hA
  have w817848 : ∀ {x : ℂ} (hx : x ∈ K), v' ⟨x, hx⟩ ≤ 1 → x ∈ A := fun hx h =>
    Subring.mem_map.2 ⟨⟨_, hx⟩, h, rfl⟩
  have w095575 : ∀ {x : ℂ}, x ∈ A → ∃ h : x ∈ K, v' ⟨x, h⟩ ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 hx
    exact ⟨y.2, hy⟩
  have w472134 : v' ((6 * p : ℕ) : K) = 1 := by
    have h0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) hp0)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ := by
      ext
      change (((6 * p : ℕ) : K) : ℂ) = ι ((6 * p : ℕ) : L)
      rw [map_natCast]
      rfl
    have e' : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by simp [map_ofNat]
    rw [e, w855606 _ h0, e', w835629 hwv, w626395]
    simp
  have w291978 : v' (2 : K) = 1 := by
    have e : ((6 * p : ℕ) : K) = 2 * ((3 * p : ℕ) : K) := by
      push_cast
      ring
    rw [e, map_mul] at w472134
    refine le_antisymm (by simpa using w591827 v' 2) ?_
    calc (1 : ℝ≥0) = v' 2 * v' ((3 * p : ℕ) : K) := w472134.symm
      _ ≤ v' 2 := mul_le_of_le_one_right (by positivity) (w591827 v' _)
  have w230514 : v' ((w258430 (w944130 c) p : ℕ) : K) = 1 := by
    have e : ((w258430 (w944130 c) p : ℕ) : K) =
        (2 * ((6 * p : ℕ) : K)) ^ ((w944130 c).val + 1) := by
      rw [w258430]
      push_cast
      ring
    rw [e, map_pow, map_mul, w291978, w472134, mul_one, one_pow]
  have w091560 : ((w258430 (w944130 c) p : ℂ))⁻¹ ∈ A := by
    refine Subring.mem_map.2 ⟨((w258430 (w944130 c) p : ℕ) : K)⁻¹, ?_, ?_⟩
    · rw [Valuation.mem_integer_iff, map_inv₀, w230514, inv_one]
    · simp
  have hcyc : (w012249 p : Set ℂ) ⊆ A := by
    have w042980 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one w042980
    have w769612 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := by
      rw [← hi, ← map_pow]
      exact hK _
    have w338755 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ A := by
      refine w817848 w769612 (not_lt.1 fun hlt => ?_)
      have h1 := one_lt_pow₀ hlt hp0
      have e : (⟨_, w769612⟩ : K) ^ p = 1 := by
        ext
        simpa using w042980
      rw [← map_pow, e, map_one] at h1
      exact lt_irrefl _ h1
    have hle : w012249 p ≤ A := by
      unfold w012249
      exact Subring.closure_le.2 (Set.singleton_subset_iff.2 w338755)
    exact hle
  have w427263 : ∀ {x : ℂ} (hx : x ∈ K), IsIntegral (w012249 p) x → v' ⟨x, hx⟩ ≤ 1 := by
    intro x hx ⟨P, w022361, hP0⟩
    let e := (v'.integer).equivMapOfInjective K.subtype Subtype.val_injective
    let φ : w012249 p →+* v'.integer :=
      e.symm.toRingHom.comp (Subring.inclusion (show w012249 p ≤ A from hcyc))
    have hφ : ∀ y, ((φ y : K) : ℂ) = y := by
      intro y
      have h := Subring.coe_equivMapOfInjective_apply (v'.integer) K.subtype Subtype.val_injective
        (e.symm (Subring.inclusion (show w012249 p ≤ A from hcyc) y))
      rw [RingEquiv.apply_symm_apply] at h
      exact h.symm
    have hint : IsIntegral v'.integer (⟨x, hx⟩ : K) := by
      refine ⟨P.map φ, w022361.map φ, Subtype.val_injective ?_⟩
      change K.subtype _ = K.subtype 0
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      convert hP0 using 2
      all_goals first
        | rfl
        | (ext y; exact hφ y)
    exact (Valuation.integer.integers v').isIntegral_iff_v_le_one.1 hint
  have hsep : ∀ a b : Fin 2 → ZMod p, a ≠ 0 → b ≠ 0 →
      (∀ U ∈ w270725 c, (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠
        (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a)) →
      ∀ (ha : w709496 (w944130 c) p a (g • w130661 c) ∈ K)
        (hb : w709496 (w944130 c) p b (g • w130661 c) ∈ K),
        v' (⟨_, ha⟩ - ⟨_, hb⟩) = 1 := by
    intro a b ha0 w055743 hab ha hb
    have ha' := w052041 g⁻¹ ha0
    have hb' := w052041 g⁻¹ w055743
    obtain ⟨w713276, m, hint⟩ :=
      w956469 w017905 ha' hb' hab
    rw [← w168400 w144036, ← w168400 w144036] at w713276 hint
    set d : K := ⟨_, hb⟩ - ⟨_, ha⟩ with hd
    have hdc : (d : ℂ) = w709496 (w944130 c) p b (g • w130661 c) -
        w709496 (w944130 c) p a (g • w130661 c) := rfl
    have w579870 : d ≠ 0 := fun h => w713276 (sub_eq_zero.1 (by rw [← hdc, h]; rfl))
    set y : K := ((6 * p : ℕ) : K) ^ m / d with hy
    have hyc : (y : ℂ) = ((6 * p : ℕ) : ℂ) ^ m / (w709496 (w944130 c) p b (g • w130661 c) -
        w709496 (w944130 c) p a (g • w130661 c)) := by
      rw [hy, Subfield.coe_div, SubmonoidClass.coe_pow, hdc]
      rfl
    have hy1 : v' y ≤ 1 := w427263 y.2 (by rw [hyc]; push_cast; exact hint)
    have hdy : d * y = ((6 * p : ℕ) : K) ^ m := by
      rw [hy, mul_div_cancel₀ _ w579870]
    have w112245 : 1 ≤ v' d := by
      refine not_lt.1 fun hlt => ?_
      have h := congrArg v' hdy
      rw [map_mul, map_pow, w472134, one_pow] at h
      exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
    obtain ⟨-, h₂, hle₂, -⟩ := hm a ha0
    obtain ⟨-, h₂', w025416, -⟩ := hm b w055743
    have hle : v' d ≤ 1 := (v'.map_sub _ _).trans (max_le w025416 hle₂)
    rw [Valuation.map_sub_swap, ← hd]
    exact le_antisymm hle w112245
  obtain ⟨P, hP⟩ : ∃ P : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)), ∀ w085426, w085426 ∈ P ↔
      w085426.1 ≠ 0 ∧ w085426.2 ≠ 0 ∧ ∀ U ∈ w270725 c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec w085426.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec w085426.1) :=
    ⟨Finset.univ.filter fun w085426 => w085426.1 ≠ 0 ∧ w085426.2 ≠ 0 ∧ ∀ U ∈ w270725 c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec w085426.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec w085426.1),
      fun w085426 => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℍ → ℂ, ∀ z, T z = ∏ w085426 ∈ P, (w709496 (w944130 c) p w085426.1 z -
      w709496 (w944130 c) p w085426.2 (g • w130661 c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
  have w821677 : ∀ b : Fin 2 → ZMod p, b ≠ 0 → MDiff (w709496 (w944130 c) p b) :=
    fun b hb => w502695 w445303 _ hb
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro δ hδ z
    rw [hT, hT]
    refine Finset.prod_congr rfl fun w085426 _ => ?_
    have h := w144036 (w944130 c) p δ w085426.1 z
    rw [hδ, Matrix.one_mulVec] at h
    rw [h]
  · intro γ
    have w990265 : (fun z => T (γ • z)) = fun z => ∏ w085426 ∈ P,
        (w709496 (w944130 c) p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec w085426.1) z -
          w709496 (w944130 c) p w085426.2 (g • w130661 c)) ^ μ₀ := by
      funext z
      rw [hT]
      exact Finset.prod_congr rfl fun w085426 _ => by rw [w168400 w144036 _ γ]
    obtain ⟨B, φ, hφ, w354342⟩ := w979691 P _ fun w085426 hab => by
      obtain ⟨ha, hb, -⟩ := (hP w085426).1 hab
      obtain ⟨-, h₂, hle, -⟩ := hm w085426.2 hb
      exact (w331015 w445303 _ A hcyc w091560 (w052041 γ⁻¹ ha)
        (w817848 h₂ hle)).pow μ₀
    exact ⟨B, φ, w990265 ▸ w354342, fun n => w095575 (hφ n)⟩
  · intro γ hγ
    obtain ⟨a, ha, hmem⟩ : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧
        (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) ∈ P := by
      by_contra hno
      push Not at hno
      have w264725 : ∀ a' : Fin 2 → ZMod p, ∃ U ∈ (w270725 c).image
          (fun U : SL(2, ℤ) => U.1.map ((↑) : ℤ → ZMod p)),
          ((g⁻¹ * γ⁻¹ * g).1.map ((↑) : ℤ → ZMod p)).mulVec a' =
            U.mulVec ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec a') := by
        intro a'
        rw [Matrix.one_mulVec]
        by_cases ha' : a' = 0
        · exact ⟨_, Finset.mem_image_of_mem _ (w351488 c), by simp [ha']⟩
        · have ha0 := w052041 g ha'
          have hnot := hno _ ha0
          rw [hP] at hnot
          simp only [not_and, not_forall, not_not] at hnot
          obtain ⟨U, hU, w494636⟩ := hnot ha0 (w052041 _ ha0)
          refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
          rw [w998075, w998075, w494636, w342486]
      obtain ⟨U, hU, w494636⟩ := w149453 p _ _ 1 (by omega)
        (Finset.card_image_le.trans (w542371 c)) w264725
      obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hU
      rw [mul_one] at w494636
      let red := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod p))
      have w418967 : red (g⁻¹ * γ⁻¹ * g) = red U₀ := Subtype.ext w494636
      have hδ : red (γ * g * U₀ * g⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, ← w418967]
        simp only [map_mul, map_inv]
        group
      refine hγ (γ * g * U₀ * g⁻¹) (congrArg Subtype.val hδ) ?_
      rw [mul_smul, mul_smul, mul_smul, inv_smul_smul, (w976367 c U₀).2 hU₀]
    obtain ⟨R, hR⟩ : ∃ R : ℍ → ℂ, ∀ z, R z = ∏ w085426 ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
        (w709496 (w944130 c) p w085426.1 z -
          w709496 (w944130 c) p w085426.2 (g • w130661 c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
    have hTR : ∀ z, T z = (w709496 (w944130 c) p a z -
        w709496 (w944130 c) p a (γ • g • w130661 c)) ^ μ₀ * R z := by
      intro z
      rw [hT, hR, ← Finset.mul_prod_erase P _ hmem, w168400 w144036 _ γ a]
    have w797648 : Continuous R := by
      have : R = fun z => ∏ w085426 ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
          (w709496 (w944130 c) p w085426.1 z -
            w709496 (w944130 c) p w085426.2 (g • w130661 c)) ^ μ₀ := funext hR
      rw [this]
      refine continuous_finsetProd _ fun w085426 hab => ?_
      have w110892 := ((hP w085426).1 (Finset.mem_of_mem_erase hab)).1
      exact ((w821677 _ w110892).continuous.sub continuous_const).pow μ₀
    set z₀ := γ • g • w130661 c with hz₀
    obtain ⟨C₁, ε₁, hC₁, hε₁, hlip⟩ := w055094 (w821677 a ha) z₀
    obtain ⟨ε₂, hε₂, w337904⟩ := Metric.continuous_iff.1 w797648 z₀ 1 one_pos
    refine ⟨C₁ ^ μ₀ * (‖R z₀‖ + 1), min ε₁ ε₂, lt_min hε₁ hε₂, fun z r hr hzr => ?_⟩
    have w110546 : dist z z₀ < ε₁ := hzr.trans_lt (hr.trans_le (min_le_left _ _))
    have w469865 : dist z z₀ < ε₂ := hzr.trans_lt (hr.trans_le (min_le_right _ _))
    have w184270 : ‖R z‖ ≤ ‖R z₀‖ + 1 := by
      have h1 := w337904 z w469865
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (R z) (R z₀)
      linarith
    have hfz : ‖w709496 (w944130 c) p a z - w709496 (w944130 c) p a z₀‖ ≤ C₁ * r :=
      (hlip z w110546).trans (mul_le_mul_of_nonneg_left hzr hC₁)
    rw [hTR, norm_mul, norm_pow]
    calc ‖w709496 (w944130 c) p a z - w709496 (w944130 c) p a z₀‖ ^ μ₀ * ‖R z‖
        ≤ (C₁ * r) ^ μ₀ * (‖R z₀‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) w184270 (norm_nonneg _)
            (pow_nonneg (mul_nonneg hC₁ (dist_nonneg.trans hzr)) _)
      _ = C₁ ^ μ₀ * (‖R z₀‖ + 1) * r ^ μ₀ := by ring
  · have hfac : ∀ w085426 ∈ P, ∃ h : w709496 (w944130 c) p w085426.1 τ -
        w709496 (w944130 c) p w085426.2 (g • w130661 c) ∈ K, v' ⟨_, h⟩ = 1 := by
      intro w085426 hab
      obtain ⟨ha, hb, hab'⟩ := (hP w085426).1 hab
      obtain ⟨h₁, h₂, -, hlt⟩ := hm w085426.1 ha
      obtain ⟨-, h₂', -, -⟩ := hm w085426.2 hb
      refine ⟨K.sub_mem h₁ h₂', ?_⟩
      have e : (⟨_, K.sub_mem h₁ h₂'⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        ext
        simp
      have hu := hsep w085426.1 w085426.2 ha hb hab' h₂ h₂'
      have hlt' : v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < v' (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        rw [hu]
        exact hlt
      rw [e, v'.map_add_eq_of_lt_right hlt', hu]
    have hTK : T τ ∈ K := by
      rw [hT]
      exact K.prod_mem fun w085426 hab => K.pow_mem (hfac w085426 hab).1 _
    refine ⟨hTK, ?_⟩
    have e : (⟨T τ, hTK⟩ : K) = ∏ w085426 ∈ P.attach, (⟨_, (hfac w085426.1 w085426.2).1⟩ : K) ^ μ₀ := by
      apply Subtype.ext
      change T τ = K.subtype _
      rw [map_prod, hT]
      simp only [map_pow]
      exact (Finset.prod_attach P (fun w085426 => (w709496 (w944130 c) p w085426.1 τ -
        w709496 (w944130 c) p w085426.2 (g • w130661 c)) ^ μ₀)).symm
    rw [e, map_prod]
    exact Finset.prod_eq_one fun w085426 _ => by rw [map_pow, (hfac w085426.1 w085426.2).2, one_pow]

end w387988
