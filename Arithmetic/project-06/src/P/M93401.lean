module
public import P.M40471
public import P.M74370
import P.M17568

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [InvolutiveNeg ι] {H H' : ι → ι → ℂ} {v w : ι → ℂ}

private def w127609 (Z X : ι) : ℂ := (if X = Z then 1 else 0) - if X = -Z then 1 else 0

private theorem w318205 (Z : ι) (w : ι → ℂ) : ∑ X, w127609 Z X * w X = w Z - w (-Z) := by
  simp [w127609, sub_mul, Finset.sum_sub_distrib]

private theorem w807930 (hH : ∀ Z, H (-Z) = H Z) (w573381 : ∀ Z, v (-Z) = v Z) :
    (Matrix.of fun Z X => H Z X + w127609 Z X) *ᵥ w = v ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have key : ∀ Z, ((Matrix.of fun Z X => H Z X + w127609 Z X) *ᵥ w) Z =
      ∑ X, H Z X * w X + (w Z - w (-Z)) := fun Z => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      w318205]
  refine ⟨fun h => ?_, fun h => funext fun Z => by rw [key, h.2, h.1, sub_self, add_zero]⟩
  have h1 : ∀ Z, ∑ X, H Z X * w X + (w Z - w (-Z)) = v Z := fun Z =>
    (key Z).symm.trans (congrFun h Z)
  have h2 : ∀ X, w (-X) = w X := fun X => by
    have ha := h1 X
    have hb := h1 (-X)
    rw [hH, w573381, neg_neg] at hb
    linear_combination (hb - ha) / 2
  exact ⟨h2, fun Z => by simpa [h2] using h1 Z⟩

private theorem w725303 (hH : ∀ Z, H (-Z) = H Z) :
    (Matrix.of fun Z X => H Z X + w127609 Z X).det ≠ 0 ↔
      ∀ w : ι → ℂ, (∀ X, w (-X) = w X) → (∀ Z, ∑ X, H Z X * w X = 0) → w = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [w807930 (v := 0) hH fun _ => rfl, Pi.zero_apply]
  push Not
  exact ⟨fun h w h1 h2 => by_contra fun h0 => (h w h0 h1).elim fun Z w512847 => w512847 (h2 Z),
    fun h w h0 h1 => by_contra fun hn => h0 (h w h1 (by simpa using hn))⟩

private theorem w045357 (hH : ∀ Z, H (-Z) = H Z) (w573381 : ∀ Z, v (-Z) = v Z)
    (hD : (Matrix.of fun Z X => H Z X + w127609 Z X).det ≠ 0) :
    (Matrix.of fun Z X => H Z X + w127609 Z X)⁻¹ *ᵥ v = w ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have hu := isUnit_iff_ne_zero.mpr hD
  rw [← w807930 hH w573381]
  constructor <;> rintro rfl
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

private theorem w629345 (hH : ∀ Z, H (-Z) = H Z) (w837062 : ∀ Z, H' (-Z) = H' Z)
    (L : (ι → ℂ) → ι → ℂ) (hL : ∀ w Z, ∑ X, H' Z X * w X = ∑ X, H Z X * L w X)
    (heven : ∀ w, (∀ X, w (-X) = w X) → ∀ X, L w (-X) = L w X) (hinj : ∀ w, L w = 0 → w = 0)
    (hD : (Matrix.of fun Z X => H Z X + w127609 Z X).det ≠ 0) :
    (Matrix.of fun Z X => H' Z X + w127609 Z X).det ≠ 0 :=
  (w725303 w837062).mpr fun w hw h0 =>
    hinj w ((w725303 hH).mp hD _ (heven w hw) fun Z => (hL w Z).symm.trans (h0 Z))

end Linear

section w730371

open scoped Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ι → ℍ → ℂ} {V : ι → ℍ → ℂ}

private theorem w754050 (hM : ∀ i k, MDiff (M i k)) :
    MDiff fun τ : ℍ => (Matrix.of fun i k => M i k τ).det := by
  have : (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det) =
      ∑ σ : Equiv.Perm ι, (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, M (σ i) i := by
    funext τ
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact MDifferentiable.sum fun σ _ =>
    mdifferentiable_const.mul (MDifferentiable.prod fun i _ => hM _ _)

private theorem w401655 (hM : ∀ i k, MDiff (M i k)) (hV : ∀ i, MDiff (V i))
    (k : ι) {τ : ℍ} (hτ : (Matrix.of fun i k => M i k τ).det ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) τ := by
  have : (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) =
      (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det)⁻¹ *
        fun τ : ℍ => (Matrix.of fun i l => (if l = k then V i else M i l) τ).det := by
    funext τ
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul,
      Pi.mul_apply, Pi.inv_apply]
    congr 2
    ext i l
    by_cases h : l = k <;> simp [h]
  rw [this]
  refine ((w754050 hM τ).inv hτ).mul (w754050 (fun i l => ?_) τ)
  split_ifs
  exacts [hV i, hM i l]

end w730371

section Series

open Function.Periodic

private theorem w163998 {c : ℤ → ℂ} {A K : ℕ} (hc : ∀ m : ℤ, m < -(A : ℤ) → c m = 0)
    (hAK : A ≤ K) {q s : ℂ} (h : HasSum (fun n : ℕ => c ((n : ℤ) - A) * q ^ n) (q ^ A * s)) :
    HasSum (fun n : ℕ => c ((n : ℤ) - K) * q ^ n) (q ^ K * s) := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hAK
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hc _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  refine (hasSum_nat_add_iff' B).mp ?_
  rw [hz, sub_zero]
  convert h.mul_left (q ^ B) using 1
  · funext n
    rw [show ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A by push_cast; ring, pow_add]
    ring
  · ring

private theorem w220613 {N : ℕ} (hN : 0 < N) {u : ℕ → ℂ} {q s : ℂ}
    (h : HasSum (fun k => u k * (q ^ N) ^ k) s) :
    HasSum (fun n => (if N ∣ n then u (n / N) else 0) * q ^ n) s := by
  refine ((mul_right_injective₀ hN.ne').hasSum_iff fun n hn => ?_).mp ?_
  · rw [ite_eq_right, zero_mul]
    rintro ⟨k, rfl⟩
    exact hn ⟨k, rfl⟩
  · convert h using 1
    funext k
    simp [Nat.mul_div_cancel_left k hN, pow_mul]

variable {ι : Type*} [Fintype ι] {N E : ℕ} {g : ℕ → ι → ℂ}

private def w495303 (N E : ℕ) (g : ℕ → ι → ℂ) (f : ι → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop :=
  ∃ (φ : ι → ℕ → ℂ) (ψ : ℕ → ℂ),
    (∀ k (τ : ℍ), HasSum (fun n => φ k n * qParam N τ ^ n) (qParam N τ ^ E * f k τ)) ∧
    (∀ τ : ℍ, HasSum (fun n => ψ n * qParam N τ ^ n) (qParam N τ ^ E * Ψ τ)) ∧
    ∀ n, ∑ k, ∑ m ∈ Finset.range (n + 1), φ k (n - m) * g m k = ψ n

private theorem w495303.v078602 {κ : Type*} [Fintype κ] {f : κ → ι → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, w495303 N E g (f i) (Ψ i)) (a : κ → ℂ) :
    w495303 N E g (fun k τ => ∑ i, a i * f i k τ) fun τ => ∑ i, a i * Ψ i τ := by
  choose φ ψ hφ hψ hg using h
  refine ⟨fun k n => ∑ i, a i * φ i k n, fun n => ∑ i, a i * ψ i n, fun k τ => ?_, fun τ => ?_,
    fun n => ?_⟩
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hφ i k τ).mul_left (a i)
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hψ i τ).mul_left (a i)
  · simp only [← hg, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

private theorem w495303.w586621 [DecidableEq ι] [InvolutiveNeg ι] {f : ι → ℍ → ℂ}
    {Ψ : ℍ → ℂ} (h : w495303 N E g f Ψ) (hg : ∀ m X, g m (-X) = g m X) (Z : ι) :
    w495303 N E g (fun X τ => f X τ + w127609 Z X) Ψ := by
  obtain ⟨φ, ψ, hφ, hψ, hfg⟩ := h
  refine ⟨fun X n => φ X n + (if n = E then 1 else 0) * w127609 Z X, ψ, fun X τ => ?_, hψ,
    fun n => ?_⟩
  · have h1 : HasSum (fun n => (if n = E then 1 else 0) * w127609 Z X * qParam N τ ^ n)
        (qParam N τ ^ E * w127609 Z X) := by
      convert hasSum_single (f := fun n => (if n = E then 1 else 0) * w127609 Z X * qParam N τ ^ n)
        E (fun n hn => by simp [hn]) using 1
      simp [mul_comm]
    simpa only [add_mul, mul_add] using (hφ X τ).add h1
  · simp only [add_mul, Finset.sum_add_distrib, hfg, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, w318205, hg, sub_self, mul_zero, Finset.sum_const_zero,
      add_zero]

end Series

variable {p : ℕ} [Fact p.Prime]

section Fourier

private theorem w774080 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w624301 X Y = w624301 Y X := by
  simp [w624301, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem w213623 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w624301 (-X) Y = -w624301 X Y := by
  simp [w624301]

private theorem w896594 (f w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ∑ X, w390277 f X * w X = ∑ X, f X * w390277 w X := by
  simp only [w390277, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  rw [w774080]
  ring

private theorem w655069 {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ X, w (-X) = w X)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : w390277 w (-X) = w390277 w X := by
  unfold w390277
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun Y => ?_
  rw [Equiv.neg_apply, hw, w213623, w774080 X (-Y), w213623, w774080 Y]

private theorem w277516 (hL : w286646)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w390277 (w390277 w) X = w (-X) := by
  rw [← (hL p).1 w X]
  simp only [w390277, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
  ring

private theorem w959851 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (-X).det = X.det := by
  rw [Matrix.det_neg]
  simp

private theorem w777214 (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  rw [modular_S_smul, modular_S_smul]
  ext
  simp

private theorem w638155 (a : ZMod p) : ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private theorem w016627.w571537 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : w016627 F A c)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    F X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * F X τ := by
  obtain ⟨⟨-, hs⟩, -, hcong⟩ := h X
  have hζ : ∀ n : ℕ, w996617 p ^ n = ZMod.stdAddChar (n : ZMod p) := fun n => by
    rw [w996617, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  have h1 := hs (ModularGroup.T • τ)
  rw [w810518] at h1
  have h2 := (hs τ).mul_left (ZMod.stdAddChar ((A : ZMod p) - X.det))
  have h3 : (w996617 p * Function.Periodic.qParam p τ) ^ A * F X (ModularGroup.T • τ) =
      ZMod.stdAddChar ((A : ZMod p) - X.det) * (Function.Periodic.qParam p τ ^ A * F X τ) := by
    refine h1.unique ?_
    convert h2 using 1
    funext n
    by_cases hn : (((n : ℤ) - A : ℤ) : ZMod p) = -X.det
    · rw [mul_pow, hζ, show (A : ZMod p) - X.det = n by push_cast at hn; linear_combination -hn]
      ring
    · simp [hcong _ hn]
  have h4 : ZMod.stdAddChar (A : ZMod p) * Function.Periodic.qParam p τ ^ A ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one (w638155 _))
      (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
  refine mul_left_cancel₀ h4 ?_
  rw [mul_pow, hζ, sub_eq_add_neg, AddChar.map_add_eq_mul] at h3
  linear_combination h3

end Fourier

section w206550

open Function.Periodic Filter
open scoped Manifold

variable {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}

private theorem w815437 (z : ℂ) : qParam (1 : ℕ) z = qParam (p : ℝ) z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul, Nat.cast_one, Complex.ofReal_one,
    Complex.ofReal_natCast]
  congr 1
  field_simp

private theorem w552380 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A d K : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : w016627 F A c)
    (hg : ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → g m X = 0) {P : Polynomial ℂ} {b : ℕ → ℂ}
    (hb : w935909 1 d (fun τ => P.eval (w949631 τ)) b)
    (w286148 : ∀ n : ℤ, w009098 A c g n = if 0 ≤ n + d then n * b (n + d).toNat else 0)
    (hK : A + d ≤ K) : w495303 p (p * K) g F (w404567 P) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hAK : A ≤ p * K := (le_of_add_le_left hK).trans (Nat.le_mul_of_pos_left K hp)
  refine ⟨fun X n => c ((n : ℤ) - (p * K : ℕ)) X,
    fun n => if p ∣ n then w009098 A c g (((n / p : ℕ) : ℤ) - K) else 0,
    fun X τ => w163998 (c := fun m => c m X) (hc X).2.1 hAK ((hc X).1.2 τ), fun τ => ?_,
    fun n => ?_⟩
  · refine w220613 hp (u := fun k => w009098 A c g ((k : ℤ) - K)) ?_
    rw [pow_mul, ← w815437]
    refine w163998 (A := d) (fun m hm => ?_) (le_of_add_le_right hK) ?_
    · rw [w286148, ite_eq_right (by omega)]
    · simpa [w286148] using w962908 hb τ
  · beta_reduce
    split_ifs with hn
    · obtain ⟨s, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left s hp, w009098]
      refine Finset.sum_congr rfl fun X _ => ?_
      have w116322 : (A : ℤ) ≤ p * K := by exact_mod_cast hAK
      have hs : (0 : ℤ) ≤ p * s := by positivity
      have e : ((s : ℤ) - K) * p = p * s - p * K := by ring
      rw [e]
      symm
      refine (Finset.sum_subset (Finset.range_subset_range.mpr (by
        have : ((p * s : ℕ) : ℤ) = p * s := Nat.cast_mul p s
        omega)) fun m _ hm => ?_).trans (Finset.sum_congr rfl fun m hm => ?_)
      · rw [(hc X).2.1 _ (by simp only [Finset.mem_range] at hm; omega), zero_mul]
      · rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
        push_cast
        ring_nf
    · refine Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun m hm => ?_
      by_cases hm' : (m : ZMod p) = X.det
      · rw [(hc X).2.2 _ fun h => hn ?_, zero_mul]
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))] at h
        push_cast at h
        rw [← ZMod.natCast_eq_zero_iff]
        rw [ZMod.natCast_self] at h
        linear_combination h + hm'
      · rw [hg m X hm', mul_zero]

private structure w093434 (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop where
  w175600 : ∀ X, MDiff (f X)
  w014214 : MDiff Ψ
  w525100 : ∀ X τ, f X (ModularGroup.S • τ) = w390277 (fun Y => f Y τ) X
  w061610 : ∀ X τ, f X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * f X τ
  w670088 : ∀ τ, Ψ (ModularGroup.S • τ) = (τ : ℂ) ^ 2 * Ψ τ
  w442861 : ∀ τ, Ψ (ModularGroup.T • τ) = Ψ τ
  w433768 : ∀ᶠ K in atTop, w495303 p (p * K) g f Ψ

private theorem w093434.v078602 {κ : Type*} [Fintype κ]
    {f : κ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, w093434 g (f i) (Ψ i)) (a : κ → ℂ) :
    w093434 g (fun X τ => ∑ i, a i * f i X τ) fun τ => ∑ i, a i * Ψ i τ where
  w175600 X := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul ((h i).w175600 X) using 1
    funext τ
    simp
  w014214 := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul (h i).w014214 using 1
    funext τ
    simp
  w525100 X τ := by
    simp only [(h _).w525100, w390277, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun i _ => by ring
  w061610 X τ := by simp only [(h _).w061610, Finset.mul_sum, mul_left_comm (a _)]
  w670088 τ := by simp only [(h _).w670088, Finset.mul_sum, mul_left_comm (a _)]
  w442861 τ := by simp only [(h _).w442861]
  w433768 := (eventually_all.mpr fun i => (h i).w433768).mono fun _ hK => w495303.v078602 hK a

variable {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}

private theorem w148152 (w605702 : ∀ P ∈ w431246 p ⊔ w367238 p, lam P = 0) :
    (∀ m X, w006719 lam m (-X) = w006719 lam m X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → w006719 lam m X = 0 := by
  refine ⟨fun m X => ?_, fun m X hm => ?_⟩
  · have := w605702 _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨m, X, rfl⟩)))
    rw [map_sub, sub_eq_zero] at this
    rw [w006719, w006719, this]
  · rw [w006719, w605702 _ (Submodule.mem_sup_right
      (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))), Rat.cast_zero]

private theorem w935269.w248028 (hL : w286646) (w725057 : w871048) {a : ℕ → ℤ}
    (ha : w935909 1 1 w949631 fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (w605702 : ∀ P ∈ w431246 p ⊔ w367238 p, lam P = 0)
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : w935269 F) :
    ∃ P : Polynomial ℂ, w093434 (w006719 lam) F (w404567 P) := by
  obtain ⟨A, c, hc⟩ := hF.1.1
  obtain ⟨P, b, hb, w286148⟩ := w376231 w725057 ha ha0 lam w605702 hF hc
  exact ⟨P, fun X => (hc X).1.1, w882548 hb.1, hF.1.2, hc.w571537,
    w556398 w725057 hb.1, w546607 w725057, (eventually_ge_atTop _).mono fun K hK =>
      w552380 hc (w148152 w605702).2 hb w286148 hK⟩

private theorem w388503 (hL : w286646) (hW : w341627)
    (hE : w032589) (hG : w673922) (hS : w786731) (w513829 : w207341)
    (w725057 : w871048) {a : ℕ → ℤ} (ha : w935909 1 1 w949631 fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (w605702 : ∀ P ∈ w431246 p ⊔ w367238 p, lam P = 0) :
    ∃ (H : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
      (V : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), (∀ Z, w093434 (w006719 lam) (H Z) (V Z)) ∧
      (∀ Z, H (-Z) = H Z) ∧ (∀ Z, V (-Z) = V Z) ∧
      ∃ τ, (Matrix.of fun Z X => H Z X τ + w127609 Z X).det ≠ 0 := by
  obtain ⟨τ₁, hτ₁⟩ := w725057.1 1
  have key : ∀ v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ,
      ∃ (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ),
        (∀ X, v (-X) = v X) → w093434 (w006719 lam) f Ψ ∧ ∀ X, f X τ₁ = v X := by
    intro v
    by_cases w573381 : ∀ X, v (-X) = v X
    · obtain ⟨n, F, s, hF, hs⟩ := w017363 hW hE hG hS w513829
        (τ₁ := τ₁) (by rw [hτ₁]; norm_num) (by rw [hτ₁]; norm_num) v w573381
      choose P hP using fun i => (hF i).w248028 hL w725057 ha ha0 w605702
      exact ⟨_, _, fun _ => ⟨w093434.v078602 hP s, hs⟩⟩
    · exact ⟨0, 0, fun h => absurd h w573381⟩
  choose f Ψ hf using key
  let v : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun Z X =>
    (if X = Z then 1 else 0) + if X = -Z then 1 else 0
  have w573381 : ∀ Z X, v Z (-X) = v Z X := fun Z X => by
    simp only [v, neg_eq_iff_eq_neg (a := X), neg_neg, add_comm]
  have hv' : ∀ Z, v (-Z) = v Z := fun Z => funext fun X => by simp only [v, neg_neg, add_comm]
  refine ⟨fun Z => f (v Z), fun Z => Ψ (v Z), fun Z => (hf _ (w573381 Z)).1,
    fun Z => congrArg f (hv' Z), fun Z => congrArg Ψ (hv' Z), τ₁, ?_⟩
  have : (Matrix.of fun Z X => f (v Z) X τ₁ + w127609 Z X) = Matrix.diagonal fun _ => 2 := by
    ext Z X
    rw [Matrix.of_apply, (hf _ (w573381 Z)).2, Matrix.diagonal_apply]
    simp only [v, w127609, eq_comm (a := Z)]
    split_ifs <;> norm_num
  rw [this, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => two_ne_zero

end w206550

open scoped Manifold in
theorem w511799 (hL : w286646) (hW : w341627) (hE : w032589) (hG : w673922) (hS : w786731) (w513829 : w207341)
    (w725057 : w871048) {a : ℕ → ℤ} (ha : w935909 1 1 w949631 (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (w605702 : ∀ P ∈ w431246 p ⊔ w367238 p, lam P = 0) :
    ∃ (D : ℍ → ℂ) (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), MDiff D ∧ (∃ τ, D τ ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G X) τ) ∧
      (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0) ∧ (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
        (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-w624301 X Y) * G Y τ)) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ) ∧
      (∀ F, w935269 F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
        ∑ X, F X τ * G X τ = w404567 P τ) ∧
      ∃ y₀ : ℝ, ∀ τ : ℍ, y₀ < τ.im → D τ ≠ 0 ∧
        ∀ X, HasSum (fun m => w006719 lam m X * Function.Periodic.qParam p τ ^ m) (G X τ) := by
  obtain ⟨H, V, w760078, hH, hV, τ₀, w242663⟩ :=
    w388503 hL hW hE hG hS w513829 w725057 ha ha0 w605702
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have w837062 : ∀ τ Z, (fun X => H (-Z) X τ) = fun X => H Z X τ := fun τ Z => by rw [hH]
  have w050337 : ∀ τ w, (Matrix.of fun Z X => H Z X τ + w127609 Z X).det ≠ 0 →
      ((Matrix.of fun Z X => H Z X τ + w127609 Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w ↔
        (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X τ * w X = V Z τ) :=
    fun τ w => w045357 (w837062 τ) fun Z => congrFun (hV Z) τ
  have hM : ∀ Z X, MDiff fun τ => H Z X τ + w127609 Z X := fun Z X =>
    ((w760078 Z).w175600 X).add mdifferentiable_const
  obtain ⟨K, hK⟩ := (Filter.eventually_all.mpr fun Z => (w760078 Z).w433768).exists
  choose μ ν hμ hν hg using fun Z => (hK Z).w586621 (w148152 w605702).1 Z
  have w488704 : ∀ τ w Z, ∑ X, H Z X (ModularGroup.S • τ) * w X = ∑ X, H Z X τ * w390277 w X :=
    fun τ w Z => by simp only [(w760078 Z).w525100, w896594]
  have w073776 : ∀ (τ : ℍ) (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) Z,
      ∑ X, H Z X (ModularGroup.T • τ) * (ZMod.stdAddChar X.det * w X) = ∑ X, H Z X τ * w X :=
    fun τ w Z => Finset.sum_congr rfl fun X _ => by
      rw [(w760078 Z).w061610]
      linear_combination H Z X τ * w X * w638155 X.det
  have w713276 : ∀ b : ZMod p, ZMod.stdAddChar b ≠ 0 := fun b =>
    left_ne_zero_of_mul_eq_one (w638155 b)
  have w868476 : ∀ τ, (Matrix.of fun Z X => H Z X τ + w127609 Z X).det ≠ 0 →
      (Matrix.of fun Z X => H Z X (ModularGroup.S • τ) + w127609 Z X).det ≠ 0 := fun τ =>
    w629345 (w837062 τ) (w837062 _) w390277 (w488704 τ) (fun _ => w655069)
      fun w hw => funext fun X => by
        have := w277516 hL w (-X)
        rw [hw, neg_neg] at this
        simpa [w390277] using this.symm
  have w432260 : ∀ τ, (Matrix.of fun Z X => H Z X τ + w127609 Z X).det ≠ 0 ↔
      (Matrix.of fun Z X => H Z X (ModularGroup.T • τ) + w127609 Z X).det ≠ 0 := fun τ =>
    ⟨w629345 (w837062 τ) (w837062 _) (fun w X => ZMod.stdAddChar (-X.det) * w X)
      (fun w Z => Finset.sum_congr rfl fun X _ => by rw [(w760078 Z).w061610]; ring)
      (fun w hw X => by rw [hw, w959851])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (w713276 _),
    w629345 (w837062 _) (w837062 τ) (fun w X => ZMod.stdAddChar X.det * w X)
      (fun w Z => (w073776 τ w Z).symm) (fun w hw X => by rw [hw, w959851])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (w713276 _)⟩
  refine ⟨fun τ => (Matrix.of fun Z X => H Z X τ + w127609 Z X).det,
    fun X τ => ((Matrix.of fun Z X => H Z X τ + w127609 Z X)⁻¹ *ᵥ fun Z => V Z τ) X,
    w754050 hM, ⟨τ₀, w242663⟩,
    fun X τ hτ => w401655 hM (fun Z => (w760078 Z).w014214) X hτ,
    fun τ => ⟨w868476 τ, fun h => by simpa only [w777214] using w868476 _ h⟩, w432260,
    fun X τ hτ => ?_, fun X τ hτ => ?_, fun F hF => ?_, w544877 hp hμ hν hg w242663⟩
  · obtain ⟨heven, w286148⟩ := (w050337 τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + w127609 Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    have := (w050337 _ (fun X => (τ : ℂ) ^ 2 * w390277 w X) (w868476 τ hτ)).mpr
      ⟨fun X => by rw [w655069 heven], fun Z => by
        simp only [mul_left_comm _ ((τ : ℂ) ^ 2), ← Finset.mul_sum]
        rw [w488704, (w760078 Z).w670088, ← w286148]
        simp only [w277516 hL, heven]⟩
    rw [this]
    beta_reduce
    rw [← w655069 heven, w390277]
    simp only [w213623]
  · obtain ⟨heven, w286148⟩ := (w050337 τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + w127609 Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    exact congrFun ((w050337 _ (fun X => ZMod.stdAddChar X.det * w X) ((w432260 τ).mp hτ)).mpr
      ⟨fun X => by rw [heven, w959851], fun Z => by rw [w073776, w286148, (w760078 Z).w442861]⟩) X
  · obtain ⟨P, hP⟩ := hF.w248028 hL w725057 ha ha0 w605702
    obtain ⟨K', φ, ψ, hφ, hψ, hfg⟩ := hP.w433768.exists
    exact ⟨P, fun τ hτ => w810848 hp hμ hν hg hφ hψ hfg hτ⟩

end w387988
