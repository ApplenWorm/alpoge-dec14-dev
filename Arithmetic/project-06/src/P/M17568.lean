module
public import P.M19468

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real PowerSeries Function.Periodic Filter Topology

section w972571

theorem w759790 (f g : PowerSeries ℂ) (z : ℂ) (n : ℕ) :
    coeff n (f * g) * z ^ n =
      ∑ k ∈ Finset.range (n + 1), coeff k f * z ^ k * (coeff (n - k) g * z ^ (n - k)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show z ^ n = z ^ k * z ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk']]
  ring

noncomputable def w468861 (z : ℂ) : Subring (PowerSeries ℂ) where
  carrier := {f | Summable fun n => ‖coeff n f * z ^ n‖}
  mul_mem' {f g} hf hg := by
    refine (summable_norm_sum_mul_range_of_summable_norm hf hg).congr fun n => ?_
    rw [w759790]
  one_mem' := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [coeff_one, hn]
  add_mem' {f g} hf hg := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hf.add hg)
    rw [map_add, add_mul]
    exact norm_add_le _ _
  zero_mem' := by simp
  neg_mem' {f} hf := by simpa using hf


theorem w432926 {z : ℂ} {f : PowerSeries ℂ} :
    f ∈ w468861 z ↔ Summable fun n => ‖coeff n f * z ^ n‖ := Iff.rfl

noncomputable def w833639 (z : ℂ) : w468861 z →+* ℂ where
  toFun f := ∑' n, coeff n (f : PowerSeries ℂ) * z ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn => by simp [coeff_one, hn]]
    simp
  map_mul' f g := by
    simp only [Subring.coe_mul]
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm f.2 g.2]
    exact tsum_congr fun n => w759790 _ _ z n
  map_zero' := by simp
  map_add' f g := by
    simp only [Subring.coe_add, map_add, add_mul]
    exact f.2.of_norm.tsum_add g.2.of_norm

theorem w848501 {z : ℂ} (f : w468861 z) :
    HasSum (fun n => coeff n (f : PowerSeries ℂ) * z ^ n) (w833639 z f) :=
  f.2.of_norm.hasSum

theorem w699156 {z : ℂ} (f : w468861 z) {s : ℂ}
    (h : HasSum (fun n => coeff n (f : PowerSeries ℂ) * z ^ n) s) : w833639 z f = s :=
  (w848501 f).unique h

theorem w770699 {z : ℂ} (hz : z ≠ 0) {f : PowerSeries ℂ} (k : ℕ)
    (h : X ^ k * f ∈ w468861 z) : f ∈ w468861 z := by
  rw [w432926] at h ⊢
  have h' := (summable_nat_add_iff k).mpr h
  refine (h'.mul_left ‖z ^ k‖⁻¹).congr fun n => ?_
  simp only [coeff_X_pow_mul, norm_mul, pow_add]
  field_simp [norm_ne_zero_iff.mpr (pow_ne_zero k hz)]

theorem w098219 {z : ℂ} (k : ℕ) (f : w468861 z)
    (h : X ^ k * (f : PowerSeries ℂ) ∈ w468861 z) :
    w833639 z ⟨_, h⟩ = z ^ k * w833639 z f := by
  have hX : (X : PowerSeries ℂ) ^ k ∈ w468861 z := by
    refine summable_of_ne_finset_zero (s := {k}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [coeff_X_pow, hn]
  have e : (⟨_, h⟩ : w468861 z) = ⟨_, hX⟩ * f := rfl
  rw [e, map_mul]
  congr 1
  refine w699156 _ ?_
  rw [show z ^ k = coeff k (X ^ k : PowerSeries ℂ) * z ^ k by simp]
  exact hasSum_single k fun n hn => by simp [coeff_X_pow, hn]

theorem w711239 {N : ℕ} (hN : 0 < N) {φ : ℕ → ℂ}
    (h : ∀ τ : ℍ, Summable fun n => φ n * qParam N τ ^ n) (τ : ℍ) :
    Summable fun n => ‖φ n * qParam N τ ^ n‖ := by
  let τ' : ℍ := ⟨((τ.im / 2 : ℝ) : ℂ) * Complex.I, by simpa using τ.im_pos⟩
  have hq : ‖qParam N (τ : ℂ)‖ = ‖qParam N (τ' : ℂ)‖ ^ 2 := by
    rw [norm_qParam, norm_qParam, ← Real.exp_nat_mul]
    congr 1
    simp only [τ', Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, mul_one, UpperHalfPlane.coe_im]
    push_cast
    ring
  obtain ⟨C, hC⟩ := (h τ').tendsto_atTop_zero.norm.bddAbove_range
  have hr : ‖qParam N (τ' : ℂ)‖ < 1 := norm_qParam_lt_one (by exact_mod_cast hN) τ'.im_pos
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left C)
  have h1 : ‖φ n‖ * ‖qParam N (τ' : ℂ)‖ ^ n ≤ C := by
    simpa [norm_mul, norm_pow] using hC ⟨n, rfl⟩
  rw [norm_mul, norm_pow, hq]
  calc ‖φ n‖ * (‖qParam N (τ' : ℂ)‖ ^ 2) ^ n
      = ‖φ n‖ * ‖qParam N (τ' : ℂ)‖ ^ n * ‖qParam N (τ' : ℂ)‖ ^ n := by ring
    _ ≤ C * ‖qParam N (τ' : ℂ)‖ ^ n := by gcongr

theorem w213302 {u : PowerSeries ℂ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hu : u ∈ w468861 z₀) (hu0 : constantCoeff u ≠ 0) :
    ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ → u⁻¹ ∈ w468861 z := by
  set C := ∑' n, ‖coeff n u * z₀ ^ n‖ with w517777
  set R := max ‖z₀‖⁻¹ 1 with w726349
  have hR1 : 1 ≤ R := le_max_right _ _
  have hC : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
  have hb : ∀ n, ‖coeff n u‖ ≤ C * R ^ n := by
    intro n
    have h1 : ‖coeff n u * z₀ ^ n‖ ≤ C := hu.le_tsum n fun _ _ => norm_nonneg _
    have h2 : ‖coeff n u‖ = ‖coeff n u * z₀ ^ n‖ * ‖z₀‖⁻¹ ^ n := by
      rw [norm_mul, norm_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz₀),
        one_pow, mul_one]
    rw [h2]
    exact mul_le_mul h1 (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (le_max_left _ _) n)
      (by positivity) hC
  set K := ‖constantCoeff u‖⁻¹ with w423438
  have hK : 0 < K := inv_pos.mpr (norm_pos_iff.mpr hu0)
  set L := 2 * K * (C + 1) with w842274
  set t := 2 * K * C + 2 with w709570
  have w038255 : 1 < t := by nlinarith [mul_nonneg hK.le hC]
  have w733085 : 1 ≤ t * R := by nlinarith
  have w573381 : ∀ n, ‖coeff n u⁻¹‖ ≤ L * (t * R) ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    have hmul := congrArg (coeff n) (PowerSeries.mul_inv_cancel u hu0)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i u * coeff j u⁻¹),
      Finset.sum_range_succ', Nat.sub_zero, coeff_zero_eq_constantCoeff_apply] at hmul
    have hrec : coeff n u⁻¹ = (constantCoeff u)⁻¹ * (coeff n (1 : PowerSeries ℂ) -
        ∑ k ∈ Finset.range n, coeff (k + 1) u * coeff (n - (k + 1)) u⁻¹) := by
      rw [← hmul]
      field_simp
      ring
    have w220495 : ∀ k ∈ Finset.range n, ‖coeff (k + 1) u * coeff (n - (k + 1)) u⁻¹‖ ≤
        C * L * R ^ n * t ^ (n - 1 - k) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [norm_mul]
      calc ‖coeff (k + 1) u‖ * ‖coeff (n - (k + 1)) u⁻¹‖
          ≤ (C * R ^ (k + 1)) * (L * (t * R) ^ (n - (k + 1))) :=
            mul_le_mul (hb _) (ih _ (by omega)) (norm_nonneg _) (by positivity)
        _ = C * L * (R ^ (k + 1) * R ^ (n - 1 - k)) * t ^ (n - 1 - k) := by
            rw [show n - (k + 1) = n - 1 - k by omega, mul_pow]; ring
        _ = C * L * R ^ n * t ^ (n - 1 - k) := by
            rw [← pow_add, show k + 1 + (n - 1 - k) = n by omega]
    have w969259 : ∑ k ∈ Finset.range n, t ^ (n - 1 - k) ≤ t ^ n / (t - 1) := by
      rw [Finset.sum_range_reflect (fun j => t ^ j) n, le_div_iff₀ (by linarith), geom_sum_mul]
      linarith
    have w313712 : ‖coeff n (1 : PowerSeries ℂ)‖ ≤ 1 := by
      rw [coeff_one]; split_ifs <;> simp
    have hsum : ‖∑ k ∈ Finset.range n, coeff (k + 1) u * coeff (n - (k + 1)) u⁻¹‖ ≤
        C * L * R ^ n * (t ^ n / (t - 1)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum w220495).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left w969259 (by positivity)
    rw [hrec, norm_mul, norm_inv, ← w423438]
    have hKC : K * C / (t - 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg hK.le hC]
    calc K * ‖coeff n (1 : PowerSeries ℂ) - ∑ k ∈ Finset.range n, coeff (k + 1) u * coeff (n - (k + 1)) u⁻¹‖
        ≤ K * (1 + C * L * R ^ n * (t ^ n / (t - 1))) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add w313712 hsum)) hK.le
      _ = K + (K * C / (t - 1)) * (L * (t * R) ^ n) := by rw [mul_pow]; field_simp
      _ ≤ L / 2 * (t * R) ^ n + 1 / 2 * (L * (t * R) ^ n) := by
          gcongr
          · calc K ≤ L / 2 := by rw [w842274]; nlinarith [mul_nonneg hK.le hC]
              _ = L / 2 * 1 := (mul_one _).symm
              _ ≤ L / 2 * (t * R) ^ n := by gcongr; exact one_le_pow₀ w733085
      _ = L * (t * R) ^ n := by ring
  refine ⟨1 / (2 * (t * R)), by positivity, fun z hz => ?_⟩
  have hz' : t * R * ‖z‖ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hz; nlinarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left L)
  rw [norm_mul, norm_pow]
  calc ‖coeff n u⁻¹‖ * ‖z‖ ^ n ≤ L * (t * R) ^ n * ‖z‖ ^ n := by gcongr; exact w573381 n
    _ = L * (t * R * ‖z‖) ^ n := by rw [mul_pow (t * R)]; ring
    _ ≤ L * (1 / 2) ^ n := by gcongr

end w972571


section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem w052612 {a : ι → ℕ → ℂ} {g : ℕ → ι → ℂ} {b : ℕ → ℂ}
    (h : ∀ n, ∑ k, ∑ m ∈ Finset.range (n + 1), a k (n - m) * g m k = b n) :
    ∑ k, mk (a k) * mk (fun m => g m k) = mk b := by
  ext n
  rw [map_sum, coeff_mk, ← h n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk fun m => g m k) * coeff j (mk (a k)))]
  simp only [coeff_mk]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem w491422 {z : ℂ} {Mf : Matrix ι ι (PowerSeries ℂ)} {w385731 : ι → PowerSeries ℂ}
    (hM : ∀ i k, Mf i k ∈ w468861 z) (hV : ∀ i, w385731 i ∈ w468861 z)
    {A : Matrix ι ι ℂ} {v : ι → ℂ} (hA : ∀ i k, w833639 z ⟨_, hM i k⟩ = A i k)
    (w573381 : ∀ i, w833639 z ⟨_, hV i⟩ = v i) :
    ∃ (hd : Mf.det ∈ w468861 z) (hh : ∀ k, (Mf.adjugate *ᵥ w385731) k ∈ w468861 z),
      w833639 z ⟨_, hd⟩ = A.det ∧ ∀ k, w833639 z ⟨_, hh k⟩ = (A.adjugate *ᵥ v) k := by
  let w618418 : Matrix ι ι (w468861 z) := Matrix.of fun i k => ⟨Mf i k, hM i k⟩
  let w117315 : ι → w468861 z := fun i => ⟨w385731 i, hV i⟩
  have e1 : (w468861 z).subtype.mapMatrix w618418 = Mf := by ext; rfl
  have e2 : (w833639 z).mapMatrix w618418 = A := by ext i k; exact hA i k
  have w694113 : (w833639 z) ∘ w117315 = v := funext w573381
  have hd : Mf.det = (w618418.det : PowerSeries ℂ) := by
    rw [← e1, ← RingHom.map_det]; rfl
  have hh : ∀ k, (Mf.adjugate *ᵥ w385731) k = ((w618418.adjugate *ᵥ w117315) k : PowerSeries ℂ) := by
    intro k
    rw [← e1, ← RingHom.map_adjugate]
    exact (RingHom.map_mulVec (w468861 z).subtype w618418.adjugate w117315 k).symm
  have hd' : Mf.det ∈ w468861 z := by rw [hd]; exact w618418.det.2
  have hh' : ∀ k, (Mf.adjugate *ᵥ w385731) k ∈ w468861 z := fun k => by
    rw [hh k]; exact ((w618418.adjugate *ᵥ w117315) k).2
  refine ⟨hd', hh', ?_, fun k => ?_⟩
  · rw [show (⟨_, hd'⟩ : w468861 z) = w618418.det from Subtype.ext hd, RingHom.map_det, e2]
  · rw [show (⟨_, hh' k⟩ : w468861 z) = (w618418.adjugate *ᵥ w117315) k from Subtype.ext (hh k),
      RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, e2, w694113]

theorem w191302 {A : Matrix ι ι ℂ} {c : ℂ} (hc : c ≠ 0) (v : ι → ℂ) :
    (c • A)⁻¹ *ᵥ (c • v) = A⁻¹ *ᵥ v := by
  by_cases hA : A.det = 0
  · have : (c • A).det = 0 := by rw [det_smul, hA, mul_zero]
    rw [Matrix.inv_def, Matrix.inv_def, this, hA]
    simp
  have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)]
  rw [hinv, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hc, one_smul]

end Matrix


section Inverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N E : ℕ} {M : ι → ι → ℍ → ℂ}
  {μ : ι → ι → ℕ → ℂ} {V : ι → ℍ → ℂ} {ν : ι → ℕ → ℂ} {g : ℕ → ι → ℂ}

theorem w622208 (hN : 0 < N) {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun n => a n * qParam N τ ^ n) (qParam N τ ^ E * f τ)) (τ : ℍ) :
    ∃ hm : mk a ∈ w468861 (qParam N τ),
      w833639 _ ⟨_, hm⟩ = qParam N τ ^ E * f τ := by
  have hm : mk a ∈ w468861 (qParam N τ) := by
    rw [w432926]
    simpa only [coeff_mk] using w711239 hN (fun τ => (h τ).summable) τ
  exact ⟨hm, w699156 _ (by simpa only [coeff_mk] using h τ)⟩

theorem w786450 (hN : 0 < N)
    (hM : ∀ i k (τ : ℍ), HasSum (fun n => μ i k n * qParam N τ ^ n) (qParam N τ ^ E * M i k τ))
    (hV : ∀ i (τ : ℍ), HasSum (fun n => ν i n * qParam N τ ^ n) (qParam N τ ^ E * V i τ)) (τ : ℍ) :
    ∃ (hd : (Matrix.of fun i k => mk (μ i k)).det ∈ w468861 (qParam N τ))
      (hh : ∀ k, ((Matrix.of fun i k => mk (μ i k)).adjugate *ᵥ fun i => mk (ν i)) k ∈
        w468861 (qParam N τ)),
      w833639 _ ⟨_, hd⟩ = (qParam N τ ^ E • Matrix.of fun i k => M i k τ).det ∧
      ∀ k, w833639 _ ⟨_, hh k⟩ = ((qParam N τ ^ E • Matrix.of fun i k => M i k τ).adjugate *ᵥ
        (qParam N τ ^ E • fun i => V i τ)) k :=
  w491422 (fun i k => (w622208 hN (hM i k) τ).1)
    (fun i => (w622208 hN (hV i) τ).1)
    (fun i k => (w622208 hN (hM i k) τ).2) (fun i => (w622208 hN (hV i) τ).2)

theorem w423577
    (hg : ∀ i n, ∑ k, ∑ m ∈ Finset.range (n + 1), μ i k (n - m) * g m k = ν i n) (k : ι) :
    ((Matrix.of fun i k => mk (μ i k)).adjugate *ᵥ fun i => mk (ν i)) k =
      (Matrix.of fun i k => mk (μ i k)).det * mk fun m => g m k := by
  have w365541 : (Matrix.of fun i k => mk (μ i k)) *ᵥ (fun k => mk fun m => g m k) = fun i => mk (ν i) :=
    funext fun i => w052612 (hg i)
  rw [← w365541, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

theorem w544877 (hN : 0 < N)
    (hM : ∀ i k (τ : ℍ), HasSum (fun n => μ i k n * qParam N τ ^ n) (qParam N τ ^ E * M i k τ))
    (hV : ∀ i (τ : ℍ), HasSum (fun n => ν i n * qParam N τ ^ n) (qParam N τ ^ E * V i τ))
    (hg : ∀ i n, ∑ k, ∑ m ∈ Finset.range (n + 1), μ i k (n - m) * g m k = ν i n)
    {τ₀ : ℍ} (w242663 : (Matrix.of fun i k => M i k τ₀).det ≠ 0) :
    ∃ y₀ : ℝ, ∀ τ : ℍ, y₀ < τ.im → (Matrix.of fun i k => M i k τ).det ≠ 0 ∧
      ∀ k, HasSum (fun m => g m k * qParam N τ ^ m)
        (((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) := by
  set Mf : Matrix ι ι (PowerSeries ℂ) := Matrix.of fun i k => mk (μ i k) with hMf
  set d := Mf.det with w257869
  have w579870 : d ≠ 0 := by
    intro h0
    obtain ⟨hd, -, w672845, -⟩ := w786450 hN hM hV τ₀
    have : w833639 _ (⟨d, hd⟩ : w468861 (qParam N τ₀)) = 0 := by
      rw [show (⟨d, hd⟩ : w468861 (qParam N τ₀)) = 0 from Subtype.ext h0, map_zero]
    rw [w672845, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (qParam_ne_zero _))) w242663 this
  set u := d.divXPowOrder with w657862
  set k₀ := d.order.toNat
  have hdu : X ^ k₀ * u = d := X_pow_order_mul_divXPowOrder
  have hu0 : constantCoeff u ≠ 0 := constantCoeff_divXPowOrder_eq_zero_iff.not.mpr w579870
  have hu : ∀ τ : ℍ, u ∈ w468861 (qParam N τ) := fun τ => by
    obtain ⟨hd, -⟩ := w786450 hN hM hV τ
    exact w770699 (qParam_ne_zero _) k₀ (hdu ▸ hd)
  obtain ⟨δ, hδ, hinv⟩ := w213302 (qParam_ne_zero _) (hu τ₀) hu0
  refine ⟨-(N / (2 * π)) * Real.log δ, fun τ hτ => ?_⟩
  set z := qParam N τ with hz
  have w761285 : ‖z‖ < δ := by
    have h := (norm_qParam_lt_iff (by exact_mod_cast hN : (0 : ℝ) < N) _ (τ : ℂ)).mpr hτ
    rwa [show -2 * π * (-(N / (2 * π)) * Real.log δ) / N = Real.log δ by
      field_simp, Real.exp_log hδ] at h
  have w333658 : z ≠ 0 := qParam_ne_zero _
  obtain ⟨hd, hh, w672845, w527667⟩ := w786450 hN hM hV τ
  have hui := hinv z w761285
  have hh' : ∀ k, u * mk (fun m => g m k) ∈ w468861 z := fun k =>
    w770699 w333658 k₀ (by
      rw [← mul_assoc, hdu, ← w423577 hg]; exact hh k)
  have hgm : ∀ k, mk (fun m => g m k) ∈ w468861 z := fun k => by
    rw [show mk (fun m => g m k) = u⁻¹ * (u * mk fun m => g m k) by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel u hu0, one_mul]]
    exact mul_mem hui (hh' k)
  have huv : w833639 z ⟨u, hu τ⟩ * w833639 z ⟨u⁻¹, hui⟩ = 1 := by
    rw [← map_mul, ← map_one (w833639 z)]
    congr 1
    exact Subtype.ext (PowerSeries.mul_inv_cancel u hu0)
  have w458488 : w833639 z ⟨d, hd⟩ = z ^ k₀ * w833639 z ⟨u, hu τ⟩ := by
    rw [← w098219 k₀ ⟨u, hu τ⟩ (hdu ▸ hd)]
    congr 1
    exact Subtype.ext hdu.symm
  have w994962 : w833639 z ⟨d, hd⟩ ≠ 0 := by
    rw [w458488]
    exact mul_ne_zero (pow_ne_zero _ w333658) (left_ne_zero_of_mul_eq_one huv)
  set A := z ^ E • Matrix.of fun i k => M i k τ with hA
  have w271926 : A.det ≠ 0 := w672845 ▸ w994962
  refine ⟨fun h => w271926 (by rw [hA, det_smul, h, mul_zero]), fun k => ?_⟩
  have hgk := w848501 (⟨_, hgm k⟩ : w468861 z)
  simp only [coeff_mk] at hgk
  convert hgk using 1
  have w728137 : w833639 z ⟨_, hh k⟩ = w833639 z ⟨d, hd⟩ * w833639 z ⟨_, hgm k⟩ := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext (w423577 hg k)
  rw [w527667, w672845] at w728137
  rw [← w191302 (pow_ne_zero E w333658), ← hA, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, w728137, ← mul_assoc, inv_mul_cancel₀ w271926,
    one_mul]

theorem w810848 (hN : 0 < N)
    (hM : ∀ i k (τ : ℍ), HasSum (fun n => μ i k n * qParam N τ ^ n) (qParam N τ ^ E * M i k τ))
    (hV : ∀ i (τ : ℍ), HasSum (fun n => ν i n * qParam N τ ^ n) (qParam N τ ^ E * V i τ))
    (hg : ∀ i n, ∑ k, ∑ m ∈ Finset.range (n + 1), μ i k (n - m) * g m k = ν i n)
    {E' : ℕ} {f : ι → ℍ → ℂ} {φ : ι → ℕ → ℂ} {Ψ : ℍ → ℂ} {ψ : ℕ → ℂ}
    (hf : ∀ k (τ : ℍ), HasSum (fun n => φ k n * qParam N τ ^ n) (qParam N τ ^ E' * f k τ))
    (hΨ : ∀ τ : ℍ, HasSum (fun n => ψ n * qParam N τ ^ n) (qParam N τ ^ E' * Ψ τ))
    (hfg : ∀ n, ∑ k, ∑ m ∈ Finset.range (n + 1), φ k (n - m) * g m k = ψ n)
    {τ : ℍ} (hτ : (Matrix.of fun i k => M i k τ).det ≠ 0) :
    ∑ k, f k τ * ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k = Ψ τ := by
  set z := qParam N τ with hz
  have w333658 : z ≠ 0 := qParam_ne_zero _
  obtain ⟨hd, hh, w672845, w527667⟩ := w786450 hN hM hV τ
  have w779439 : ∑ k, mk (φ k) * (((Matrix.of fun i k => mk (μ i k)).adjugate *ᵥ
      fun i => mk (ν i)) k) = (Matrix.of fun i k => mk (μ i k)).det * mk ψ :=
    calc _ = ∑ k, (Matrix.of fun i k => mk (μ i k)).det * (mk (φ k) * mk fun m => g m k) :=
          Finset.sum_congr rfl fun k _ => by rw [w423577 hg k]; ring
      _ = _ := by rw [← Finset.mul_sum, w052612 hfg]
  let fs : ι → w468861 z := fun k => ⟨_, (w622208 hN (hf k) τ).1⟩
  let w799676 : w468861 z := ⟨_, (w622208 hN hΨ τ).1⟩
  have hsum : (∑ k, fs k * ⟨_, hh k⟩ : w468861 z) = ⟨_, hd⟩ * w799676 := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]
    exact w779439)
  have h1 : ∑ k, w833639 z (fs k) * w833639 z ⟨_, hh k⟩ =
      w833639 z ⟨_, hd⟩ * w833639 z w799676 := by
    rw [← map_mul, ← hsum, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_mul _ _ _).symm
  set A := z ^ E • Matrix.of fun i k => M i k τ with hA
  set x := (Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ with hx
  have w271926 : A.det ≠ 0 := by
    rw [hA, det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ w333658)) hτ
  have hadj : A.adjugate *ᵥ (z ^ E • fun i => V i τ) = A.det • x := by
    rw [hx, ← w191302 (pow_ne_zero E w333658), ← hA, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ w271926, one_smul]
  have h2 : ∑ k, z ^ E' * f k τ * (A.det * x k) = A.det * (z ^ E' * Ψ τ) := by
    have e : ∀ k, z ^ E' * f k τ * (A.det * x k) =
        w833639 z (fs k) * w833639 z ⟨_, hh k⟩ := fun k => by
      rw [w527667 k, hadj, Pi.smul_apply, smul_eq_mul]
      exact congrArg (· * _) (w622208 hN (hf k) τ).2.symm
    rw [Finset.sum_congr rfl fun k _ => e k, h1, w672845, (w622208 hN hΨ τ).2]
  have hc : A.det * z ^ E' ≠ 0 := mul_ne_zero w271926 (pow_ne_zero _ w333658)
  refine mul_left_cancel₀ hc ?_
  calc A.det * z ^ E' * ∑ k, f k τ * x k = ∑ k, z ^ E' * f k τ * (A.det * x k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = A.det * z ^ E' * Ψ τ := by rw [h2]; ring

end Inverse

section Derivative

open scoped Manifold

variable {P : Polynomial ℂ}

theorem w882548 (hP : MDiff fun τ : ℍ => P.eval (w949631 τ)) :
    MDiff (w404567 P) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hP ⊢
  refine ((hP.deriv isOpen_upperHalfPlaneSet).const_mul (2 * π * Complex.I)⁻¹).congr fun z hz => ?_
  simp only [Function.comp_apply, w404567, ofComplex_apply_of_im_pos hz]
  rfl

theorem w556398 (w725057 : w871048) (hP : MDiff fun τ : ℍ => P.eval (w949631 τ)) (τ : ℍ) :
    w404567 P (ModularGroup.S • τ) = (τ : ℂ) ^ 2 * w404567 P τ := by
  set f : ℂ → ℂ := fun z => P.eval (w949631 (ofComplex z)) with hf
  have hS : ∀ σ : ℍ, ((ModularGroup.S • σ : ℍ) : ℂ) = (-(σ : ℂ))⁻¹ := fun σ => by
    rw [modular_S_smul]
  have w000881 : f =ᶠ[𝓝 (τ : ℂ)] fun z => f (-z)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have := hS ⟨z, hz⟩
    simp only [hf, ← show _ = (-z)⁻¹ from this, ofComplex_apply, ofComplex_apply_of_im_pos hz]
    rw [(w725057.2 _ _).2 ⟨ModularGroup.S, rfl⟩]
  have h1 : HasDerivAt f (deriv f (-(τ : ℂ))⁻¹) (-(τ : ℂ))⁻¹ := by
    rw [← hS]
    exact (UpperHalfPlane.mdifferentiableAt_iff.mp (hP _)).hasDerivAt
  have h2 := h1.comp (τ : ℂ) ((hasDerivAt_neg (τ : ℂ)).inv (neg_ne_zero.mpr τ.ne_zero))
  have h3 : deriv f τ = _ := w000881.deriv_eq.trans h2.deriv
  simp only [w404567, hS]
  rw [← hf, h3]
  field_simp [τ.ne_zero]

theorem w546607 (w725057 : w871048) (τ : ℍ) :
    w404567 P (ModularGroup.T • τ) = w404567 P τ := by
  set f : ℂ → ℂ := fun z => P.eval (w949631 (ofComplex z)) with hf
  have hT : ∀ σ : ℍ, ((ModularGroup.T • σ : ℍ) : ℂ) = σ + 1 := fun σ => by
    rw [modular_T_smul, coe_vadd, add_comm, Complex.ofReal_one]
  have w000881 : f =ᶠ[𝓝 (τ : ℂ)] fun z => f (z + 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have := hT ⟨z, hz⟩
    simp only [hf, ← show _ = z + 1 from this, ofComplex_apply, ofComplex_apply_of_im_pos hz]
    rw [(w725057.2 _ _).2 ⟨ModularGroup.T, rfl⟩]
  simp only [w404567, hT]
  rw [← hf, w000881.deriv_eq, deriv_comp_add_const]

theorem w962908 {d : ℕ} {b : ℕ → ℂ}
    (hb : w935909 1 d (fun τ => P.eval (w949631 τ)) b) (τ : ℍ) :
    HasSum (fun k : ℕ => ((k : ℂ) - d) * b k * qParam (1 : ℕ) τ ^ k)
      (qParam (1 : ℕ) τ ^ d * w404567 P τ) := by
  set f : ℂ → ℂ := fun z => P.eval (w949631 (ofComplex z)) with hf
  have hq : ∀ (k : ℕ) (z : ℂ), HasDerivAt (fun w => qParam (1 : ℕ) w ^ k)
      (2 * π * Complex.I * k * qParam (1 : ℕ) z ^ k) z := fun k z => by
    have e : ∀ w : ℂ, qParam (1 : ℕ) w ^ k = Complex.exp (2 * π * Complex.I * k * w) := fun w => by
      rw [qParam, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [e]
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (2 * π * Complex.I * k)).cexp
  let τ' : ℍ := ⟨((τ.im / 2 : ℝ) : ℂ) * Complex.I, by simpa using τ.im_pos⟩
  have hτ' : (τ' : ℂ).im = τ.im / 2 := by simp [τ']
  have hU : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hτ : (τ : ℂ) ∈ {w : ℂ | τ.im / 2 < w.im} := half_lt_self τ.im_pos
  have h1 := Complex.hasSum_deriv_of_summable_norm
    (F := fun k w => b k * qParam (1 : ℕ) w ^ k)
    (w711239 one_pos (fun σ => (hb.2 σ).summable) τ')
    (fun k w _ => ((hq k w).const_mul (b k)).differentiableAt.differentiableWithinAt) hU
    (fun k w hw => by
      simp only [norm_mul, norm_pow, norm_qParam, hτ']
      have hw' : τ.im / 2 < w.im := hw
      gcongr _ * Real.exp ?_ ^ k
      simp only [Nat.cast_one, div_one]
      nlinarith [Real.pi_pos]) hτ
  have w000881 : (fun w => ∑' k, b k * qParam (1 : ℕ) w ^ k) =ᶠ[𝓝 (τ : ℂ)]
      fun w => qParam (1 : ℕ) w ^ d * f w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simpa only [hf, ofComplex_apply_of_im_pos hz] using (hb.2 ⟨z, hz⟩).tsum_eq
  have h2 : HasDerivAt f (deriv f τ) τ := (UpperHalfPlane.mdifferentiableAt_iff.mp (hb.1 τ)).hasDerivAt
  rw [w000881.deriv_eq, ((hq d τ).fun_mul h2).deriv] at h1
  simp only [((hq _ (τ : ℂ)).const_mul _).deriv] at h1
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  convert (h1.mul_left (2 * π * Complex.I)⁻¹).sub ((hb.2 τ).mul_left (d : ℂ)) using 1
  · funext k
    field_simp
  · simp only [w404567, ← hf, show f τ = P.eval (w949631 τ) by simp [hf]]
    field_simp
    ring

end Derivative


end w387988
