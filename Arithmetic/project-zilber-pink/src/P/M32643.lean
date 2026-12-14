import P.M39928
import P.M33718
import P.M46177
import P.M98114

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.T
open Matrix Complex w810138
open w810138.w994896 hiding w871141 w093127 w684624
open W (w134706)
open W.w249835
variable {g : ℕ} {τ : w300491 g} {s : ℂ} {B : ℝ}

theorem w938261 {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : w134706 0 z :=
  ⟨IsIntegral.of_pow hn (h ▸ isIntegral_one), fun σ => by
    rw [norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) hn.ne', Real.exp_zero]⟩
theorem w483998 (q : ℚ) : w134706 0 (ex q) := w938261 q.den_pos (by
  rw [← zpow_natCast, ← w228187, ← w158689 q.num]
  congr 1
  exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (Rat.den_mul_eq_num q))
theorem w659326 {ι : Type} [Fintype ι] {B' : ℝ} (f : ι → ℂ) (h : ∀ i, w134706 B (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp B') :
    w134706 (B' + B) (∑ i, f i) := by
  simpa using v957874 (B' := B') Finset.univ (fun _ => 1) f (fun i _ => h i) (by simpa using hc)
theorem w183284 (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : w134706 B n :=
  ⟨isIntegral_algebraMap (R := ℤ) (x := n), fun σ => by rwa [map_intCast, Complex.norm_intCast]⟩
theorem w919658 (R k : ℕ) : (R : ℝ) ^ k ≤ Real.exp (k * R) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg R) (by linarith [Real.add_one_le_exp (R : ℝ)]) k
theorem w316937 (R k : ℕ) : w134706 (k * R) ((R : ℂ) ^ k) := by
  simpa using w183284 (B := k * R) (R ^ k) (by simpa using w919658 R k)
theorem w699218 {x : ℂ} {n : ℕ} (hn : 0 < n) (hB : 0 ≤ B) (h : w134706 B (x ^ n)) : w134706 B x :=
  ⟨IsIntegral.of_pow hn h.1, fun σ => by
    have := h.2 σ
    rw [map_pow, norm_pow] at this
    exact le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp hB) hn.ne'))⟩
theorem v185148 (C k : ℕ) {x : ℝ} (h : 2 ≤ x) : C * x ^ k ≤ x ^ (C + k) := by
  rw [pow_add]
  have : (C : ℝ) ≤ 2 ^ C := by exact_mod_cast Nat.lt_two_pow_self.le
  exact mul_le_mul_of_nonneg_right (this.trans (pow_le_pow_left₀ zero_le_two h C)) (by positivity)

def v783589 (s : ℂ) (B : ℝ) (τ : w300491 g) : Prop := ∀ y : w613553 g → ℚ, w134706 B (s * w456816 τ y)

theorem all (d : w645496.w514288) (hτ : τ ∈ w499241 g) {M : ℕ} (hM : 0 < M) (s0 : s ≠ 0) (h : ∀ i, w134706 B (s * w814753 (2 * M) τ i)) :
    v783589 (2 ^ g * s) (6 * g + B) τ := fun y => by
  obtain ⟨t1, t2⟩ := (d g).2 τ hτ
  obtain ⟨d1, d2, -⟩ := w230523.v597811 _ (-J (Fin g) ℤ) (-w040329 τ) (w645496.w309952 τ) s s0
  have hh : ∀ c, w134706 B ((s • w645496.w309952 τ) (w230523.w755921 c)) := fun c => by
    have := h fun i => ⟨c i * M, by have := (c i).2; nlinarith⟩
    rw [w814753, ← t2] at this
    change w134706 B (s * w645496.w309952 τ (w230523.w755921 c))
    convert this using 3
    ext i
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [w230523.w755921]
    push_cast
    field_simp
  choose m hm using fun i => Finset.dvd_prod_of_mem (fun i => (y i).den) (Finset.mem_univ i)
  have p : 0 < ∏ i, (y i).den := Finset.prod_pos fun i _ => (y i).den_pos
  have e : (s • w645496.w309952 τ) (w230523.v099498 (∏ i, (y i).den) fun i => (y i).num * m i) = s * w456816 τ y := by
    rw [← t2, Pi.smul_apply, smul_eq_mul]
    congr 2
    ext i
    have m0 : (m i : ℝ) ≠ 0 := by
      have := hm i ▸ p
      exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
    rw [w230523.v099498, hm i, Rat.cast_def]
    push_cast
    rw [mul_div_mul_right _ _ m0]
  rw [mul_assoc, ← e]
  refine ⟨w230523.D.int (d1 t1) (d2 g (w645496.v720774 g τ hτ)) (fun c => (hh c).1) p _, fun σ => ?_⟩
  have := w230523.D.v447657 (d1 t1) (d2 g (w645496.v720774 g τ hτ)) σ (fun c => (hh c).2 σ) p fun i => (y i).num * m i
  rw [map_mul, norm_mul, map_pow, map_ofNat, norm_pow, Complex.norm_ofNat, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
  rw [← mul_assoc, ← pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  convert w919658 2 (g + Fintype.card (w613553 g)) using 2
  simp
  ring

def w733844 {R : ℕ} (k : Fin g → Fin R) : Fin g → ℤ := fun j => (k j : ℕ)
theorem w132357 {R : ℕ} (hR : 0 < R) (n : ℤ) : ∑ k : Fin R, ex (n * (k : ℕ) / R) = if (R : ℤ) ∣ n then (R : ℂ) else 0 := by
  have w575353 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have e : ∀ k : ℕ, ex (n * k / R) = ex (n / R) ^ k := fun k => by
    rw [← zpow_natCast, ← w228187]; congr 1; push_cast; ring
  simp only [e]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    have : ex (n / R) = 1 := by rw [← w158689 m, hm]; congr 1; push_cast; field_simp
    simp [this]
  · rw [Fin.sum_univ_eq_sum_range (fun k => ex (n / R) ^ k), geom_sum_eq, ← e, mul_div_cancel_right₀ _ w575353, w158689, sub_self,
      zero_div]
    intro h1
    obtain ⟨m, hm⟩ := w126440 h1
    rw [div_eq_iff w575353] at hm
    exact h ⟨m, by rw [mul_comm]; exact_mod_cast hm⟩
theorem w775305 {R : ℕ} (hR : 0 < R) (n : Fin g → ℤ) :
    ∑ k : Fin g → Fin R, ex (w994896.w684624 n ⬝ᵥ w994896.w684624 (w733844 k) / R) = if ∀ j, (R : ℤ) ∣ n j then (R : ℂ) ^ g else 0 := by
  have := Finset.prod_univ_sum (fun _ : Fin g => (Finset.univ : Finset (Fin R))) fun j k => ex (n j * (k : ℕ) / R)
  simp only [w132357 hR, Fintype.piFinset_univ, Finset.prod_ite_zero, Finset.mem_univ, true_imp_iff, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at this
  convert this.symm using 2
  simp only [ex, dotProduct, Finset.sum_div, Finset.mul_sum, exp_sum, w252276, w733844, Int.cast_natCast]
theorem v715385 {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (w : Fin g → ℤ) :
    (R : ℂ) ^ g * F w = ∑ k : Fin g → Fin R, ∑ r : Fin g → Fin R, F (w733844 r) * ex (w994896.w684624 (w - w733844 r) ⬝ᵥ w994896.w684624 (w733844 k) / R) := by
  have w588463 : (0 : ℤ) < R := Int.natCast_pos.2 hR
  obtain ⟨c, m, hc⟩ : ∃ (c : Fin g → Fin R) (m : Fin g → ℤ), w = w733844 c + (R : ℤ) • m :=
    ⟨fun i => ⟨(w i % R).toNat, (Int.toNat_lt (Int.emod_nonneg _ w588463.ne')).2 (Int.emod_lt_of_pos _ w588463)⟩, fun i => w i / R,
      funext fun i => by simp [w733844, Int.toNat_of_nonneg (Int.emod_nonneg _ w588463.ne'), Int.emod_add_mul_ediv]⟩
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, w775305 hR]
  rw [Finset.sum_eq_single c, if_pos fun j => ⟨m j, by simp [hc]⟩, hc, hp, mul_comm]
  · refine fun r _ hr => (congrArg _ (if_neg fun H => hr (funext fun j => Fin.ext ?_))).trans (mul_zero _)
    have := (H j).sub (dvd_mul_right (R : ℤ) (m j))
    have := Int.eq_zero_of_abs_lt_dvd this (by
      have := (r j).2; have := (c j).2
      simp only [hc, w733844, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_lt]; omega)
    simp only [hc, w733844, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    omega
  · simp

def E (τ : w300491 g) (v : Fin g → ℂ) : ℂ := ex (v ⬝ᵥ τ *ᵥ v / 2)
theorem w443008 (hτ : τ ∈ w499241 g) (h : v783589 s B τ) {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hF : ∀ w, w134706 0 (F w))
    (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (a : Fin g → ℚ) :
    w134706 (2 * g * R + B) (R ^ g * s * ∑' w, F w * E τ (w994896.w684624 w - fun i => (a i : ℂ))) := by
  let y : (Fin g → Fin R) → w613553 g → ℚ := fun k => Sum.elim (fun j => (w733844 k j : ℚ) / R) a
  let q : (Fin g → Fin R) × (Fin g → Fin R) → ℚ := fun p => (∑ j, (a j / 2 - w733844 p.2 j) * w733844 p.1 j) / R
  have e : ∀ w, (R : ℂ) ^ g * s * (F w * E τ (w994896.w684624 w - fun i => (a i : ℂ))) =
      ∑ p, F (w733844 p.2) * ex (q p) * (s * term τ (fun i => y p.1 i) w) := fun w => by
    rw [mul_mul_mul_comm, v715385 hR hp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (ex _), E, term, ← w958366, ← w958366]
    congr 2
    change _ = _ + ((w994896.w684624 w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (w994896.w684624 w - fun i => (a i : ℂ)) / 2 + _ + _)
    generalize (w994896.w684624 w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (w994896.w684624 w - fun i => (a i : ℂ)) / 2 = t
    rw [add_comm, add_assoc, add_left_comm]
    congr 1
    simp only [q, y, dotProduct, Finset.sum_div, Rat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w252276]
    ring
  rw [← tsum_mul_left, tsum_congr e, Summable.tsum_finsetSum fun p _ =>
    ((w942234 hτ _).of_norm.mul_left _).mul_left _]
  refine w659326 _ (fun p => ?_) (by convert w919658 R (2 * g) using 1 <;> simp [two_mul, pow_add])
  rw [tsum_mul_left, tsum_mul_left]
  simpa [w416130, w864701] using mul (mul (hF (w733844 p.2)) (w483998 (q p))) (h (y p.1))

theorem split {N : ℕ} (hN : 0 < N) {G : (Fin g → ℤ) → ℂ} (hG : Summable G) :
    ∑' n, G n = ∑ r : Fin g → Fin N, ∑' m, G (w733844 r + (N : ℤ) • m) := by
  have : NeZero N := ⟨hN.ne'⟩
  let e : (Fin g → Fin N) × (Fin g → ℤ) ≃ (Fin g → ℤ) := (Equiv.prodComm _ _).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => (Int.divModEquiv N).symm))
  rw [← e.tsum_eq, Summable.tsum_prod (f := fun c => G (e c)) (e.summable_iff.2 hG), tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => tsum_congr fun m => congrArg G (funext fun j => ?_)
  simp [e, w733844, Int.divModEquiv, mul_comm, add_comm]

theorem w881442 (hτ : τ ∈ w499241 g) (h : v783589 s B τ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (X D S : Matrix (Fin g) (Fin g) ℤ)
    (hX : X * D = ((N : ℤ) ^ 2) • 1) {τ' : w300491 g} (h' : τ' ∈ w499241 g)
    (e : τ' = ((N : ℂ) ^ 2)⁻¹ • ((w994896.w871141 X)ᵀ * τ * w994896.w871141 X + w994896.w871141 S)) (c : w529675 g M) :
    w134706 (g * N + (2 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + B)) ((2 * N ^ 4 * M ^ 2 : ℕ) ^ g * s * w814753 M τ' c) := by
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have m0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have inj : Function.Injective X.mulVec := fun a b hab => by
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M := X) (fun h0 => ?_) (by rw [mulVec_sub, hab, sub_self]))
    have := congrArg det hX
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact absurd this.symm (by positivity)
  rw [w814753, w416130, w864701, split hN (w942234 h' _).of_norm, Finset.mul_sum]
  refine w659326 _ (fun r => ?_) (by simpa using w919658 N g)
  let u : (Fin g → ℤ) → Fin g → ℤ := fun m => (M : ℤ) • (w733844 r + (N : ℤ) • m) - w733844 (c ∘ .inr)
  let φ : (Fin g → ℤ) → ℂ := fun m => ex ((((u m ⬝ᵥ S *ᵥ u m + 2 * N ^ 2 * (u m ⬝ᵥ w733844 (c ∘ .inl)) +
    N ^ 2 * (w733844 (c ∘ .inr) ⬝ᵥ w733844 (c ∘ .inl)) : ℤ) : ℚ) / (2 * N ^ 2 * M ^ 2) : ℚ))
  have w594526 : ∀ m v, φ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = φ m := fun m v => by
    obtain ⟨t, ht⟩ : ∃ t, u (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = u m + (2 * N ^ 2 * M ^ 2 : ℤ) • t :=
      ⟨(M * N : ℤ) • v, funext fun j => by simp [u]; ring⟩
    refine w001669 (t ⬝ᵥ S *ᵥ u m + u m ⬝ᵥ S *ᵥ t + 2 * N ^ 2 * M ^ 2 * (t ⬝ᵥ S *ᵥ t) + 2 * N ^ 2 * (t ⬝ᵥ w733844 (c ∘ .inl))) ?_
    simp only [ht, add_dotProduct, mulVec_add, dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have sh : ∀ m v, X *ᵥ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • D *ᵥ v) = X *ᵥ m + ((2 * N ^ 4 * M ^ 2 : ℕ) : ℤ) • v := fun m v => by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, hX, smul_mulVec, one_mulVec, smul_smul]
    congr 2
    push_cast
    ring
  convert w443008 hτ h (R := 2 * N ^ 4 * M ^ 2) (by positivity) (F := Function.extend X.mulVec φ 0) (fun w => ?_) (fun w v => ?_)
    (fun i => -((X *ᵥ u 0) i : ℚ) / (N * M)) using 2
  · refine Eq.trans (tsum_congr fun m => ?_) (inj.tsum_eq fun w hw => by_contra fun H => hw
      (mul_eq_zero_of_left (Function.extend_apply' φ (0 : (Fin g → ℤ) → ℂ) w H) _))
    have e1 : w994896.w684624 (w733844 r + (N : ℤ) • m) - (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ .inr = (M : ℂ)⁻¹ • w994896.w684624 (u m) := by
      ext j; simp [u, w252276, w733844]; field_simp
    have e2 : ∀ f : Fin g → w613553 g, (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ f = (M : ℂ)⁻¹ • w994896.w684624 (w733844 (c ∘ f)) := fun f => by
      ext j; simp [w252276, w733844]; field_simp
    have w694113 : (w994896.w684624 (X *ᵥ m) - fun i => ((-((X *ᵥ u 0) i : ℚ) / (N * M) : ℚ) : ℂ)) = ((N : ℂ) * M)⁻¹ • w994896.w871141 X *ᵥ w994896.w684624 (u m) := by
      have : u m = u 0 + (N * M : ℤ) • m := funext fun j => by simp [u]; ring
      rw [w313727, this, mulVec_add, mulVec_smul]
      ext j; simp [w252276]; field_simp; ring
    rw [inj.extend_apply, E, w694113, term, e1, e2, e2, ← w958366, e]
    congr 1
    simp only [smul_mulVec, add_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec _ (w994896.w871141 X)ᵀ, vecMul_transpose, w313727 S, w951634]
    push_cast
    field_simp
    ring
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [inj.extend_apply]
      exact w483998 _
    · rw [Function.extend_apply' _ _ _ H]
      exact v665726
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [← sh, inj.extend_apply, inj.extend_apply, w594526]
    · rw [Function.extend_apply' _ _ _ H, Function.extend_apply']
      · rfl
      · rintro ⟨m, hm⟩
        exact H ⟨_, by rw [sh m (-v), hm, smul_neg, add_neg_cancel_right]⟩

end w581521.w926680.T
