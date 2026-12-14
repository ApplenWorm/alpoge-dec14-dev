import P.M47350
import P.M24563

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.T.K
open Matrix Complex w810138
open w810138.w994896 hiding w871141 w093127 w684624
class w871030 where
  K : IntermediateField ℚ ℂ
  Q : ℕ
  un : ∀ z : ℂ, z ^ (2 * Q ^ 2) = 1 → z ∈ K
variable [κ : w871030] {g : ℕ} {τ : w300491 g} {s x y : ℂ} {B B' : ℝ}
def w134706 (B : ℝ) (x : ℂ) : Prop := W.w134706 B x ∧ x ∈ κ.K
theorem mono (h : w134706 B x) (l : B ≤ B') : w134706 B' x := ⟨W.w249835.mono h.1 l, h.2⟩
theorem v665726 : w134706 B 0 := ⟨W.w249835.v665726, zero_mem _⟩
theorem mul (h : w134706 B x) (h' : w134706 B' y) : w134706 (B + B') (x * y) := ⟨W.w249835.mul h.1 h'.1, mul_mem h.2 h'.2⟩
theorem pow (h : w134706 B x) (n : ℕ) : w134706 (n * B) (x ^ n) := ⟨W.w249835.pow h.1 n, pow_mem h.2 n⟩
theorem w659326 {ι : Type} [Fintype ι] (f : ι → ℂ) (h : ∀ i, w134706 B (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp B') :
    w134706 (B' + B) (∑ i, f i) := ⟨T.w659326 f (fun i => (h i).1) hc, sum_mem fun i _ => (h i).2⟩
theorem w183284 (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : w134706 B n := ⟨T.w183284 n h, intCast_mem _ n⟩
theorem w316937 (R k : ℕ) : w134706 (k * R) ((R : ℂ) ^ k) := ⟨T.w316937 R k, pow_mem (natCast_mem _ R) k⟩
theorem w938261 {z : ℂ} {n : ℕ} (d : n ∣ 2 * κ.Q ^ 2) (hn : 0 < n) (h : z ^ n = 1) : w134706 0 z :=
  ⟨T.w938261 hn h, κ.un z (d.elim fun c e => by rw [e, pow_mul, h, one_pow])⟩
omit κ in
theorem w244570 {k : ℕ} {a : ℂ} (n : ℤ) (h : k * a = n) : ex a ^ k = 1 := by
  rw [← zpow_natCast, ← w228187, Int.cast_natCast, h, w158689]
theorem w483998 (q : ℚ) (n : ℤ) (h : 2 * κ.Q ^ 2 * q = n) : w134706 0 (ex q) := ⟨T.w483998 q, κ.un _ (w244570 n (by exact_mod_cast h))⟩
def v783589 (s : ℂ) (B : ℝ) (τ : w300491 g) : Prop := ∀ (y : w613553 g → ℚ) (n : w613553 g → ℤ), (∀ i, κ.Q * y i = n i) → w134706 B (s * w810138.w456816 τ y)
theorem w443008 (hτ : τ ∈ w499241 g) (h : v783589 s B τ) {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hF : ∀ w, w134706 0 (F w))
    (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (a : Fin g → ℚ) (hQ : κ.Q = R) (n : Fin g → ℤ)
    (ha : ∀ j, R * a j = n j) :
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
  simpa [w416130, w864701] using mul (mul (hF (w733844 p.2)) (w483998 (q p) (∑ j, (n j - 2 * R * w733844 p.2 j) * w733844 p.1 j) (by
    simp only [q, hQ, Finset.sum_div, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; rw [← ha]; field_simp)))
    (h (y p.1) (Sum.elim (w733844 p.1) n) (by
      rw [hQ]; rintro (j | j)
      exacts [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hR.ne'), ha j]))
theorem w881442 (hτ : τ ∈ w499241 g) (h : v783589 s B τ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    (X D S : Matrix (Fin g) (Fin g) ℤ)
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
    (fun i => -((X *ᵥ u 0) i : ℚ) / (N * M)) hQ (fun i => -(X *ᵥ u 0) i * (2 * N ^ 3 * M))
    (fun i => by push_cast; field_simp) using 2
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
      exact w483998 _ (_ * (4 * N ^ 6 * M ^ 2)) (by
        rw [hQ, Int.cast_mul, mul_comm, div_mul_eq_mul_div, mul_div_assoc]; congr 1; push_cast; field_simp; ring)
    · rw [Function.extend_apply' _ _ _ H]
      exact v665726
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [← sh, inj.extend_apply, inj.extend_apply, w594526]
    · rw [Function.extend_apply' _ _ _ H, Function.extend_apply']
      · rfl
      · rintro ⟨m, hm⟩
        exact H ⟨_, by rw [sh m (-v), hm, smul_neg, add_neg_cancel_right]⟩
theorem v343061 {M N : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (hN : 0 < N) (hτ : τ ∈ w499241 g) (s0 : s ≠ 0) (h : v783589 s B τ)
    (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    {α : v460876 g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) (hd : ∀ i j, (α i j).den ∣ N) : ∃ s' ≠ 0, ∀ i,
      w134706 (3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * B) (s' * Sum.elim (fun i => w814753 M (w913766 α τ) i ^ 2)
        (fun i => ((w871141 α).toBlocks₂₁ * τ + (w871141 α).toBlocks₂₂).det * w814753 M τ i ^ 2) i) := by
  have n0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨A, hA : v886128 A = _⟩ := clear hd
  have sp : ∀ (α : v460876 g ℚ) (A : v460876 g ℤ), α ∈ symplecticGroup (Fin g) ℚ → v886128 A = (N : ℚ) • α →
      Aᵀ * J (Fin g) ℤ * A = (N : ℤ) ^ 2 • J (Fin g) ℤ := fun α A hα hA => w423111 (by
    rw [w231131, w231131, w466126, w475960, w851439, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)
  obtain ⟨γ, hγ⟩ := w891608 A (by positivity) (sp α A hα hA)
  obtain ⟨l1, w079641, -, w166225⟩ := w465531 g
  have hp := mul_mem (w079641 γ).1 hα
  have hP : v886128 (γ.1 * A) = (N : ℚ) • (v886128 γ.1 * α) := by rw [w231131, hA, mul_smul_comm]
  have ha : α = v886128 γ⁻¹.1 * (v886128 γ.1 * α) := by
    rw [← mul_assoc, ← w231131, ← Submonoid.coe_mul, inv_mul_cancel]
    simp [v886128]
  have hs := sp _ _ hp hP
  rw [← fromBlocks_toBlocks (γ.1 * A), hγ] at hP hs
  generalize (γ.1 * A).toBlocks₁₁ = a, (γ.1 * A).toBlocks₁₂ = b', (γ.1 * A).toBlocks₂₂ = d, v886128 γ.1 * α = p, γ⁻¹ = δ at hP hs hp ha
  have ad : aᵀ * d = (N : ℤ) ^ 2 • 1 := by
    have := congrArg toBlocks₁₂ hs
    simpa [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] using this
  have w653472 : ((N : ℂ)⁻¹ • (w994896.w871141 a)ᵀ) * ((N : ℂ)⁻¹ • w994896.w871141 d) = 1 := by
    rw [smul_mul_smul_comm, ← w425287, ← map_mul, ad, w994896.w946478, map_one, smul_smul]
    convert one_smul ℂ _; push_cast; field_simp
  have mp : w871141 p = fromBlocks ((N : ℂ)⁻¹ • w994896.w871141 a) ((N : ℂ)⁻¹ • w994896.w871141 b') 0 ((N : ℂ)⁻¹ • w994896.w871141 d) := by
    have := congrArg w871141 hP
    rw [w946478, w345741, Rat.cast_natCast, ← inv_smul_eq_iff₀ n1] at this
    rw [← this]
    ext (i | i) (j | j) <;> simp [w994896.w899086]
  have ap : w913766 p τ = ((N : ℂ)⁻¹ • w994896.w871141 a * τ + (N : ℂ)⁻¹ • w994896.w871141 b') * ((N : ℂ)⁻¹ • (w994896.w871141 a)ᵀ) := by
    change ((w871141 p).toBlocks₁₁ * τ + (w871141 p).toBlocks₁₂) * ((w871141 p).toBlocks₂₁ * τ + (w871141 p).toBlocks₂₂)⁻¹ = _
    rw [mp, ← inv_eq_left_inv w653472]
    simp
  obtain ⟨p1, -, p2⟩ := (w166225 p hp).2 τ hτ
  have w807418 : (w871141 α).toBlocks₂₁ * τ + (w871141 α).toBlocks₂₂ = den δ.1 (w913766 p τ) * ((N : ℂ)⁻¹ • w994896.w871141 d) := by
    rw [ha, w709852, w345741, ← fromBlocks_toBlocks (w994896.w871141 δ.1), mp, fromBlocks_multiply, ap, den, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, w653472, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rfl
  have t1 := w881442 hτ h hN hM hQ aᵀ d (b' * aᵀ) ad p1 (by
    rw [ap, map_mul, w425287, transpose_transpose, smul_mul_assoc, ← smul_add, smul_mul_smul_comm, Matrix.add_mul, sq, mul_inv])
  obtain ⟨π, ζ, w617143, -, w020316⟩ := b.mono δ
  obtain ⟨t, t2, w823203⟩ := w020316 _ p1
  have d0 := ((w079641 δ).2 _ p1).1
  have w087246 : 8 * M ^ 2 ∣ 2 * κ.Q ^ 2 := ⟨N ^ 8 * M ^ 2, by rw [hQ]; ring⟩
  replace h := fun i : w529675 g M => h (fun j => ((i j : ℕ) : ℚ) / M) (fun j => (i j : ℕ) * (2 * N ^ 4 * M)) fun j => by
    rw [hQ]; push_cast; field_simp
  have w669257 : 0 < 2 * N ^ 4 * M ^ 2 := by positivity
  rw [w807418, ha, p2 _ (w079641 δ).1, ← l1, det_mul, det_smul, Fintype.card_fin]
  generalize 2 * N ^ 4 * M ^ 2 = R, (den δ.1 (w913766 p τ)).det = Δ at *
  have w588463 : (R : ℂ) ≠ 0 := by exact_mod_cast w669257.ne'
  refine ⟨(R ^ g * s) ^ 2 * N ^ g / Δ, by simp [w588463, s0, n1, d0], ?_⟩
  rintro (i | i)
  · obtain ⟨i, rfl⟩ := π.surjective i
    convert mul (mul (w316937 N g) (w938261 (z := t ^ 2 / Δ * ζ i ^ 2) w087246 (by positivity) ?_)) (pow (t1 i) 2) using 1
    · push_cast; ring
    · rw [Sum.elim_inl, w823203]; ring
    · rw [mul_pow, div_pow, ← t2, pow_right_comm (ζ i), w617143, ← pow_mul, show 2 * (8 * M ^ 2) = 16 * M ^ 2 by ring, div_self, one_pow,
        one_mul]
      rw [t2]; exact pow_ne_zero _ d0
  · have w396367 : |((d.det : ℤ) : ℝ)| ≤ Real.exp ((2 * g : ℕ) * N) := by
      have := congrArg det ad
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
      refine le_trans ?_ (w919658 N _)
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).2 (Dvd.intro_left _ this))
    refine mono (x := _) (by
      convert mul (mul (w316937 R (2 * g)) (w183284 _ w396367)) (pow (h i) 2) using 1
      rw [Sum.elim_inr, show (w994896.w871141 d).det = d.det from ((Int.castRingHom ℂ).map_det d).symm, w814753, inv_pow]
      field_simp
      ring) ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ g * N by positivity, show (0 : ℝ) ≤ g * R by positivity]
theorem all (w828684 : 0 < κ.Q) (h : T.v783589 s B τ) (m : ∀ i, s * w814753 κ.Q τ i ∈ κ.K) : v783589 s B τ := fun y n e => ⟨h y, by
  have q0 : (κ.Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w828684.ne'
  have w087246 : (κ.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w828684.ne'
  choose r a u using fun i => show ∃ (r : Fin κ.Q) (a : ℤ), n i = (r : ℕ) + κ.Q * a from
    ⟨⟨(n i).natMod κ.Q, Int.natMod_lt w828684.ne'⟩, n i / κ.Q, (Int.emod_add_mul_ediv _ _).symm.trans
      (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg (n i) (by omega))).symm)⟩
  rw [show y = fun i => ((r i : ℕ) : ℚ) / κ.Q + a i from funext fun i => mul_left_cancel₀ q0 (by
    rw [e, u]; push_cast; field_simp), w919560, mul_left_comm]
  refine mul_mem (κ.un _ (w244570 (∑ j, κ.Q * ((r (.inl j) : ℕ) * a (.inr j) - (r (.inr j) : ℕ) * a (.inl j) +
    κ.Q * (a (.inl j) * a (.inr j)))) ?_)) (m r)
  simp only [Finset.sum_div, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by push_cast; field_simp⟩
end w581521.w926680.T.K
