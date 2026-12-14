import P.M57200
import P.M58780
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w581521.v783488
open Matrix Complex w810138.w468798 w228282.w468798 w581521.L

namespace w610521
variable {n : ℕ} {L : w148367 n}

theorem w990276 {U : w508236 n} {x : w295602 n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f (x i)) ∈ U) : x ∈ w398963 U := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have : x = ∑ j ∈ Finset.univ.biUnion fun i => (b.repr (x i)).support, b j • w729349 fun i => b.coord j (x i) :=
    funext fun i => by
      conv_lhs => rw [← b.linearCombination_repr (x i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (Finset.mem_univ i)) _ (by simp)]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => (Rat.smul_def _ _).trans (mul_comm _ _)
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

def w693447 (K : Type) [Field K] [CharZero K] : w427199 n ℚ →+* w427199 n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem w716265 (A : w427199 n ℤ) : w693447 K (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w098551 (t : ℚ) (A : w427199 n ℚ) : w693447 K (t • A) = (t : K) • w693447 K A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem w019932 (x : w295602 n ℚ) : w693447 K (ad L ℚ x) = ad L K fun i => (x i : K) := by
  simp only [ad, map_sum, w098551, w716265]
end
theorem w186820 (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : ℚ) : f (a * t) = a * f t := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem w427675 (f : ℝ →ₗ[ℚ] ℚ) (A : w427199 n ℚ) (y : w295602 n ℝ) : (fun i => f ((w693447 ℝ A *ᵥ y) i)) = A *ᵥ fun i => f (y i) :=
  funext fun i => (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => w186820 f (y j) (A i j))
theorem w888910 (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (A : w427199 n ℚ) : f.mapMatrix (t • w693447 ℝ A) = f t • A :=
  Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((w186820 f t _).trans (mul_comm _ _))

theorem w539153 (w485162 : F.w814132) (D : w063846) {B : Set (w295602 D.n ℝ)} {Γ : Set (w473129 D.n)} {ι : Type} (π : ι → w473129 D.n)
    (h0 : B.Nonempty) (h1 : B ⊆ D.X) (h2 : ∀ γ ∈ Γ, w323984 D.L D.y₀ γ ∧ (∀ δ ∈ Γ, γ * δ ∈ Γ) ∧ ∀ y ∈ B, v089970 γ y ∈ B)
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, π i ∈ Γ) ∧ ∀ b,
      ad D.L ℝ (y - y') * b - b * ad D.L ℝ (y - y') = ∑ i ∈ s, c i • (w283547 (π i).1 * b * w283547 (π i)⁻¹.1 - b)) :
    ∃ U, v174850 D B Γ U := by
  let w391106 : w473129 D.n → Module.End ℚ (w427199 D.n ℚ) := fun γ => LinearMap.mulLeftRight ℚ (w656176 ℚ γ, w656176 ℚ γ⁻¹)
  let T : w295602 D.n ℚ →ₗ[ℚ] Module.End ℚ (w427199 D.n ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ w447472 D.L ℚ
  have hT : ∀ x b, T x b = ad D.L ℚ x * b - b * ad D.L ℚ x := fun _ _ => rfl
  have hc : ∀ γ b, (w391106 γ - 1) b = w656176 ℚ γ * b * w656176 ℚ γ⁻¹ - b := fun _ _ => rfl
  have c1 : ∀ γ δ, w391106 (γ * δ) = w391106 γ * w391106 δ := fun γ δ => LinearMap.ext fun b => by
    show w656176 ℚ (γ * δ) * b * w656176 ℚ (γ * δ)⁻¹ = w656176 ℚ γ * (w656176 ℚ δ * b * w656176 ℚ δ⁻¹) * w656176 ℚ γ⁻¹
    simp only [_root_.mul_inv_rev, w283727, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => w391106 γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, w391106 γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ ((h2 γ hγ).2.1 δ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show w391106 γ * w391106 δ - 1 - (w391106 γ - 1) - (w391106 δ - 1) = (w391106 γ - 1) * (w391106 δ - 1) by noncomm_ring] at this
    exact this
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f ((y - y') i)) ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, w747348, w583709⟩ := h3 y hy y' hy'
    have : T (fun i => f ((y - y') i)) = ∑ i ∈ s, f (c i) • (w391106 (π i) - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (w583709 (w693447 ℝ b))
      simp only [ad, w283547, ← w716265 (K := ℝ), Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
        smul_sub, map_sub f.mapMatrix, map_sum, w888910] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm]
      simp only [smul_sub]
      exact e
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (w747348 i hi))
  obtain ⟨y, hy⟩ := h0
  obtain ⟨U, u1, w780697, w991243⟩ := (w485162 D (𝒜.comap T) y).1 ⟨h1 hy, fun x hx x' hx' => by
    rw [Submodule.mem_comap, show T (ad D.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, w343292]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx)), fun x hx => by
    rw [w605519]
    refine neg_mem (w990276 fun f => ?_)
    rw [show ad D.L ℝ (w729349 x) = _ from (w019932 x).symm, w427675]
    obtain ⟨w, w747348, w583709⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      refine ⟨_, v1 _ ((h2 γ hγ).2.2 y hy) y hy f, ?_⟩
      have e := w427675 f (w656176 ℚ γ) y
      rw [show w693447 ℝ (w656176 ℚ γ) *ᵥ y = v089970 γ y from congrArg (· *ᵥ y) (w716265 _)] at e
      show ad D.L ℚ _ = w656176 ℚ γ * _ * w656176 ℚ γ⁻¹ - ad D.L ℚ _
      rw [← w490301 (h2 γ hγ).1, ← w550753, ← e]
      exact congrArg _ (funext fun i => map_sub f _ _))) : 𝒜 ≤ ((𝒜.comap T).map (w447472 D.L ℚ)).comap
        (LinearMap.applyₗ (ad D.L ℚ fun i => f (y i)))) hx
    exact w304938 D.mem (w583709.trans ((hT x _).trans (w343292 x _).symm)) ▸ w747348⟩
  have w247127 : B ⊆ D.v460018 U y := fun x hx => w991243.ge ⟨h1 hx, w990276 (v1 x hx y hy)⟩
  refine ⟨U, fun x hx => ⟨((w485162 D U y).2 w780697).1 x (w247127 hx), fun x' hx' =>
    ⟨h1 hx', sub_sub_sub_cancel_right x' x y ▸ sub_mem (w247127 hx').2 (w247127 hx).2⟩⟩, fun x hx => ?_⟩
  obtain ⟨m, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le (u1 hx))
  choose γ g1 g2 using fun i => (t i).2
  refine ⟨m, c, γ, g1, fun b => ?_⟩
  rw [← hT, ← ht, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl

theorem w107538 {R : Type} [CommRing R] (y u w : w295602 n R) :
    ad L R y *ᵥ ad L R u *ᵥ w = ad L R (ad L R y *ᵥ u) *ᵥ w + ad L R u *ᵥ ad L R y *ᵥ w := by
  rw [w343292, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]

theorem w147144 (D : w063846) {y : w295602 D.n ℝ} (h : y ∈ w715738 D.L) (u : w295602 D.n ℂ) : D.v132842 y *ᵥ u = u ↔ D.w046811 y *ᵥ u = I • u := by
  have h3 : D.w046811 y ^ 3 = -D.w046811 y := w178239 h
  rw [w063846.v132842]
  generalize D.w046811 y = A at h3
  constructor
  · intro e
    have : A * -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) = I • -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) := by
      rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
        smul_smul I, I_mul_I, neg_one_smul, add_comm]
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · intro e
    rw [neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul I, I_mul_I]
    module

theorem w766155 (D : w063846) {y z : w295602 D.n ℝ} {ξ : w295602 D.n ℂ} {T' : w427199 D.n ℂ} (h1 : w954675 D.L (D.e2 ξ)) (h2 : D.w062698 ξ D.y₀ y)
    (h3 : T' * D.e2 ξ = 1) (hz : z ∈ D.pp y)
    (h : (1 - D.v132842 D.y₀) * T' * ad D.L ℂ (v337716 z) * D.e2 ξ * D.v132842 D.y₀ = 0) : z = 0 := by
  have hy : y ∈ w715738 D.L := connectedComponentIn_subset _ _ h2.1
  have w247127 := (w147144 D hy _).1 h2.2
  have w915672 : D.w046811 y ^ 3 = -D.w046811 y := w178239 hy
  generalize D.e2 ξ = T at *
  have h4 := mul_eq_one_comm.1 h3
  obtain ⟨w, hw⟩ : ∃ w, w = v337716 y - T *ᵥ v337716 D.y₀ := ⟨_, rfl⟩
  have t1 : T * D.w046811 D.y₀ * T' = D.w046811 y - ad D.L ℂ w := by
    rw [w063846.w046811, w063846.w046811, ← w550753, hw, sub_sub_cancel, h1.w819044 h4]
  rw [← hw] at w247127
  have w617143 : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ z = -z := by
    obtain ⟨x, rfl⟩ := hz
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', hy.1, neg_mulVec]
  have w929975 : ∀ a b, ad D.L ℂ (v337716 a) *ᵥ v337716 b = v337716 (ad D.L ℝ a *ᵥ b) := fun a b => by rw [w108612, w801708]
  obtain ⟨u, hu⟩ : ∃ u, u = v337716 z - I • v337716 (ad D.L ℝ y *ᵥ z) := ⟨_, rfl⟩
  have u1 : D.w046811 y *ᵥ u = I • u := by
    rw [hu, mulVec_sub, mulVec_smul, w063846.w046811, w929975, w929975, w617143, show v337716 (-z) = -v337716 z from funext fun _ => ofReal_neg _,
      smul_sub, smul_smul, I_mul_I]
    module
  have w780697 : ad D.L ℂ w *ᵥ u = 0 := by
    have e : D.w046811 y *ᵥ ad D.L ℂ w *ᵥ u = (2 * I) • ad D.L ℂ w *ᵥ u := by
      refine (w107538 _ _ _).trans ?_
      rw [show ad D.L ℂ (v337716 y) = D.w046811 y from rfl, w247127, u1, w758509, smul_mulVec, mulVec_smul]
      module
    generalize ad D.L ℂ w *ᵥ u = s at e
    have e2 := congrArg (· *ᵥ s) w915672
    simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul] at e2
    rw [← neg_smul, ← sub_eq_zero, ← sub_smul,
      show 2 * I * (2 * I) * (2 * I) - -(2 * I) = -6 * I by linear_combination 8 * I * I_mul_I] at e2
    exact (smul_eq_zero.1 e2).resolve_left (by simp)
  have w991243 : D.v132842 D.y₀ *ᵥ T' *ᵥ u = T' *ᵥ u := (w147144 D D.mem _).2 (by
    rw [← mulVec_smul, ← u1, ← sub_zero (D.w046811 y *ᵥ u), ← w780697, ← sub_mulVec, ← t1, mulVec_mulVec, mulVec_mulVec,
      ← mul_assoc, ← mul_assoc, h3, one_mul])
  have u4 := congrArg (· *ᵥ T' *ᵥ u) h
  simp only [← mulVec_mulVec, w991243, zero_mulVec] at u4
  rw [mulVec_mulVec u T, h4, one_mulVec, sub_mulVec, one_mulVec, sub_eq_zero] at u4
  have w801816 := congrArg (T *ᵥ ·) ((w147144 D D.mem _).1 u4.symm)
  have w456038 : ad D.L ℂ (v337716 z) *ᵥ u = -I • v337716 (ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z) := by
    rw [hu, mulVec_sub, w567354, mulVec_smul, w929975, zero_sub, neg_smul]
  have w475049 : D.w046811 y *ᵥ ad D.L ℂ (v337716 z) *ᵥ u = 0 := by
    rw [w456038, mulVec_smul, w063846.w046811, w929975, w107538, w567354, w617143, mulVec_neg, w567354, neg_zero, add_zero]
    exact smul_eq_zero_of_right _ (funext fun _ => ofReal_zero)
  generalize ad D.L ℂ (v337716 z) *ᵥ u = k at w801816 w456038 w475049
  simp only [mulVec_smul, mulVec_mulVec, h4, ← mul_assoc, t1, one_mulVec, sub_mulVec, w475049, zero_sub] at w801816
  have w303567 := w107538 (L := D.L) (v337716 y) w k
  rw [show ad D.L ℂ (v337716 y) = D.w046811 y from rfl, w247127, w475049, w758509, smul_mulVec, mulVec_zero, add_zero,
    neg_eq_iff_eq_neg.1 w801816, mulVec_neg, mulVec_smul, w475049, smul_zero, neg_zero, smul_neg, smul_smul, I_mul_I, neg_one_smul,
    neg_neg, w456038] at w303567
  have w824431 : ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z = 0 := funext fun i =>
    ofReal_eq_zero.1 (congrFun ((smul_eq_zero.1 w303567.symm).resolve_left (by simp)) i)
  have w353047 : ad D.L ℝ y *ᵥ z = 0 := by
    by_contra h0
    have := hy.2.dotProduct_mulVec_pos h0
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w617143,
      mulVec_neg, show ∀ a : w295602 D.n ℝ, a + (2 : ℝ) • -a = -a from fun a => by module, mulVec_neg, neg_neg] at this
    nth_rewrite 1 [w605519] at this
    rw [neg_dotProduct, w519622, w824431] at this
    simp at this
  rw [w353047, mulVec_zero] at w617143
  exact neg_eq_zero.1 w617143.symm

theorem w683787 (w485162 : F.w814132) (D : w063846) {B : Set (w295602 D.n ℝ)} {Γ : Set (w473129 D.n)} {U : w508236 D.n} (h : v174850 D B Γ U) {y : w295602 D.n ℝ}
    (hy : y ∈ B) {𝔥 : Submodule ℂ (w427199 D.n ℂ)} (h1 : w598045 𝔥)
    (h2 : ∀ γ ∈ Γ, w337852 𝔥 fun b => γ.1.map Int.cast * b * γ⁻¹.1.map Int.cast) {z : w295602 D.n ℝ} (hz : z ∈ w398963 U) :
    ad D.L ℂ (v337716 z) ∈ 𝔥 := by
  have a1 : ∀ x ∈ U, ∀ b, (∀ a ∈ 𝔥, a * b - b * a ∈ 𝔥) → w693447 ℂ (ad D.L ℚ x) * b - b * w693447 ℂ (ad D.L ℚ x) ∈ 𝔥 := by
    intro x hx b hb
    obtain ⟨m, c, γ, g1, g2⟩ := h.span x hx
    have : w693447 ℂ (ad D.L ℚ x) * b - b * w693447 ℂ (ad D.L ℚ x) =
        ∑ i, (c i : ℂ) • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b) := by
      clear hb
      induction b using Matrix.induction_on' with
      | h_zero => simp
      | h_add a b ha hb =>
        simp only [mul_add, add_mul, add_sub_add_comm, smul_add, Finset.sum_add_distrib, ha, hb]
      | h_std_basis i j t =>
        have e := congrArg (fun M => t • w693447 ℂ M) (g2 (single i j 1))
        have e1 : t • w693447 ℂ (single i j 1) = single i j t := Matrix.ext fun k l => by
          simp [w693447, single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        simp only [map_sub, map_mul, map_sum, w098551, w716265] at e
        simp only [← e1, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm _ t, ← Finset.smul_sum]
        exact e
    rw [this]
    exact sum_mem fun i _ => 𝔥.smul_mem _ (h2 _ (g1 i) 𝔥 b h1 hb)
  have a2 : ∀ x ∈ D.w107538 U, w693447 ℂ (ad D.L ℚ x) ∈ 𝔥 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [w343292, map_sub, map_mul, map_mul]
      exact a1 a ha _ fun s hs => neg_sub (w693447 ℂ (ad D.L ℚ b) * s) _ ▸ neg_mem (a1 b hb s fun t ht => h1 t ht s hs)
    | zero => rw [w611040, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [w512220, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [w758509, w098551]; exact 𝔥.smul_mem _ ha
  rw [((w485162 D U y).2 (h.w983705 y hy).1).2.1] at a2
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [show v337716 (w729349 x) = fun i => (x i : ℂ) from funext fun _ => ofReal_ratCast _, ← w019932]
    exact a2 x hx
  | zero => rw [show v337716 (0 : w295602 D.n ℝ) = 0 from funext fun _ => ofReal_zero, w611040]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show v337716 (a + b) = v337716 a + v337716 b from funext fun _ => ofReal_add _ _, w512220]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show v337716 (t • a) = (t : ℂ) • v337716 a from funext fun _ => ofReal_mul _ _, w758509]; exact 𝔥.smul_mem _ ha

theorem w914503 (D : w063846) (U : w508236 D.n) (y : w295602 D.n ℝ) (P Q : w427199 D.n ℂ) (E : Submodule ℂ (w427199 D.n ℂ))
    (h1 : ∀ z ∈ w398963 U, P * ad D.L ℂ (v337716 z) * Q ∈ E) (h2 : ∀ z ∈ D.pp y, P * ad D.L ℂ (v337716 z) * Q = 0 → z = 0) :
    D.w457948 U y ≤ Module.finrank ℂ E := by
  let φ : ↥(w398963 U ⊓ D.pp y) →ₗ[ℝ] E := ⟨⟨fun z => ⟨_, h1 z z.2.1⟩, fun a b => Subtype.ext (by
    show P * ad D.L ℂ (v337716 (a.1 + b.1)) * Q = _ + _
    rw [show v337716 (a.1 + b.1) = v337716 a.1 + v337716 b.1 from funext fun _ => ofReal_add _ _, w512220, mul_add, add_mul])⟩,
    fun t a => Subtype.ext (by
      show P * ad D.L ℂ (v337716 (t • a.1)) * Q = t • (P * ad D.L ℂ (v337716 a.1) * Q)
      rw [show v337716 (t • a.1) = (t : ℂ) • v337716 a.1 from funext fun _ => ofReal_mul _ _, w758509, mul_smul_comm,
        smul_mul_assoc, Complex.coe_smul])⟩
  have := LinearMap.finrank_le_finrank_of_injective (f := φ) ((injective_iff_map_eq_zero φ).2 fun z hz =>
    Subtype.ext (h2 z z.2.2 (congrArg Subtype.val hz)))
  rw [finrank_real_of_complex] at this
  exact Nat.div_le_of_le_mul this
end w610521

open w610521 in
theorem v454453 (lv : F.w249175) (w485162 : F.w814132) (w143956 : w511764) (w088828 : w424230) : w776300 := by
  intro D c M a ρ w418446 w193074 h₁ h₂ hg d e _ _ h S Γ hcov hconn
  obtain ⟨R, r1, r2⟩ := w088828 D c M a ρ w418446 w193074 h₁ h₂ hg
  have hX : ∀ x ∈ S, c.pt x.2.1 ∈ D.X := fun x hx => (c.bij.1 _ ((hcov.mem x hx).2 1 (one_mem _))).1
  refine w539153 w485162 D (fun γ : D.w499190 M => γ.1) (hconn.1.image _) (Set.image_subset_iff.2 hX) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    have h1 := (((lv D M).1 _).1 γ.2).1
    refine ⟨h1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.w050415 γ hγ x hx, (congrArg c.pt ((if_pos ((hcov.mem x hx).2 1 (one_mem _))).trans
        (hg.1 γ x.2.1).1)).trans (c.bij.2 _ (h1.2.le ⟨_, hX x hx, rfl⟩)).2.1⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, w747348, w583709⟩ := w143956 _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, w747348 i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (w583709 b)
    simp only [r1, r2, ← smul_sub, ← w550753, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (two_ne_zero' ℝ),
      Finset.smul_sum] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

open w610521 in
theorem top (w485162 : F.w814132) (hc : Lie.w725101) (coe : Lie.w264051) : w424917 := by
  intro D c M a ρ w418446 w193074 h₁ h₂ hg B Γ U 𝔥 E v w573381 hB hm h1 h2 h3 _
  obtain ⟨w223984, y2⟩ := c.bij.1 v w573381
  obtain ⟨a1, -, -, -, -, -, a2⟩ := hc _ D.L _ D.mem
  obtain ⟨b, w747348, w583709⟩ := a1.surjOn w223984
  obtain ⟨w462446, w810668⟩ := (coe D _ (mem_connectedComponentIn D.mem)).2.2 b w747348
  have w623347 := (c.bij.2 _ w223984).2.2
  rw [w583709] at w462446 w810668
  rw [y2, w462446] at w623347
  have e1 := (hg.2 v).1
  have e2 : w193074.map (MvPolynomial.eval v) * w418446.map (MvPolynomial.eval v) = 1 :=
    Matrix.map_mul.symm.trans (by rw [h₂.1]; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [w623347] at e1
  refine w914503 D U _ ((1 - D.v132842 D.y₀) * w193074.map (MvPolynomial.eval v)) (w418446.map (MvPolynomial.eval v) * D.v132842 D.y₀) E
    (fun z hz => ?_) fun z hz h0 => ?_
  · rw [← mul_assoc]
    refine h3 _ (w683787 w485162 D hm hB h1 ?_ hz)
    rintro _ ⟨γ, hγ, rfl⟩
    have := h2 γ hγ
    have w694113 : ρ γ = γ.1.1 := (hg.1 γ v).2
    have w033666 : ρ γ⁻¹ = γ.1⁻¹.1 := (hg.1 γ⁻¹ v).2
    show w337852 𝔥 fun b => γ.1.1.map Int.cast * b * γ.1⁻¹.1.map Int.cast
    rw [← w694113, ← w033666]
    exact this
  · rw [← mul_assoc, e1] at h0
    exact w766155 D (a2 b w747348).1.2 w810668 (e1 ▸ e2) hz h0

end w581521.v783488
