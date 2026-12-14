import Mathlib
import P.M53575
import P.M62636
import P.M32929
set_option autoImplicit false
noncomputable section
namespace w581521.w209888
open Matrix Filter Topology IsUltrametricDist
open w581521.E (w625294)

section Exp
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open w581521.E.w590302

abbrev w383115 (l : ℕ) [Fact l.Prime] : ℝ := ‖(l : ℚ_[l])‖

theorem w894172 : 0 < w383115 l := w575353
theorem w067533 : w383115 l < 1 := v385814

theorem w071037 (k : ℕ) : w383115 l ^ k ≤ ‖((k.factorial : ℕ) : ℚ_[l])‖ := by
  by_contra h
  push_neg at h
  have e : w383115 l = (l : ℝ)⁻¹ := Padic.norm_p
  have hρ : w383115 l ^ k = (l : ℝ) ^ (-(k : ℤ)) := by rw [e, _root_.zpow_neg, zpow_natCast, inv_pow]
  have h' : ‖((k.factorial : ℤ) : ℚ_[l])‖ < (l : ℝ) ^ (-(k : ℤ)) := by rw [← hρ]; exact_mod_cast h
  have h2 := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ _).1 h'
  have h3 : ‖((k.factorial : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    convert h2 using 2; push_cast; ring
  have h4 := (Padic.norm_int_le_pow_iff_dvd _ _).1 h3
  have h5 : l ^ (k + 1) ∣ k.factorial := by exact_mod_cast h4
  have w911673 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).1 h5
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at w911673
  · have := padicValNat_factorial_lt_of_ne_zero (p := l) hk.ne'
    omega

def w069262 (A : w427199 n ℚ_[l]) (k : ℕ) : w427199 n ℚ_[l] := ((k.factorial : ℚ_[l]))⁻¹ • A ^ k
def w238219 (A : w427199 n ℚ_[l]) : w427199 n ℚ_[l] := ∑' k, w069262 A k

theorem w374459 : ‖(1 : w427199 n ℚ_[l])‖ ≤ 1 :=
  (w968726 zero_le_one).2 fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp

theorem w709369 (A : w427199 n ℚ_[l]) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, pow_zero]; exact w374459
  · exact norm_pow_le' A hk

theorem w039275 (A : w427199 n ℚ_[l]) (k : ℕ) : ‖w069262 A k‖ ≤ (w383115 l)⁻¹ ^ k * ‖A‖ ^ k := by
  unfold w069262
  rw [norm_smul, norm_inv]
  refine mul_le_mul ?_ (w709369 A k) (norm_nonneg _) (by positivity)
  rw [inv_pow]
  exact inv_anti₀ (pow_pos w894172 k) (w071037 k)

theorem w844611 {A : w427199 n ℚ_[l]} (h : ‖A‖ ≤ w383115 l ^ 2) (k : ℕ) : ‖w069262 A k‖ ≤ w383115 l ^ k := by
  refine (w039275 A k).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [inv_mul_le_iff₀ w894172, ← sq]
  exact h

theorem w935873 {A : w427199 n ℚ_[l]} (h : ‖A‖ ≤ w383115 l ^ 2) : Summable fun k => ‖w069262 A k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (w844611 h) (summable_geometric_of_lt_one w894172.le w067533)

theorem w702441 {A : w427199 n ℚ_[l]} (h : ‖A‖ ≤ w383115 l ^ 2) : Summable (w069262 A) := (w935873 h).of_norm

theorem w596032 {f : ℕ → w427199 n ℚ_[l]} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C) :
    ‖∑' k, f k‖ ≤ C :=
  le_of_tendsto' (hf.hasSum.tendsto_sum_nat).norm fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k _ => h k

theorem w228472 (A : w427199 n ℚ_[l]) : w069262 A 0 = 1 := by simp [w069262]
theorem w935028 (A : w427199 n ℚ_[l]) : w069262 A 1 = A := by simp [w069262]

theorem w669942 {A : w427199 n ℚ_[l]} (h : ‖A‖ ≤ w383115 l ^ 2) : ‖w238219 A‖ ≤ 1 :=
  w596032 (w702441 h) zero_le_one fun k => (w844611 h k).trans (pow_le_one₀ w894172.le w067533.le)

theorem w880852 {A : w427199 n ℚ_[l]} (h : ‖A‖ ≤ w383115 l ^ 2) :
    ‖w238219 A - 1 - A‖ ≤ (w383115 l)⁻¹ ^ 2 * ‖A‖ ^ 2 := by
  have s := w702441 h
  have e : w238219 A - 1 - A = ∑' k, w069262 A (k + 2) := by
    rw [w238219, ← s.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, w228472, w935028]
    abel
  rw [e]
  have h1 : (w383115 l)⁻¹ * ‖A‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ w894172, mul_one]
    exact h.trans (pow_le_of_le_one w894172.le w067533.le two_ne_zero)
  refine w596032 ((summable_nat_add_iff 2).2 s) (by positivity) fun k => (w039275 A (k + 2)).trans ?_
  calc (w383115 l)⁻¹ ^ (k + 2) * ‖A‖ ^ (k + 2) = ((w383115 l)⁻¹ * ‖A‖) ^ k * ((w383115 l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by ring
    _ ≤ 1 * ((w383115 l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by gcongr; exact pow_le_one₀ (by positivity) h1
    _ = _ := one_mul _

theorem w899107 (p q : ℕ) : (((p + q).factorial : ℚ_[l]))⁻¹ * ((p + q).choose p : ℚ_[l]) =
    ((p.factorial : ℚ_[l]))⁻¹ * ((q.factorial : ℚ_[l]))⁻¹ := by
  have e : ((p + q).choose p : ℚ_[l]) * p.factorial * q.factorial = (p + q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have h1 : (p.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have h2 : (q.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have h3 : ((p + q).choose p : ℚ_[l]) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  rw [← e]; field_simp

theorem w668011 {A B : w427199 n ℚ_[l]} (c : Commute A B) (k : ℕ) :
    ∑ w837989 ∈ Finset.HasAntidiagonal.antidiagonal k, w069262 A w837989.1 * w069262 B w837989.2 = w069262 (A + B) k := by
  show _ = ((k.factorial : ℚ_[l]))⁻¹ • (A + B) ^ k
  rw [c.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun w837989 hpq => ?_
  obtain ⟨p, q⟩ := w837989
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  simp only at hpq ⊢
  subst hpq
  simp only [w069262]
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, w899107]

theorem w542252 {A B : w427199 n ℚ_[l]} (hA : ‖A‖ ≤ w383115 l ^ 2) (hB : ‖B‖ ≤ w383115 l ^ 2) (c : Commute A B) :
    w238219 A * w238219 B = w238219 (A + B) := by
  show (∑' k, w069262 A k) * (∑' k, w069262 B k) = ∑' k, w069262 (A + B) k
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (w935873 hA) (w935873 hB)).trans
    (tsum_congr (w668011 c))

theorem w161491 : w238219 (0 : w427199 n ℚ_[l]) = 1 := by
  rw [w238219, tsum_eq_single 0 fun k hk => by simp [w069262, zero_pow hk], w228472]

theorem w249696 {A : w427199 n ℚ_[l]} (h : ‖A‖ ≤ w383115 l ^ 2) : w238219 A * w238219 (-A) = 1 := by
  rw [w542252 h (by rwa [norm_neg]) (Commute.refl A).neg_right, add_neg_cancel, w161491]

def w091480 (L : w148367 n) : w295602 n ℚ_[l] →ₗ[ℚ_[l]] w427199 n ℚ_[l] where
  toFun := ad L ℚ_[l]
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [ad, Finset.smul_sum, smul_smul]

def w105019 (x : w295602 n ℚ_[l]) : w427199 n ℚ_[l] →ₗ[ℚ_[l]] w295602 n ℚ_[l] where
  toFun M := M *ᵥ x
  map_add' M N := add_mulVec M N x
  map_smul' c M := smul_mulVec c M x

theorem w945329 (M : w427199 n ℚ_[l]) (v : w295602 n ℚ_[l]) : ‖M *ᵥ v‖ ≤ ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)

theorem w799097 (L : w148367 n) (v : w295602 n ℚ_[l]) : ‖ad L ℚ_[l] v‖ ≤ ‖v‖ := by
  rw [ad]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have hC : ‖(L.c i).map (Int.cast : ℤ → ℚ_[l])‖ ≤ 1 :=
    (w968726 zero_le_one).2 fun a b => by simpa using Padic.norm_int_le_one (p := l) (L.c i a b)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hC).trans (norm_le_pi_norm v i)

theorem w836901 (L : w148367 n) {D : w427199 n ℚ_[l]}
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : w295602 n ℚ_[l]) (k : ℕ) :
    D ^ k * ad L ℚ_[l] x =
      ∑ w837989 ∈ Finset.HasAntidiagonal.antidiagonal k, k.choose w837989.1 • (ad L ℚ_[l] (D ^ w837989.1 *ᵥ x) * D ^ w837989.2) := by
  set w779333 := LinearMap.mulLeft ℚ_[l] D
  set w392597 := LinearMap.mulRight ℚ_[l] D
  set δ := w779333 - w392597
  have hc : Commute δ w392597 := (LinearMap.commute_mulLeft_right D D).sub_left (Commute.refl w392597)
  have h1 : ∀ M, δ M = D * M - M * D := fun M => rfl
  have hδ : ∀ p y, (δ ^ p) (ad L ℚ_[l] y) = ad L ℚ_[l] (D ^ p *ᵥ y) := by
    intro p
    induction p with
    | zero => intro y; simp
    | succ p ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, h1, hD, mulVec_mulVec, ← pow_succ']
  have e1 : w779333 = δ + w392597 := by simp [δ]
  have e2 : D ^ k * ad L ℚ_[l] x = (w779333 ^ k) (ad L ℚ_[l] x) := by rw [LinearMap.pow_mulLeft]; rfl
  rw [e2, e1, hc.add_pow', LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun w837989 _ => ?_
  rw [LinearMap.smul_apply, (hc.pow_pow w837989.1 w837989.2).eq, Module.End.mul_apply, hδ, LinearMap.pow_mulRight]
  rfl

theorem w954913 (L : w148367 n) {D : w427199 n ℚ_[l]} (h : ‖D‖ ≤ w383115 l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : w295602 n ℚ_[l]) :
    w238219 D * ad L ℚ_[l] x = ad L ℚ_[l] (w238219 D *ᵥ x) * w238219 D := by
  let ψ : w427199 n ℚ_[l] →ₗ[ℚ_[l]] w427199 n ℚ_[l] := (w091480 L).comp (w105019 x)
  let w490485 := LinearMap.toContinuousLinearMap ψ
  have hs := w702441 h
  have hf : Summable fun p => ‖ψ (w069262 D p)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => (w799097 L _).trans (w945329 _ _)) ((w935873 h).mul_right ‖x‖)
  calc w238219 D * ad L ℚ_[l] x = ∑' k, w069262 D k * ad L ℚ_[l] x := (hs.tsum_mul_right _).symm
    _ = ∑' k, ∑ w837989 ∈ Finset.HasAntidiagonal.antidiagonal k, ψ (w069262 D w837989.1) * w069262 D w837989.2 := tsum_congr fun k => by
      rw [w069262, smul_mul_assoc, w836901 L hD x k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w837989 hpq => ?_
      obtain ⟨p, q⟩ := w837989
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      simp only at hpq ⊢
      subst hpq
      rw [w069262, w069262, map_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, w899107]
      rfl
    _ = (∑' p, ψ (w069262 D p)) * ∑' q, w069262 D q :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf (w935873 h)).symm
    _ = ψ (w238219 D) * w238219 D := by
      rw [w238219]
      congr 1
      exact (w490485.map_tsum hs).symm
    _ = _ := rfl

theorem w936239 (L : w148367 n) {D : w427199 n ℚ_[l]} (h : ‖D‖ ≤ w383115 l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) : w581521.Lie.v298013 L (w238219 D) := by
  have h' : ‖-D‖ ≤ w383115 l ^ 2 := by rwa [norm_neg]
  have w399631 := w249696 h'
  rw [neg_neg] at w399631
  exact ⟨⟨⟨w238219 D, w238219 (-D), w249696 h, w399631⟩, rfl⟩, w954913 L h hD⟩

theorem w736891 (L : w148367 n) (c : ℚ_[l]) (y x : w295602 n ℚ_[l]) :
    (c • ad L ℚ_[l] y) * ad L ℚ_[l] x - ad L ℚ_[l] x * (c • ad L ℚ_[l] y) =
      ad L ℚ_[l] ((c • ad L ℚ_[l] y) *ᵥ x) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mulVec, w581521.L.w758509, w581521.L.w343292]

theorem w262883 (L : w148367 n) {X : w427199 n ℚ_[l]} (h : ‖X‖ ≤ w383115 l ^ 2)
    (hD : ∀ x, X * ad L ℚ_[l] x - ad L ℚ_[l] x * X = ad L ℚ_[l] (X *ᵥ x)) :
    w490593 L (w238219 X) ∧ (w238219 X)⁻¹ = w238219 (-X) := by
  have h' : ‖-X‖ ≤ w383115 l ^ 2 := by rwa [norm_neg]
  have e : (w238219 X)⁻¹ = w238219 (-X) := Matrix.inv_eq_right_inv (w249696 h)
  refine ⟨⟨w936239 L h hD, (w968726 zero_le_one).1 (w669942 h), ?_⟩, e⟩
  rw [e]; exact (w968726 zero_le_one).1 (w669942 h')

theorem w952465 {A : w427199 n ℚ_[l]} (h : ‖A‖ ≤ w383115 l ^ 2) (V : Submodule ℚ_[l] (w295602 n ℚ_[l]))
    (hV : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, w238219 A *ᵥ v ∈ V := by
  intro v w573381
  have hk : ∀ k, w069262 A k *ᵥ v ∈ V := fun k => by
    rw [w069262, smul_mulVec]
    refine V.smul_mem _ ?_
    induction k with
    | zero => simpa using w573381
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV _ ih
  have hs : HasSum (fun k => w069262 A k *ᵥ v) (w238219 A *ᵥ v) :=
    (w702441 h).hasSum.mapL (LinearMap.toContinuousLinearMap (w105019 v))
  exact V.closed_of_finiteDimensional.mem_of_tendsto hs.tendsto_sum_nat
    (Eventually.of_forall fun N => V.sum_mem fun k _ => hk k)

theorem w968511 {A T : w427199 n ℚ_[l]} (h : ‖A‖ ≤ w383115 l ^ 2) (c : Commute A T) : Commute (w238219 A) T := by
  have hs := w702441 h
  show w238219 A * T = T * w238219 A
  exact (hs.tsum_mul_right T).symm.trans ((tsum_congr fun k => by
    show w069262 A k * T = T * w069262 A k
    rw [w069262, smul_mul_assoc, mul_smul_comm, (c.pow_left k).eq]).trans (hs.tsum_mul_left T))

theorem w427738 (m : ℕ) : (l : ℝ) ^ (-(m : ℤ)) = w383115 l ^ m := by
  rw [w383115, Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem w419766 (𝔥 : w579530 n ℚ_[l]) (m : ℕ) : v139598 𝔥 m (1 : w427199 n ℚ_[l]) :=
  fun a ha _ => ⟨a, ha, by rw [one_mulVec, sub_self, norm_zero]; positivity⟩

theorem w541581 (𝔥 : w579530 n ℚ_[l]) {m : ℕ} {g : w427199 n ℚ_[l]} (h : ‖g - 1‖ ≤ w383115 l ^ m) : v139598 𝔥 m g :=
  fun a ha w173738 => ⟨a, ha, by
    rw [w427738]
    have e : g *ᵥ a - a = (g - 1) *ᵥ a := by rw [sub_mulVec, one_mulVec]
    rw [e]
    exact ((w945329 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) w173738)).trans h⟩

theorem w465226 (𝔥 : w579530 n ℚ_[l]) (m : ℕ) {g : w427199 n ℚ_[l]} (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : v139598 𝔥 m g :=
  fun a ha _ => ⟨g *ᵥ a, h a ha, by rw [sub_self, norm_zero]; positivity⟩

theorem w977051 {𝔥 : w579530 n ℚ_[l]} {m : ℕ} {u v : w427199 n ℚ_[l]} (hu : ‖u‖ ≤ 1) (w573381 : ‖v‖ ≤ 1)
    (pu : v139598 𝔥 m u) (w165243 : v139598 𝔥 m v) : v139598 𝔥 m (u * v) := fun a ha w173738 => by
  obtain ⟨b, hb, w271599⟩ := w165243 a ha w173738
  have nb : ‖b‖ ≤ 1 := by
    have e : b = v *ᵥ a + -(v *ᵥ a - b) := by abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (w945329 _ _).trans (mul_le_one₀ w573381 (norm_nonneg _) w173738)
    · rw [norm_neg]
      rw [w427738] at w271599
      exact w271599.trans (pow_le_one₀ w894172.le w067533.le)
  obtain ⟨b', hb', w280803⟩ := pu b hb nb
  refine ⟨b', hb', ?_⟩
  have e : (u * v) *ᵥ a - b' = u *ᵥ (v *ᵥ a - b) + (u *ᵥ b - b') := by
    rw [← mulVec_mulVec, mulVec_sub]; abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ?_ w280803)
  exact ((w945329 _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)).trans w271599

theorem w746547 (X X' : w427199 n ℚ_[l]) {r : ℝ} (hr : 0 ≤ r) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) (k : ℕ) :
    ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r ^ k * ‖X' - X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : X' ^ (k + 1 + 1) - X ^ (k + 1 + 1) =
        X' * (X' ^ (k + 1) - X ^ (k + 1)) + (X' - X) * X ^ (k + 1) := by
      rw [pow_succ' X' (k + 1), pow_succ' X (k + 1), mul_sub, sub_mul]; abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (w479395 _ _).trans ?_
      calc ‖X'‖ * ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r * (r ^ k * ‖X' - X‖) :=
            mul_le_mul hX' ih (norm_nonneg _) hr
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring
    · refine (w479395 _ _).trans ?_
      calc ‖X' - X‖ * ‖X ^ (k + 1)‖ ≤ ‖X' - X‖ * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_left ((w709369 X _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)) (norm_nonneg _)
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring

theorem w919830 {X X' : w427199 n ℚ_[l]} {r : ℝ} (hr : r ≤ w383115 l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖w238219 X' - w238219 X - (X' - X)‖ ≤ (w383115 l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have w575353 : 0 ≤ r := (norm_nonneg _).trans hX
  have s1 := w702441 (hX.trans hr)
  have s2 := w702441 (hX'.trans hr)
  have t1 := (summable_nat_add_iff 2).2 s1
  have t2 := (summable_nat_add_iff 2).2 s2
  have e : w238219 X' - w238219 X - (X' - X) = ∑' k, (w069262 X' (k + 2) - w069262 X (k + 2)) := by
    rw [Summable.tsum_sub t2 t1]
    have a1 := s1.sum_add_tsum_nat_add 2
    have a2 := s2.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, w228472, w935028] at a1 a2
    rw [w238219, w238219, ← a1, ← a2]
    abel
  rw [e]
  have hq : (w383115 l)⁻¹ * r ≤ 1 := by
    rw [inv_mul_le_iff₀ w894172, mul_one]
    exact hr.trans (pow_le_of_le_one w894172.le w067533.le two_ne_zero)
  refine w596032 (t2.sub t1) (by positivity) fun k => ?_
  have e2 : w069262 X' (k + 2) - w069262 X (k + 2) = (((k + 2).factorial : ℚ_[l]))⁻¹ • (X' ^ (k + 2) - X ^ (k + 2)) := by
    rw [w069262, w069262, smul_sub]
  rw [e2, norm_smul, norm_inv]
  have f := w071037 (l := l) (k + 2)
  have p := w746547 X X' w575353 hX hX' (k + 1)
  calc ‖(((k + 2).factorial : ℕ) : ℚ_[l])‖⁻¹ * ‖X' ^ (k + 2) - X ^ (k + 2)‖
      ≤ ((w383115 l) ^ (k + 2))⁻¹ * (r ^ (k + 1) * ‖X' - X‖) :=
        mul_le_mul (inv_anti₀ (pow_pos w894172 _) f) p (norm_nonneg _) (by positivity)
    _ = ((w383115 l)⁻¹ * r) ^ k * ((w383115 l)⁻¹ ^ 2 * r * ‖X' - X‖) := by rw [← inv_pow]; ring
    _ ≤ 1 * ((w383115 l)⁻¹ ^ 2 * r * ‖X' - X‖) := by gcongr; exact pow_le_one₀ (by positivity) hq
    _ = _ := one_mul _

theorem w508480 {X X' : w427199 n ℚ_[l]} {r : ℝ} (hr : r ≤ w383115 l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖w238219 (-X) * w238219 X' - 1 - (X' - X)‖ ≤ (w383115 l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have w575353 : 0 ≤ r := (norm_nonneg _).trans hX
  have h1 : ‖-X‖ ≤ w383115 l ^ 2 := by rw [norm_neg]; exact hX.trans hr
  have hinv : w238219 (-X) * w238219 X = 1 := by
    have := w249696 h1
    rwa [neg_neg] at this
  have e : w238219 (-X) * w238219 X' - 1 - (X' - X) =
      w238219 (-X) * (w238219 X' - w238219 X - (X' - X)) + (w238219 (-X) - 1) * (X' - X) := by
    rw [mul_sub, mul_sub, hinv, sub_mul, one_mul]; abel
  rw [e]
  have w087246 : (w383115 l)⁻¹ ^ 2 * r ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos w894172 2), mul_one]; exact hr
  have n1 : ‖w238219 (-X) - 1‖ ≤ r := by
    have h2 := w880852 h1
    have e2 : w238219 (-X) - 1 = (w238219 (-X) - 1 - -X) + -X := by abel
    rw [e2]
    refine (norm_add_le_max _ _).trans (max_le (h2.trans ?_) (by rw [norm_neg]; exact hX))
    rw [norm_neg]
    calc (w383115 l)⁻¹ ^ 2 * ‖X‖ ^ 2 ≤ (w383115 l)⁻¹ ^ 2 * r ^ 2 := by gcongr
      _ = ((w383115 l)⁻¹ ^ 2 * r) * r := by ring
      _ ≤ 1 * r := by gcongr
      _ = r := one_mul r
  have one_le : 1 ≤ (w383115 l)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ w894172).2 w067533.le)
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (w479395 _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (w669942 h1)).trans (w919830 hr hX hX'))
  · refine (w479395 _ _).trans ?_
    calc ‖w238219 (-X) - 1‖ * ‖X' - X‖ ≤ r * ‖X' - X‖ := mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
      _ ≤ (w383115 l)⁻¹ ^ 2 * r * ‖X' - X‖ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left w575353 one_le) (norm_nonneg _)

theorem w681688 {A : w427199 n ℚ_[l]} (h : ‖A‖ ≤ w383115 l ^ 2) : ‖w238219 A - 1‖ ≤ ‖A‖ := by
  have e : w238219 A - 1 = (w238219 A - 1 - A) + A := by abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ((w880852 h).trans ?_) le_rfl)
  have q : (w383115 l)⁻¹ ^ 2 * ‖A‖ ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos w894172 2), mul_one]; exact h
  calc (w383115 l)⁻¹ ^ 2 * ‖A‖ ^ 2 = ((w383115 l)⁻¹ ^ 2 * ‖A‖) * ‖A‖ := by ring
    _ ≤ 1 * ‖A‖ := by gcongr
    _ = ‖A‖ := one_mul _

end Exp

section w358164
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open w581521.E.w590302

theorem w689117 (L : w148367 n) (𝔥 : w579530 n ℚ_[l]) (C : Submodule ℚ_[l] (w295602 n ℚ_[l])) (hC : C ⊓ w831843 L 𝔥 = ⊥) :
    ∃ (S : Finset (w295602 n ℚ_[l])) (N : ℕ) (K : ℝ), 0 < K ∧ (∀ s ∈ S, s ∈ 𝔥) ∧
      (∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1) ∧
      ∀ y ∈ C, ∀ (F : w427199 n ℚ_[l]) (δ : ℝ), 0 ≤ δ →
        (∀ s ∈ S, ∃ b ∈ 𝔥, ‖(ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - b‖ ≤ δ) →
          ‖y‖ ≤ K * max δ ‖F‖ := by
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian 𝔥
  have w681938 : ∀ s ∈ S, s ∈ 𝔥 := fun s hs => hS ▸ Submodule.subset_span hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, w383115 l ^ N * (∑ s ∈ S, ‖s‖) ≤ 1 := by
    have h0 : 0 ≤ ∑ s ∈ S, ‖s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ∑ s ∈ S, ‖s‖ + 1)) (w067533 (l := l))
    refine ⟨N, ?_⟩
    calc w383115 l ^ N * ∑ s ∈ S, ‖s‖ ≤ (∑ s ∈ S, ‖s‖ + 1)⁻¹ * (∑ s ∈ S, ‖s‖ + 1) := by
          gcongr
          linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have w116281 : ∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1 := fun s hs => by
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x : w295602 n ℚ_[l] => ‖x‖) (fun x _ => norm_nonneg x) hs) (by positivity)).trans hN
  obtain ⟨H', hc⟩ := Submodule.exists_isCompl 𝔥
  let π : w295602 n ℚ_[l] →ₗ[ℚ_[l]] w295602 n ℚ_[l] := H'.projection 𝔥 hc.symm
  have w240294 : ∀ v, π v = 0 ↔ v ∈ 𝔥 := fun v => Submodule.projection_apply_eq_zero_iff hc.symm
  let w409701 := LinearMap.toContinuousLinearMap π
  let Φ : C →ₗ[ℚ_[l]] (↥S → w295602 n ℚ_[l]) :=
    LinearMap.pi fun s : ↥S => π ∘ₗ (w105019 ((l : ℚ_[l]) ^ N • (s : w295602 n ℚ_[l]))) ∘ₗ (w091480 L) ∘ₗ C.subtype
  have w791637 : ∀ (y : C) (s : ↥S), Φ y s = π (ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • (s : w295602 n ℚ_[l]))) := fun _ _ => rfl
  have w392951 : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have h1 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • s) ∈ 𝔥 := fun s hs =>
      (w240294 _).1 ((w791637 y ⟨s, hs⟩).symm.trans (congrFun hy ⟨s, hs⟩))
    have h2 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ s ∈ 𝔥 := fun s hs => by
      have := 𝔥.smul_mem (((l : ℚ_[l]) ^ N)⁻¹) (h1 s hs)
      rwa [mulVec_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ w702372), one_smul] at this
    have h3 : Submodule.span ℚ_[l] (S : Set (w295602 n ℚ_[l])) ≤ 𝔥.comap (ad L ℚ_[l] y).mulVecLin :=
      Submodule.span_le.2 fun s hs => h2 s hs
    rw [hS] at h3
    have h4 : (y : w295602 n ℚ_[l]) ∈ w831843 L 𝔥 := by
      simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro b hb
      rw [w581521.L.w605519]
      exact 𝔥.neg_mem (h3 hb)
    have h5 : (y : w295602 n ℚ_[l]) ∈ C ⊓ w831843 L 𝔥 := ⟨y.2, h4⟩
    rw [hC] at h5
    exact Subtype.ext ((Submodule.mem_bot _).1 h5)
  obtain ⟨K0, w380436, hK0⟩ := Φ.exists_antilipschitzWith w392951
  refine ⟨S, N, K0 * (2 * ‖w409701‖) + 1, by positivity, w681938, w116281, fun y hy F δ δ0 hb => ?_⟩
  have hm : 0 ≤ max δ ‖F‖ := le_max_of_le_left δ0
  have hΦ : ‖Φ ⟨y, hy⟩‖ ≤ 2 * ‖w409701‖ * max δ ‖F‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
    obtain ⟨b, w514821, w271599⟩ := hb s s.2
    set w := (l : ℚ_[l]) ^ N • (s : w295602 n ℚ_[l])
    have e : Φ ⟨y, hy⟩ s = π ((ad L ℚ_[l] y + F) *ᵥ w - b) - π (F *ᵥ w) := by
      rw [map_sub, (w240294 b).2 w514821, sub_zero, add_mulVec, map_add, add_sub_cancel_right]
      rfl
    rw [e]
    have n1 : ‖π ((ad L ℚ_[l] y + F) *ᵥ w - b)‖ ≤ ‖w409701‖ * δ :=
      (w409701.le_opNorm _).trans (mul_le_mul_of_nonneg_left w271599 (norm_nonneg _))
    have w570428 : ‖π (F *ᵥ w)‖ ≤ ‖w409701‖ * ‖F‖ :=
      (w409701.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((w945329 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (w116281 s s.2))) (norm_nonneg _))
    calc _ ≤ ‖w409701‖ * δ + ‖w409701‖ * ‖F‖ := (norm_sub_le _ _).trans (add_le_add n1 w570428)
      _ ≤ ‖w409701‖ * max δ ‖F‖ + ‖w409701‖ * max δ ‖F‖ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = 2 * ‖w409701‖ * max δ ‖F‖ := by ring
  have h1 := hK0.le_mul_dist ⟨y, hy⟩ 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  calc ‖y‖ = ‖(⟨y, hy⟩ : C)‖ := rfl
    _ ≤ K0 * ‖Φ ⟨y, hy⟩‖ := h1
    _ ≤ K0 * (2 * ‖w409701‖ * max δ ‖F‖) := by gcongr
    _ ≤ (K0 * (2 * ‖w409701‖) + 1) * max δ ‖F‖ := by nlinarith

end w358164

section w646388
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open w581521.E.w590302

theorem w103792 (a : ℕ) : ‖((a : ℕ) : ℚ_[l])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := l) (a : ℤ)
  rwa [Int.cast_natCast] at this

theorem w524363 {m : ℕ} {a b : Fin (l ^ m)} (h : a ≠ b) :
    w383115 l ^ m < ‖(((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l]))‖ := by
  by_contra hc
  push_neg at hc
  have e : (((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l])) = ((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) : ℤ) : ℚ_[l]) := by push_cast; ring
  rw [e, ← w427738] at hc
  have hd := (Padic.norm_int_le_pow_iff_dvd _ _).1 hc
  have hlt : |(((b : ℕ) : ℤ) - ((a : ℕ) : ℤ))| < ((l : ℤ) ^ m) := by
    have ha : ((a : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast a.isLt
    have hb : ((b : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast b.isLt
    rw [← Nat.cast_pow, abs_lt]
    generalize ((l ^ m : ℕ) : ℤ) = Q at *
    constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd hd hlt
  exact h (Fin.ext (by omega))

theorem w665189 (L : w148367 n) (𝔥 : w579530 n ℚ_[l]) (C : Submodule ℚ_[l] (w295602 n ℚ_[l])) (hC : C ⊓ w831843 L 𝔥 = ⊥)
    {r : ℝ} (w575353 : 0 < r) : ∃ c : ℕ, ∀ m, ∃ s : Finset (w427199 n ℚ_[l]),
      l ^ (m * Module.finrank ℚ_[l] C) ≤ c * s.card ∧
        ∀ g ∈ s, w490593 L g ∧ w625294 r g 1 ∧ ∀ g' ∈ s, v139598 𝔥 m (g⁻¹ * g') → g = g' := by
  classical
  obtain ⟨S, N, K, K0, w681938, w116281, hsep⟩ := w689117 L 𝔥 C hC
  set d := Module.finrank ℚ_[l] C
  let w932599 := Module.finBasis ℚ_[l] C
  let β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] w295602 n ℚ_[l] := C.subtype ∘ₗ w932599.equivFun.symm.toLinearMap
  have w137643 : ∀ t, β t ∈ C := fun t => (w932599.equivFun.symm t).2
  have βi : LinearMap.ker β = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact C.injective_subtype.comp w932599.equivFun.symm.injective
  obtain ⟨w702044, w323353, w594884⟩ := β.exists_antilipschitzWith βi
  set B := ∑ i, ‖(w932599 i : w295602 n ℚ_[l])‖
  have w858269 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have w468415 : ∀ t : Fin d → ℚ_[l], ‖t‖ ≤ 1 → ‖β t‖ ≤ B := fun t ht => by
    have e : β t = ∑ i, t i • (w932599 i : w295602 n ℚ_[l]) := by
      show ((w932599.equivFun.symm t : C) : w295602 n ℚ_[l]) = _
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      try rfl
    rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg w858269 fun i _ => ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm t i).trans ht)).trans
      (Finset.single_le_sum (f := fun j => ‖(w932599 j : w295602 n ℚ_[l])‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i))
  have w468430 : 0 < w383115 l ^ 2 := pow_pos w894172 2
  set μ := min (w383115 l ^ 2) (min r (w383115 l ^ 2 / K))
  have w310890 : 0 < μ := lt_min w468430 (lt_min w575353 (div_pos w468430 K0))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos w310890 (by linarith : (0 : ℝ) < B + 1)) (w067533 (l := l))
  set R := w383115 l ^ k * B
  have hR : R < μ := by
    have w794211 : 0 ≤ w383115 l ^ k := pow_nonneg w894172.le k
    calc R ≤ w383115 l ^ k * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) w794211
      _ < μ / (B + 1) * (B + 1) := mul_lt_mul_of_pos_right hk (by linarith)
      _ = μ := div_mul_cancel₀ _ (by linarith)
  have w588463 : R ≤ w383115 l ^ 2 := (hR.trans_le (min_le_left _ _)).le
  have w678882 : R < r := hR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  set q := (w383115 l)⁻¹ ^ 2 * R with w146431
  have w355143 : K * q < 1 := by
    have h1 : R < w383115 l ^ 2 / K := hR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ K0] at h1
    calc K * q = (R * K) * (w383115 l ^ 2)⁻¹ := by rw [w146431, inv_pow]; ring
      _ < w383115 l ^ 2 * (w383115 l ^ 2)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ w468430.ne'
  have w505370 : (0 : ℝ) < w702044 := NNReal.coe_pos.2 w323353
  obtain ⟨M0, w646646⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < K * w702044 + 1)) (w067533 (l := l))
  have hM : w383115 l ^ M0 * (K * w702044) ≤ 1 := by
    have p0 : 0 ≤ w383115 l ^ M0 := pow_nonneg w894172.le M0
    calc w383115 l ^ M0 * (K * w702044) ≤ w383115 l ^ M0 * (K * w702044 + 1) := by gcongr; linarith
      _ ≤ (K * w702044 + 1)⁻¹ * (K * w702044 + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨l ^ ((k + M0) * d), fun m => ?_⟩
  set m' := m - (k + M0) with hm'
  let w514042 : (Fin d → Fin (l ^ m')) → Fin d → ℚ_[l] := fun t i => ((t i : ℕ) : ℚ_[l])
  have w884772 : ∀ t, ‖w514042 t‖ ≤ 1 := fun t => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => w103792 _
  let X : (Fin d → Fin (l ^ m')) → w427199 n ℚ_[l] := fun t => ((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (w514042 t))
  have hX : ∀ t, ‖X t‖ ≤ R := fun t => by
    show ‖((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (w514042 t))‖ ≤ R
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((w799097 L _).trans (w468415 _ (w884772 t))) (pow_nonneg (norm_nonneg _) k)
  let g : (Fin d → Fin (l ^ m')) → w427199 n ℚ_[l] := fun t => w238219 (X t)
  have w320304 : ∀ t, w490593 L (g t) ∧ (g t)⁻¹ = w238219 (-X t) := fun t => w262883 L ((hX t).trans w588463) (fun x => w736891 L _ _ x)
  have core : ∀ t t', t ≠ t' → ¬ v139598 𝔥 m ((g t)⁻¹ * g t') := by
    intro t t' w654578 hP
    set y := (l : ℚ_[l]) ^ k • (β (w514042 t') - β (w514042 t)) with w590547
    have w436532 : y ∈ C := C.smul_mem _ (C.sub_mem (w137643 _) (w137643 _))
    have w445233 : ad L ℚ_[l] y = X t' - X t := by
      rw [w590547, w581521.L.w758509, w581521.L.w550753, smul_sub]
    set F := (g t)⁻¹ * g t' - 1 - ad L ℚ_[l] y with w995398
    have hF : ‖F‖ ≤ q * ‖y‖ := by
      have hb := w508480 w588463 (hX t) (hX t')
      rw [← w445233] at hb
      calc ‖F‖ = ‖w238219 (-X t) * w238219 (X t') - 1 - ad L ℚ_[l] y‖ := by rw [w995398, (w320304 t).2]
        _ ≤ q * ‖ad L ℚ_[l] y‖ := hb
        _ ≤ q * ‖y‖ := by gcongr; exact w799097 L y
    have hy := hsep y w436532 F (w383115 l ^ m) (by positivity) fun s hs => by
      obtain ⟨b, hb, w271599⟩ := hP ((l : ℚ_[l]) ^ N • s) (𝔥.smul_mem _ (w681938 s hs)) (w116281 s hs)
      refine ⟨b - (l : ℚ_[l]) ^ N • s, 𝔥.sub_mem hb (𝔥.smul_mem _ (w681938 s hs)), ?_⟩
      rw [w427738] at w271599
      have e : (ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - (b - (l : ℚ_[l]) ^ N • s) =
          ((g t)⁻¹ * g t') *ᵥ ((l : ℚ_[l]) ^ N • s) - b := by
        rw [w995398, add_sub_cancel, sub_mulVec, one_mulVec]
        abel
      rwa [e]
    have up : ‖y‖ ≤ K * w383115 l ^ m := by
      rcases le_total (w383115 l ^ m) ‖F‖ with h | h
      · rw [max_eq_right h] at hy
        have h2 : ‖y‖ ≤ K * (q * ‖y‖) := hy.trans (mul_le_mul_of_nonneg_left hF K0.le)
        have h3 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
        exact h3.trans (by positivity)
      · rwa [max_eq_left h] at hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 w654578
    have m1 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · exfalso
        have e1 : l ^ m' = 1 := by rw [h0, pow_zero]
        have a1 : (t i).val < 1 := lt_of_lt_of_eq (t i).isLt e1
        have a2 : (t' i).val < 1 := lt_of_lt_of_eq (t' i).isLt e1
        exact hi (Fin.ext (by omega))
      · exact h0
    have mm : m = m' + k + M0 := by omega
    have w278090 := w524363 hi
    have d1 : w383115 l ^ m' < ‖w514042 t' - w514042 t‖ := w278090.trans_le (norm_le_pi_norm (w514042 t' - w514042 t) i)
    have d2 : ‖w514042 t' - w514042 t‖ ≤ w702044 * ‖β (w514042 t') - β (w514042 t)‖ := by
      have := w594884.le_mul_dist (w514042 t') (w514042 t)
      rwa [dist_eq_norm, dist_eq_norm] at this
    have ny : ‖y‖ = w383115 l ^ k * ‖β (w514042 t') - β (w514042 t)‖ := by
      rw [w590547, norm_smul, norm_pow]
    have low : K * w383115 l ^ m < ‖y‖ := by
      rw [ny, mm, pow_add, pow_add]
      have w794211 : 0 < w383115 l ^ k := pow_pos w894172 k
      have h5 : w383115 l ^ m' < w702044 * ‖β (w514042 t') - β (w514042 t)‖ := d1.trans_le d2
      calc K * (w383115 l ^ m' * w383115 l ^ k * w383115 l ^ M0)
          = w383115 l ^ k * w383115 l ^ m' * (w383115 l ^ M0 * K) := by ring
        _ ≤ w383115 l ^ k * w383115 l ^ m' * (1 / w702044) := by
          gcongr
          rw [le_div_iff₀ w505370]
          linarith [hM]
        _ < w383115 l ^ k * (w702044 * ‖β (w514042 t') - β (w514042 t)‖) * (1 / w702044) := by gcongr
        _ = w383115 l ^ k * ‖β (w514042 t') - β (w514042 t)‖ := by field_simp
    linarith
  have ginj : Function.Injective g := fun t t' e => by
    by_contra h
    apply core t t' h
    rw [← e, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (w320304 t).1.1.1)]
    exact w419766 𝔥 m
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
    have hm : m ≤ (k + M0) + m' := by omega
    calc l ^ (m * d) ≤ l ^ (((k + M0) + m') * d) :=
          Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_right d hm)
      _ = l ^ ((k + M0) * d) * l ^ (m' * d) := by rw [add_mul, pow_add]
  · intro w586492 hg0
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg0
    refine ⟨(w320304 t).1, (w015743 w575353).1 ((w681688 ((hX t).trans w588463)).trans_lt ((hX t).trans_lt w678882)), ?_⟩
    intro g1 hg1 hP
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hg1
    by_contra h
    exact core t t' (fun e => h (congrArg g e)) hP

end w646388

def w744272 : Prop := ∀ n (L : w148367 n) (l : ℕ) [Fact l.Prime] (𝔥 : w579530 n ℚ_[l]) (T : w427199 n ℚ_[l]), (w715738 L).Nonempty →
  w581521.Lie.v298013 L T → IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ w831843 L 𝔥) → ∃ c : ℕ, ∀ m,
    ∃ s : Finset (w427199 n ℚ_[l]), s.card ≤ c * l ^ (m * (Module.finrank ℚ_[l] (w295602 n ℚ_[l] ⧸ w831843 L 𝔥) - 1)) ∧
      ∀ g, w490593 L g → g * T = T * g → ∃ g' ∈ s, w490593 L g' ∧ v139598 𝔥 m (g'⁻¹ * g)

theorem w879594 (h2 : w744272) : w008321 := by
  intro n L l _ 𝔥 T hp hT hfo hh ha r hr
  obtain ⟨c2, w009678⟩ := h2 n L l 𝔥 T hp hT hfo hh ha
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (w831843 L 𝔥)
  have w849597 : Module.finrank ℚ_[l] C = Module.finrank ℚ_[l] (w295602 n ℚ_[l] ⧸ w831843 L 𝔥) :=
    (Submodule.quotientEquivOfIsCompl _ _ hC).finrank_eq.symm
  have Cb : C ≠ ⊥ := fun h0 => by
    obtain ⟨a, ha⟩ := ha
    have e : w831843 L 𝔥 = ⊤ := by simpa [h0] using hC.sup_eq_top
    exact ha (e ▸ Submodule.mem_top)
  have pos : 0 < Module.finrank ℚ_[l] C := Nat.pos_of_ne_zero fun h => Cb (Submodule.finrank_eq_zero.1 h)
  obtain ⟨c1, hc1⟩ := w665189 L 𝔥 C (by rw [inf_comm]; exact hC.inf_eq_bot) hr
  refine ⟨Module.finrank ℚ_[l] C - 1, max c1 c2, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ := hc1 m
    refine ⟨s, ?_, hs'⟩
    rw [Nat.sub_add_cancel pos]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · obtain ⟨s, hs, hs'⟩ := w009678 m
    refine ⟨s, ?_, hs'⟩
    rw [w849597]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

section w879414
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem w470517 (L : w148367 n) {T : w427199 n ℚ_[l]} (hT : w581521.Lie.v298013 L T) {𝔥 : w579530 n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) : ∀ x ∈ w831843 L 𝔥, T *ᵥ x ∈ w831843 L 𝔥 := by
  intro x hx
  simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hx ⊢
  intro b hb
  rw [← hh] at hb
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hb
  rw [Matrix.mulVecLin_apply]
  have e : ad L ℚ_[l] (T *ᵥ y) *ᵥ (T *ᵥ x) = T *ᵥ (ad L ℚ_[l] y *ᵥ x) := by
    rw [mulVec_mulVec, ← hT.2 y, ← mulVec_mulVec]
  rw [e]
  have h1 := Submodule.mem_map_of_mem (f := T.mulVecLin) (hx y hy)
  rw [hh, Matrix.mulVecLin_apply] at h1
  exact h1

theorem w114180 (L : w148367 n) {T : w427199 n ℚ_[l]} (hT : w581521.Lie.v298013 L T) {𝔥 : w579530 n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) (ha : ∃ a, T *ᵥ a - a ∉ w831843 L 𝔥) :
    Module.finrank ℚ_[l] (LinearMap.ker (T.mulVecLin - LinearMap.id)) -
        Module.finrank ℚ_[l] ↥(LinearMap.ker (T.mulVecLin - LinearMap.id) ⊓ w831843 L 𝔥) ≤
      Module.finrank ℚ_[l] (w295602 n ℚ_[l] ⧸ w831843 L 𝔥) - 1 := by
  set F := LinearMap.ker (T.mulVecLin - LinearMap.id)
  set 𝔫 := w831843 L 𝔥
  have hlt : F ⊔ 𝔫 < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    obtain ⟨a, ha⟩ := ha
    have hm : a ∈ F ⊔ 𝔫 := htop ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hm
    apply ha
    have hu' : T *ᵥ u = u := by
      have := LinearMap.mem_ker.1 hu
      rw [LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero] at this
      exact this
    rw [mulVec_add, hu', add_sub_add_left_eq_sub]
    exact 𝔫.sub_mem (w470517 L hT hh w hw) hw
  have h1 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) + Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) =
      Module.finrank ℚ_[l] F + Module.finrank ℚ_[l] 𝔫 := Submodule.finrank_sup_add_finrank_inf_eq F 𝔫
  have h2 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) < Module.finrank ℚ_[l] (w295602 n ℚ_[l]) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_top] at this
  have h3 : Module.finrank ℚ_[l] (w295602 n ℚ_[l] ⧸ 𝔫) + Module.finrank ℚ_[l] 𝔫 = Module.finrank ℚ_[l] (w295602 n ℚ_[l]) :=
    Submodule.finrank_quotient_add_finrank 𝔫
  show Module.finrank ℚ_[l] F - Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) ≤ Module.finrank ℚ_[l] (w295602 n ℚ_[l] ⧸ 𝔫) - 1
  omega

end w879414

end w581521.w209888
