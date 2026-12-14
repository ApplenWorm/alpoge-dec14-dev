import Mathlib
import P.M16618
set_option autoImplicit false

noncomputable section
namespace w230523
open Matrix Complex

section Basic
variable {ι : Type}

private lemma w232222 (s t : ℝ) : w221971 (s + t) = w221971 s * w221971 t := by
  unfold w221971; rw [← Complex.exp_add]; push_cast; ring_nf

private lemma w682405 (t : ℝ) : ‖w221971 t‖ = 1 := by
  unfold w221971
  rw [Complex.norm_exp]
  simp

private lemma w150442 (z : ℤ) : w221971 z = 1 := by
  unfold w221971
  have : (2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma w002742 (z : ℤ) (t : ℝ) : w221971 (z * t) = w221971 t ^ z := by
  unfold w221971
  rw [← Complex.exp_int_mul]; push_cast; ring_nf

private lemma w593177 [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : v407895 E (x + y) z = v407895 E x z + v407895 E y z := by
  simp [v407895, add_dotProduct]

private lemma w894169 [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : v407895 E x (y + z) = v407895 E x y + v407895 E x z := by
  simp [v407895, mulVec_add, dotProduct_add]

private lemma w416610 [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    v407895 E (v099498 M x) (v099498 N y) = ((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / (M * N) := by
  simp only [v407895, v099498, dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma w989142 (N : ℕ) (x y : ι → ℤ) : v099498 N (x + y) = v099498 N x + v099498 N y := by
  ext i; simp [v099498, add_div]

private lemma w818924 {N n : ℕ} (hn : N = 2 * n) (hN : 0 < N) (x : ι → ℤ) :
    v099498 N ((n : ℤ) • x) = v099498 2 x := by
  have w143865 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  ext i; simp only [v099498, Pi.smul_apply, smul_eq_mul, hn]; push_cast
  field_simp

private lemma w765090 [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : w385834 E J θ) (p : ι → ℝ) (d : ι → ℤ) : ‖θ (p + w011396 d)‖ = ‖θ p‖ := by
  have h2 : ‖w221971 (v407895 E (w011396 d) p / 2) * θ (p + w011396 d)‖ = ‖θ p‖ := by
    have e : w221971 (v407895 E (w011396 d) p / 2) * θ (p + w011396 d) = w062698 E (w011396 d) θ p := rfl
    rcases hθ.w443008 d with h' | h' <;> simp [e, h']
  rwa [norm_mul, w682405, one_mul] at h2

private lemma w628641 [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : w385834 E J θ) (a a' : ι → ℤ) (h : ∀ i, (a i : ZMod 2) = a' i) :
    ‖θ (v099498 2 a)‖ = ‖θ (v099498 2 a')‖ := by
  have hd : ∀ i, ∃ d : ℤ, a i = a' i + 2 * d := by
    intro i
    obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a' i) (a i) 2).1 (h i).symm
    exact ⟨d, by push_cast at hd; linarith⟩
  choose d hd using hd
  have : v099498 2 a = v099498 2 a' + w011396 d := by
    ext i; simp only [v099498, w011396, Pi.add_apply, hd i]; push_cast; ring
  rw [this, w765090 hθ]

private lemma w217670 (K : IntermediateField ℚ ℂ) {N : ℕ} (hK : w221971 (1 / (2 * N ^ 2)) ∈ K) (hN : 0 < N)
    (z : ℤ) (q : ℕ) (hq : q ∣ 2 * N ^ 2) : w221971 (z / q) ∈ K := by
  obtain ⟨r, hr⟩ := hq
  have w190203 : (q : ℝ) ≠ 0 := by
    rintro h0; simp at h0; subst h0; simp at hr; omega
  have : (z : ℝ) / q = ((z * r : ℤ) : ℝ) * (1 / (2 * N ^ 2)) := by
    have hr' : (2 * (N : ℝ) ^ 2) = q * r := by exact_mod_cast hr
    rw [hr']; push_cast
    have hr0 : (r : ℝ) ≠ 0 := by
      rintro h0; rw [h0, mul_zero] at hr'; have : (0 : ℝ) < 2 * N ^ 2 := by positivity
      linarith
    field_simp
  rw [this, w002742]
  exact zpow_mem hK _

private lemma w391025 (K : IntermediateField ℚ ℂ) (τ : K ≃ₐ[ℚ] K) (x : K) (q : ℕ) (hq : 0 < q)
    (z : ℤ) (hx : (x : ℂ) = w221971 (z / q)) : ‖(τ x : ℂ)‖ = 1 := by
  have h1 : x ^ q = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, hx, IntermediateField.coe_one, ← zpow_natCast, ← w002742]
    have w190203 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have : ((q : ℤ) : ℝ) * ((z : ℝ) / q) = ((z : ℤ) : ℝ) := by push_cast; field_simp
    rw [this, w150442]
  have h2 : (τ x) ^ q = 1 := by rw [← map_pow, h1, map_one]
  apply Complex.norm_eq_one_of_pow_eq_one (n := q) _ hq.ne'
  rw [← IntermediateField.coe_pow, h2, IntermediateField.coe_one]

private lemma w266865 {d M : ℤ} {q : ℕ} (h : IsCoprime d M) (hq : (q : ℤ) ∣ M) :
    IsUnit (d : ZMod q) := by
  obtain ⟨x, y, hxy⟩ := h
  have h' := congrArg (Int.cast : ℤ → ZMod q) hxy
  push_cast at h'
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd M q).2 hq, mul_zero, add_zero] at h'
  exact ⟨⟨_, _, by rw [mul_comm]; exact h', h'⟩, rfl⟩

private lemma w565318 [Fintype ι] (q : ℕ) (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    (fun i => (((u *ᵥ x) i : ℤ) : ZMod q)) = u.map (Int.cast : ℤ → ZMod q) *ᵥ fun i => (x i : ZMod q) := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom (ZMod q)) u x i

private lemma w748203 (q : ℕ) [NeZero q] (x : ι → ZMod q) :
    (fun i => (((x i).val : ℤ) : ZMod q)) = x := by
  funext i; simp

private lemma v652981 [Fintype ι] [DecidableEq ι] {q : ℕ} (U : Matrix ι ι (ZMod q))
    (hU : IsUnit U.det) : Function.Injective (U *ᵥ ·) := by
  intro x y hxy
  have := congrArg (U⁻¹ *ᵥ ·) hxy
  simpa [mulVec_mulVec, nonsing_inv_mul U hU] using this

private lemma w998864 [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {N n : ℕ}
    (hn : N = 2 * n) (hN : 0 < N) {σ' : ℂ ≃+* ℂ} {u : Matrix ι ι ℤ} {κ : ℂ} {e : ι → ℤ}
    (hc : ∀ a, σ' (θ (v099498 N a)) = κ * w062698 E (v099498 2 e) θ (v099498 N (u *ᵥ a))) (a : ι → ℤ) :
    σ' (θ (v099498 2 a)) = κ * w221971 (v407895 E (v099498 2 e) (v099498 2 (u *ᵥ a)) / 2) * θ (v099498 2 (u *ᵥ a + e)) := by
  have h := hc ((n : ℤ) • a)
  rw [w818924 hn hN, mulVec_smul, w818924 hn hN] at h
  rw [h, w062698, w989142]; ring

private lemma w062762 [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : w385834 E J θ) (w713276 : ∃ a, θ (v099498 2 a) ≠ 0) {u : Matrix ι ι ℤ} {M : ℤ}
    (hcop : IsCoprime u.det M) (hM : (2 : ℤ) ∣ M) {κ : ℂ} {e : ι → ℤ}
    (hr : ∀ a, ‖θ (v099498 2 a)‖ = ‖κ‖ * ‖θ (v099498 2 (u *ᵥ a + e))‖) : ‖κ‖ = 1 := by
  set U := u.map (Int.cast : ℤ → ZMod 2)
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod 2)) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom (ZMod 2)).mapMatrix u).det from rfl, ← this]
    exact w266865 hcop (by exact_mod_cast hM)
  set g : (ι → ZMod 2) → ℝ := fun x => ‖θ (v099498 2 fun i => ((x i).val : ℤ))‖
  have hg : ∀ a : ι → ℤ, g (fun i => (a i : ZMod 2)) = ‖θ (v099498 2 a)‖ := fun a =>
    w628641 hθ _ _ fun i => by simp
  set f : (ι → ZMod 2) → (ι → ZMod 2) := fun x => U *ᵥ x + fun i => (e i : ZMod 2)
  have hf : Function.Bijective f := by
    refine Finite.injective_iff_bijective.1 fun x y hxy => v652981 U hU ?_
    simpa [f] using hxy
  have w424931 : ∀ x, g x = ‖κ‖ * g (f x) := by
    intro x
    have := hr fun i => ((x i).val : ℤ)
    rw [← hg (u *ᵥ _ + e)] at this
    convert this using 3
    funext i
    simp only [f, Pi.add_apply, Int.cast_add]
    rw [congrFun (w565318 2 u _) i, w748203]
  have hsum : ∑ x, g x = ‖κ‖ * ∑ x, g x := by
    conv_lhs => rw [Finset.sum_congr rfl fun x _ => w424931 x]
    rw [← Finset.mul_sum, hf.sum_comp g]
  have hpos : 0 < ∑ x, g x := by
    obtain ⟨a, ha⟩ := w713276
    refine Finset.sum_pos' (fun x _ => norm_nonneg _) ⟨fun i => (a i : ZMod 2), Finset.mem_univ _, ?_⟩
    rw [hg a]; exact norm_pos_iff.2 ha
  have : (‖κ‖ - 1) * ∑ x, g x = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

private lemma w489136 [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    w221971 (v407895 E (v099498 M x) (v099498 N y) / 2) = w221971 (((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / ((2 * M * N : ℕ) : ℝ)) := by
  rw [w416610]; push_cast; ring_nf

private lemma w116095 {G : Type*} [Group G] [Finite G] (S : Submonoid G) {x : G}
    (hx : x ∈ S) : x⁻¹ ∈ S := by
  have h1 := orderOf_pos x
  have : x⁻¹ = x ^ (orderOf x - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel h1, pow_orderOf_eq_one]
  rw [this]; exact S.pow_mem hx _

end Basic

section Group
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ)
  (k K : IntermediateField ℚ ℂ) (N m : ℕ) (L : AddSubgroup (ι → ℤ)) (hΦ : ∀ a b, w389865 E θ N a b ∈ K)

private def w847327 (σ : K ≃ₐ[ℚ] K) : Prop := ∀ x : K, (x : ℂ) ∈ k → σ x = x

private def w767388 (γ : (K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) : Prop :=
  w847327 k K γ.1 ∧ (∀ a ∈ L, ∃ a' ∈ L, γ.2 (v040221 N (m • a)) = v040221 N (m • a')) ∧
  ∀ a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : K), (∀ τ, w847327 k K τ → ‖(τ c : ℂ)‖ = 1) ∧
    ∀ b, γ.1 ⟨_, hΦ a b⟩ = c * ⟨_, hΦ a' (γ.2 b)⟩

private def w236935 :
    Submonoid ((K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) where
  carrier := {γ | w767388 E θ k K N m L hΦ γ}
  one_mem' := by
    refine ⟨fun x _ => rfl, fun a ha => ⟨a, ha, rfl⟩, fun a => ⟨a, 1, fun τ _ => by simp, fun b => ?_⟩⟩
    simp
  mul_mem' := by
    rintro ⟨σ₁, v₁⟩ ⟨σ₂, v₂⟩ ⟨hf₁, hL₁, hT₁⟩ ⟨hf₂, hL₂, hT₂⟩
    refine ⟨fun x hx => ?_, fun a ha => ?_, fun a => ?_⟩
    · simp only [Prod.fst_mul, AlgEquiv.mul_apply]
      rw [hf₂ x hx, hf₁ x hx]
    · obtain ⟨a₂, ha₂, e₂⟩ := hL₂ a ha
      obtain ⟨a₁, ha₁, e₁⟩ := hL₁ a₂ ha₂
      exact ⟨a₁, ha₁, by simp only [Prod.snd_mul, LinearEquiv.mul_apply]; rw [e₂, e₁]⟩
    · obtain ⟨a₂, c₂, hc₂, e₂⟩ := hT₂ a
      obtain ⟨a₁, c₁, hc₁, e₁⟩ := hT₁ a₂
      refine ⟨a₁, σ₁ c₂ * c₁, fun τ hτ => ?_, fun b => ?_⟩
      · have w850144 : w847327 k K (τ * σ₁) := fun x hx => by
          rw [AlgEquiv.mul_apply, hf₁ x hx, hτ x hx]
        rw [map_mul, IntermediateField.coe_mul, norm_mul, ← AlgEquiv.mul_apply, hc₂ _ w850144, hc₁ _ hτ,
          one_mul]
      · simp only [Prod.fst_mul, Prod.snd_mul, AlgEquiv.mul_apply, LinearEquiv.mul_apply]
        rw [e₂, map_mul, e₁, mul_assoc]

omit [DecidableEq ι] in
private lemma w356575 (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    v040221 N (u *ᵥ x) = u.map (Int.cast : ℤ → ZMod (2 * N ^ 2)) *ᵥ v040221 N x :=
  w565318 _ u x

private lemma w284972 (h0 : v458626) (w536068 : w817818) {J : Matrix ι ι ℝ} {η : ℝ} (hθ : w385834 E J θ)
    (hD : v441415 k θ η) (hN : 0 < N) (w000881 : Even N) (w966832 : k ≤ K) (hK : w221971 (1 / (2 * N ^ 2)) ∈ K)
    (hlift : ∀ σ : K ≃ₐ[ℚ] K, ∃ σ' : ℂ ≃+* ℂ, ∀ x : K, σ' x = σ x)
    (w779677 : v419327 E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L)) (σ : K ≃ₐ[ℚ] K) (hσ : w847327 k K σ) :
    ∃ v, w767388 E θ k K N m L hΦ (σ, v) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 2 * n := by obtain ⟨n, hn⟩ := w000881; exact ⟨n, by omega⟩
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨σ', hσ'⟩ := hlift σ
  have w825788 : ∀ x ∈ k, σ' x = x := fun x hx => by
    rw [hσ' ⟨x, w966832 hx⟩, hσ ⟨x, w966832 hx⟩ hx]
  obtain ⟨u, hcomp, w625572⟩ := w779677 σ' w825788 N hN
  have hcop := (h0 ι E θ σ' u N hN).2 hθ.w455305.w317477 hcomp
  obtain ⟨⟨κ, e, hc1⟩, w009678⟩ := hcomp
  set U : Matrix ι ι (ZMod (2 * N ^ 2)) := u.map Int.cast
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod (2 * N ^ 2))) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom _).mapMatrix u).det from rfl, ← this]
    exact w266865 hcop (by push_cast; exact dvd_refl _)
  let v : (ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)) := AddEquiv.toIntLinearEquiv
    { toFun := (U *ᵥ ·), invFun := (U⁻¹ *ᵥ ·),
      left_inv := fun x => by simp [mulVec_mulVec, nonsing_inv_mul U hU],
      right_inv := fun x => by simp [mulVec_mulVec, mul_nonsing_inv U hU],
      map_add' := mulVec_add U }
  have w573381 : ∀ b, v b = U *ᵥ b := fun _ => rfl
  have hh : ∀ a, θ (v099498 2 a) = κ * w221971 (v407895 E (v099498 2 e) (v099498 2 (u *ᵥ a)) / 2) * θ (v099498 2 (u *ᵥ a + e)) :=
    fun a => by rw [← w998864 hn hN hc1, w825788 _ (hD.mem a)]
  have hκ : ‖κ‖ = 1 := by
    refine w062762 hθ hD.ne hcop (M := 2 * (N : ℤ) ^ 2) (e := e) ⟨_, rfl⟩ fun a => ?_
    conv_lhs => rw [hh a]
    rw [norm_mul, norm_mul, w682405, mul_one]
  have w376869 : 2 * 2 * 2 ∣ 2 * N ^ 2 := ⟨n ^ 2, by rw [hn]; ring⟩
  have h4 : 2 * 2 * N ∣ 2 * N ^ 2 := ⟨n, by rw [hn]; ring⟩
  obtain ⟨a₀, ha₀⟩ := hD.ne
  obtain ⟨w183258, w041834⟩ : ∃ z, w221971 (v407895 E (v099498 2 e) (v099498 2 (u *ᵥ a₀)) / 2) = z := ⟨_, rfl⟩
  have hh₀ := hh a₀
  rw [w041834] at hh₀
  have w990027 : w183258 = w221971 (((e ⬝ᵥ E *ᵥ (u *ᵥ a₀) : ℤ) : ℝ) / ((2 * 2 * 2 : ℕ) : ℝ)) := by
    rw [← w041834, w489136]
  have w856923 : w183258 ∈ K := by rw [w990027]; exact w217670 K hK hN _ _ w376869
  have w713276 : w183258 * θ (v099498 2 (u *ᵥ a₀ + e)) ≠ 0 := by
    intro w918091; apply ha₀; rw [hh₀, mul_assoc, w918091, mul_zero]
  have w429160 : κ ∈ K := by
    have : κ = θ (v099498 2 a₀) * (w183258 * θ (v099498 2 (u *ᵥ a₀ + e)))⁻¹ := by
      rw [hh₀, mul_assoc κ, mul_inv_cancel_right₀ w713276]
    rw [this]
    exact mul_mem (w966832 (hD.mem a₀)) (inv_mem (mul_mem w856923 (w966832 (hD.mem _))))
  have w525561 : ∀ τ : K ≃ₐ[ℚ] K, w847327 k K τ → ‖(τ ⟨κ, w429160⟩ : ℂ)‖ = 1 := by
    intro τ hτ
    have hrel : (⟨θ (v099498 2 a₀), w966832 (hD.mem a₀)⟩ : K) =
        ⟨κ, w429160⟩ * (⟨w183258, w856923⟩ * ⟨θ (v099498 2 (u *ᵥ a₀ + e)), w966832 (hD.mem _)⟩) :=
      Subtype.ext (by simp only [IntermediateField.coe_mul]; rw [hh₀, mul_assoc])
    have := congrArg (fun x => ‖((τ x : K) : ℂ)‖) hrel
    simp only [map_mul, IntermediateField.coe_mul, norm_mul] at this
    rw [hτ ⟨θ (v099498 2 a₀), _⟩ (hD.mem a₀), hτ ⟨θ (v099498 2 (u *ᵥ a₀ + e)), _⟩ (hD.mem _),
      w391025 K τ ⟨w183258, w856923⟩ 8 (by norm_num) _ w990027] at this
    have h1 : ‖θ (v099498 2 a₀)‖ = ‖θ (v099498 2 (u *ᵥ a₀ + e))‖ := by
      conv_lhs => rw [hh a₀]
      rw [norm_mul, norm_mul, w682405, hκ]; ring
    have h2 : ‖θ (v099498 2 (u *ᵥ a₀ + e))‖ ≠ 0 := by rw [← h1]; exact norm_ne_zero_iff.2 ha₀
    have h3 : (‖((τ ⟨κ, w429160⟩ : K) : ℂ)‖ - 1) * ‖θ (v099498 2 (u *ᵥ a₀ + e))‖ = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h h2
  refine ⟨v, hσ, fun a ha => ⟨u *ᵥ a, w625572 a ha, ?_⟩, fun a => ?_⟩
  · rw [w573381, ← w356575, mulVec_smul]
  obtain ⟨x, hx⟩ : ∃ x : ι → ℤ, x = fun i => ((a i).val : ℤ) := ⟨_, rfl⟩
  have w518035 : w221971 (v407895 E (v099498 2 e) (v099498 N (u *ᵥ x)) / 2) =
      w221971 (((e ⬝ᵥ E *ᵥ (u *ᵥ x) : ℤ) : ℝ) / ((2 * 2 * N : ℕ) : ℝ)) := w489136 _ _ _ _ _
  have w036584 : w221971 (v407895 E (v099498 2 e) (v099498 N (u *ᵥ x)) / 2) ∈ K := by
    rw [w518035]; exact w217670 K hK hN _ _ h4
  refine ⟨v040221 N (u *ᵥ x + (n : ℤ) • e), ⟨κ, w429160⟩ * ⟨_, w036584⟩, fun τ hτ => ?_, fun b => ?_⟩
  · rw [map_mul, IntermediateField.coe_mul, norm_mul, w525561 τ hτ,
      w391025 K τ _ (2 * 2 * N) (by positivity) _ w518035, one_mul]
  obtain ⟨y, hy⟩ : ∃ y : ι → ℤ, y = fun i => ((b i).val : ℤ) := ⟨_, rfl⟩
  have hb : v b = v040221 N (u *ᵥ y) := by
    rw [w573381, w356575, hy]; congr 1; exact (w748203 _ b).symm
  apply Subtype.ext
  simp only [IntermediateField.coe_mul]
  rw [← hσ', hb, (w536068 ι E J θ hθ).1 N hN]
  have L1 : σ' (θ (v099498 N y + v099498 N x)) = κ * w062698 E (v099498 2 e) θ (v099498 N (u *ᵥ y) + v099498 N (u *ᵥ x)) := by
    rw [← w989142, hc1, mulVec_add, w989142]
  have w588463 : v099498 N (u *ᵥ x + (n : ℤ) • e) = v099498 N (u *ᵥ x) + v099498 2 e := by rw [w989142, w818924 hn hN]
  have hP : w389865 E θ N a b = w221971 (v407895 E (v099498 N x) (v099498 N y) / 2) * θ (v099498 N y + v099498 N x) := by
    rw [hx, hy]; rfl
  change σ' (w389865 E θ N a b) = _
  rw [hP, map_mul, w009678, L1, w588463]
  simp only [w062698, w593177, w894169, add_div, w232222, add_assoc]
  ring

end Group

theorem w526327 : v458626 → w817818 → w106873 := by
  intro h0 w536068 ι _ _ E J θ k K _ η N m L hΦ hθ hD hN w000881 w966832 hK hlift w779677
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective _ DFunLike.coe_injective
  refine ⟨{ w236935 E θ k K N m L hΦ with inv_mem' := fun hx => w116095 _ hx },
    fun σ hσ => w284972 E θ k K N m L hΦ h0 w536068 hθ hD hN w000881 w966832 hK hlift w779677 σ hσ,
    fun γ hγ => ?_⟩
  obtain ⟨-, hL, hT⟩ := hγ
  refine ⟨hL, fun a => ?_⟩
  obtain ⟨a', c, hc, he⟩ := hT a
  exact ⟨a', c, by simpa using hc 1 fun _ _ => rfl, fun b => by rw [he b]; rfl⟩

end w230523
