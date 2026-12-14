import P.M72390

set_option autoImplicit false
noncomputable section
namespace w810138.w645496.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w713764 (τ : w300491 g) : Submodule ℚ (v460876 g ℚ) where
  carrier := {x | w040329 τ * toR x = toR x * w040329 τ}
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := show _ = _ by rw [w083930, mul_add, add_mul, ha, hb]
  zero_mem' := by simp [toR]
  smul_mem' c x (hx : _ = _) := show _ = _ by rw [w310661, mul_smul_comm, smul_mul_assoc, hx]

theorem v135646 (γ : w467740 g) : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)

theorem w973586 (γ : w467740 g) : v886128 γ⁻¹.1 = (v886128 γ.1)⁻¹ :=
  (inv_eq_left_inv (by rw [← w231131, v135646, w545080])).symm

theorem w460726 {N e : ℕ} {A B : v460876 g ℤ} (h : w217070 (e * N) A B) : w217070 N A B := fun i j =>
  (Int.natCast_dvd_natCast.2 (Dvd.intro_left e rfl)).trans (h i j)

theorem v796793 (h : w035968) {σ} {τ τ' : w300491 g} {u} (m : w180751 σ τ τ' u) {φ : v460876 g ℤ} (hφ : v886128 φ ∈ w713764 τ) :
    ∃ ψ, v886128 ψ ∈ w713764 τ' ∧ ∀ N, 0 < N → w217070 N (u N * φ) (ψ * u N) := by
  obtain ⟨⟨u', -, hu⟩, h2⟩ := h g σ τ τ' u m
  obtain ⟨φ', ⟨D, A, B, hD, e1, e2, c⟩, h3⟩ := h2 _ hφ
  obtain rfl : A = (D : ℤ) • φ := w423111 (by rw [w475960, e1, Int.cast_natCast])
  obtain ⟨ψ, rfl⟩ := (w156057 (N := D) (A := B)).1 (by
    have h1 := w343131.1 (hu D hD)
    have h2 := w343131.1 (c D hD)
    rw [map_mul, map_one] at h1
    rw [map_mul, map_mul, w156057.2 ⟨φ, rfl⟩, mul_zero] at h2
    rw [← mul_one (v040221 D B), ← mul_eq_one_comm.1 h1, ← mul_assoc, ← h2, zero_mul])
  rw [w475960, Int.cast_natCast] at e2
  obtain rfl := smul_right_injective _ (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne') e2
  refine ⟨ψ, h3, fun N hN => w343131.2 ?_⟩
  have hp := Nat.mul_pos hD hN
  rw [map_mul, map_mul, w343131.1 (m.w555095 N _ hp (Dvd.intro_left D rfl)), ← map_mul, ← map_mul]
  refine w343131.1 fun i j => (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hD.ne')).1 ?_
  have := c _ hp i j
  rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this

theorem w305471 (h3 : w556393) (w450000 : w230523.v436134) (𝔫 : Lie g) (t : v460876 g ℤ) : ∃ e : ℕ, 0 < e ∧ ∀ N A, v886128 A ∈ 𝔫 →
    w217070 (e * N) (t * A) (A * t) → ∃ A₀, v886128 A₀ ∈ 𝔫 ∧ A₀ * t = t * A₀ ∧ w217070 N A A₀ := by
  classical
  obtain ⟨S, hS⟩ := ((h3 g).1 𝔫.toSubmodule).2
  choose m B hm hB using v563462 (g := g)
  have w456038 : ∀ A, v886128 A ∈ 𝔫 ↔ ∀ b ∈ S, (B b * A).trace = 0 := fun A => (hS _).trans (forall₂_congr
    fun b _ => by
      rw [← Int.cast_eq_zero (α := ℚ), ← w340817, w231131, hB, smul_mul_assoc, trace_smul,
        smul_eq_zero_iff_right (hm b)])
  have w475049 : ∀ (A : v460876 g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun A i j => by rw [w395971, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (w450000 (w613553 g)).1 (S.image B ∪ Finset.univ.image fun p : w613553 g × w613553 g =>
    single p.2 p.1 1 * t - t * single p.2 p.1 1)
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, w475049] at H
  refine ⟨e, he, fun N A hA c => ?_⟩
  obtain ⟨A₀, ⟨h1, h2⟩, h3⟩ := H N A ⟨fun b hb => (w456038 A).1 hA b hb ▸ dvd_zero _,
    fun p _ => Nat.cast_mul (α := ℤ) e N ▸ c p.1 p.2⟩
  exact ⟨A₀, (w456038 A₀).2 h1, (sub_eq_zero.1 (Matrix.ext fun i j =>
    h2 (Finset.mem_univ (i, j)))).symm, h3⟩

theorem v405800 (h2 : v972529) (h3 : w556393) (h5 : w311857) (w754179 : w814132) (h12 : w997614) (w731638 : w035968) (w391106 : w573373)
    (w450000 : w230523.v436134) (w456038 : v575289) : w074002 := fun g σ τ τ₁ u 𝔫 t X m h dX hw p => by
  obtain ⟨w557982, h', c0, hr, -, -, c1⟩ := (w391106 g σ τ τ u m).2 𝔫 h
  obtain ⟨τ₁', hw', v, m₁, c2⟩ := c1 τ₁ hw
  have w915672 : v743419 v (v512875 𝔫) (v512875 w557982) := fun N hN A hA => by
    obtain ⟨γ, -, e1, e2⟩ := c2 N hN
    obtain ⟨B, hB, w694113⟩ := c0 N hN A hA
    obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
    obtain ⟨𝔩, a3⟩ := a1 w557982
    obtain ⟨-, w560602, -, w531508, -⟩ := (a2 _ _ a3).2.2 τ m.src
    refine ⟨γ.1 * B * γ⁻¹.1, ((w754179 g 𝔩 _).2 (w560602 h')).2.2 w557982 τ h'.1 (by
      rw [← w531508, ← funext ((h2 g).1 γ.1), e1]) (by
        rw [w231131, w231131, w973586]; exact (a3 _).1 hB), w343131.2 ?_⟩
    rw [map_mul, map_mul _ _ (v N), w343131.1 e2, ← map_mul _ _ (γ.1 * u N), mul_assoc _ γ⁻¹.1,
      ← mul_assoc γ⁻¹.1, v135646, one_mul, mul_assoc γ.1, map_mul, map_mul _ γ.1, ← w343131.1 w694113,
      map_mul, mul_assoc]
  obtain ⟨v', -, w573381⟩ := (w731638 g σ τ₁ τ₁' v m₁).1
  obtain ⟨w905775, w383179⟩ := w456038 g v v' 𝔫 w557982 w573381 w915672 hr
  obtain ⟨D, hD⟩ := (h5 g w557982 τ h'.1).2.2.1
  obtain ⟨t', -, w550517⟩ := v796793 w731638 m₁ (p.2 _ p.1 rfl)
  have w674330 : ∀ N, 0 < N → v040221 N (v' N) * v040221 N (v N) = 1 := fun N hN => by
    rw [← map_mul, w343131.1 (w573381 N hN), map_one]
  have w399631 := fun N hN => mul_eq_one_comm.1 (w674330 N hN)
  have w548892 := fun N hN => w343131.1 (w550517 N hN)
  simp only [map_mul] at w548892
  refine ⟨w557982, t', τ₁', v, h', w383179 X D dX hD, hw', m₁, ⟨(w450000 (w613553 g)).2 w557982.toSubmodule t' fun N hN => ?_,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (w120770 (w573381 _ (Nat.succ_pos _))
      (w550517 _ (Nat.succ_pos _)) (w343131.2 ?_)) (Nat.lt_succ_self _))⟩
  · obtain ⟨B, hB, e⟩ := w915672 N hN t p.1
    refine ⟨B, hB, w343131.2 ?_⟩
    rw [w343131, map_mul, map_mul] at e
    linear_combination (norm := noncomm_ring) (e - w548892 N hN) * v040221 N (v' N) -
      (v040221 N t' - v040221 N B) * w399631 N hN
  · obtain ⟨c, A', hc, e1⟩ := v563462 A
    refine ((w713764 τ₁').smul_mem_iff hc).1 (e1 ▸ (w450000 (w613553 g)).2 (w713764 τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := w305471 h3 w450000 𝔫 t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := w905775 _ hp A' (e1 ▸ w557982.toSubmodule.smul_mem _ hA)
    obtain ⟨A₀, n1, w570428, w074350⟩ := H N B hB (by
      have w694113 := congrArg (v040221 (e * N)) (w423111 (A := A' * t') (B := t' * A') (by
        rw [w231131, w231131, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have w630743 := w674330 _ hp
      have w367541 := w399631 _ hp
      have w030712 := w548892 _ hp
      simp only [w343131, map_mul] at e2 w694113 ⊢
      generalize v040221 (e * N) (v _) = a, v040221 (e * N) (v' _) = a', v040221 (e * N) t = s, v040221 (e * N) t' = s',
        v040221 (e * N) B = b, v040221 (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, w630743, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← w030712, ← mul_assoc, w630743, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * w367541 * b' - b' * w367541 * s' - w694113) * a)
    obtain ⟨ψ, w087246, w105579⟩ := v796793 w731638 m₁ (p.2 _ n1 (by rw [← w231131, w570428, w231131]))
    refine ⟨ψ, w087246, w343131.2 ?_⟩
    have f1 := w460726 e2
    have f2 := w460726 (w105579 _ hp)
    have w207706 := w460726 (w573381 _ hp)
    simp only [w343131, map_mul, map_one] at f1 f2 w207706 w074350
    rw [← one_mul (v040221 N A'), ← mul_eq_one_comm.1 w207706, mul_assoc, f1, w074350, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 w207706, mul_one]
  · rw [map_mul, map_mul, ← mul_one (v040221 _ t'), ← w399631 _ (Nat.succ_pos _), ← mul_assoc (v040221 _ t'),
      ← w548892 _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, w674330 _ (Nat.succ_pos _), one_mul]

end w810138.w645496.T
