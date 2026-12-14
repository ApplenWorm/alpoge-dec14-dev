import P.M59189

set_option autoImplicit false
noncomputable section
namespace w810138.w645496.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev v040221 (N : ℕ) : v460876 g ℤ →+* v460876 g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem w343131 {N : ℕ} {A B : v460876 g ℤ} : w217070 N A B ↔ v040221 N A = v040221 N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm

theorem w317189 {D : ℤ} {Z : v460876 g ℤ} (h : ∀ i j, D ∣ Z i j) : ∃ W, Z = D • W := by
  choose y hy using h
  exact ⟨of y, Matrix.ext hy⟩

theorem w156057 {N : ℕ} {A : v460876 g ℤ} : v040221 N A = 0 ↔ ∃ W, A = (N : ℤ) • W :=
  ⟨fun h => w317189 fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (congrFun (congrFun h i) j),
    by
      rintro ⟨W, rfl⟩
      exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 ⟨W i j, rfl⟩⟩

def w502884 (𝔩 : Lie g) : Submodule ℤ (v460876 g ℤ) := (𝔩.toSubmodule.restrictScalars ℤ).comap
  (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap

theorem v609327 {𝔩 : Lie g} {c : ℤ} (hc : c ≠ 0) {A : v460876 g ℤ} (h : v886128 (c • A) ∈ 𝔩) : v886128 A ∈ 𝔩 :=
  (𝔩.toSubmodule.smul_mem_iff (show (c : ℚ) ≠ 0 from Int.cast_ne_zero.2 hc)).1 (w475960 c A ▸ h)

theorem w338990 (𝔩 : Lie g) : Module.finrank ℤ (w502884 𝔩) = Module.finrank ℚ 𝔩 := by
  let b := Module.Free.chooseBasis ℤ (w502884 𝔩)
  let f : w502884 𝔩 →ₗ[ℤ] v460876 g ℚ :=
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap ∘ₗ (w502884 𝔩).subtype
  have h1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext (w423111 h)))
  have h2 : Submodule.span ℚ (Set.range (f ∘ b)) = 𝔩.toSubmodule := le_antisymm
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (b i).2)) fun A hA => by
      obtain ⟨m, B, hm, e⟩ := v563462 A
      have hB : v886128 B ∈ 𝔩.toSubmodule := e ▸ Submodule.smul_mem _ _ hA
      rw [← Submodule.smul_mem_iff _ hm, ← e]
      change f ⟨B, hB⟩ ∈ _
      rw [← b.sum_repr ⟨B, hB⟩, map_sum]
      exact sum_mem fun i _ => by
        rw [map_smul]; exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  rw [Module.finrank_eq_card_chooseBasisIndex, ← finrank_span_eq_card h1, h2]
  rfl

def lam (N : ℕ) (𝔩 : Lie g) : AddSubgroup (v460876 g (ZMod N)) :=
  ((v040221 N).toAddMonoidHom.comp (w502884 𝔩).subtype.toAddMonoidHom).range

theorem w757357 {N : ℕ} (hN : 0 < N) (𝔩 : Lie g) : Nat.card (lam N 𝔩) = N ^ Module.finrank ℚ 𝔩 := by
  rw [lam, ← AddSubgroup.index_ker, ← w338990, ← AddSubgroup.index_range_nsmul]
  refine congrArg _ (AddSubgroup.ext fun A => w156057.trans ⟨fun ⟨W, h⟩ => ?_, fun ⟨W, h⟩ =>
    ⟨W.1, (congrArg Subtype.val h).symm.trans (natCast_zsmul _ _).symm⟩⟩)
  exact ⟨⟨W, v609327 (Int.natCast_ne_zero.2 hN.ne') (h ▸ A.2)⟩,
    Subtype.ext ((natCast_zsmul _ _).symm.trans h.symm)⟩

theorem v037707 {u u' : ℕ → v460876 g ℤ} {𝔩 w431854 : Lie g} (h : ∀ N, 0 < N → w217070 N (u' N * u N) 1)
    (hc : v743419 u (v512875 𝔩) (v512875 w431854)) (hr : Module.finrank ℚ w431854 = Module.finrank ℚ 𝔩) :
    v743419 u' (v512875 w431854) (v512875 𝔩) := fun N hN A' hA' => by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 := w343131.1 (h N hN)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  obtain ⟨⟨_, ⟨A, hA⟩, rfl⟩, e⟩ := ((Nat.bijective_iff_injective_and_card (fun x : lam N 𝔩 =>
    (⟨v040221 N (u N) * x * v040221 N (u' N), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc N hN A hA
      refine ⟨⟨B, hB⟩, show v040221 N B = v040221 N (u N) * v040221 N A * v040221 N (u' N) from ?_⟩
      rw [← map_mul, w343131.1 e, map_mul, mul_assoc, h2, mul_one]⟩ : lam N w431854))).2
    ⟨fun x y e => Subtype.ext (by
      have := congrArg (fun z => v040221 N (u' N) * z.1 * v040221 N (u N)) e
      simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (v040221 N (u' N)) (v040221 N (u N)), mul_one] using this),
      by rw [w757357 hN, w757357 hN, hr]⟩).2 ⟨_, ⟨A', hA'⟩, rfl⟩
  refine ⟨A, hA, w343131.2 ?_⟩
  rw [map_mul, map_mul, ← show v040221 N (u N) * v040221 N A * v040221 N (u' N) = v040221 N A' from congrArg Subtype.val e,
    ← mul_assoc, ← mul_assoc, h1, one_mul]

theorem w216860 {N : ℕ} {A B Y : v460876 g ℤ} (h : (((N : ℚ) • v886128 A - v886128 B) * v886128 Y).trace = 0) :
    N * (A * Y).trace = (B * Y).trace := by
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, ← w231131, ← w231131, w340817, w340817,
    smul_eq_mul, sub_eq_zero] at h
  exact_mod_cast h

theorem w120770 {N : ℕ} {a a' x x' y y' : v460876 g ℤ} (h : w217070 N (a' * a) 1) (hx : w217070 N (a * x) (x' * a))
    (hy : w217070 N (a' * y') (y * a')) : (N : ℤ) ∣ (x' * y').trace - (x * y).trace := by
  simp only [w343131, map_mul, map_one] at h hx hy
  rw [← trace_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine (AddMonoidHom.map_trace (Int.castRingHom (ZMod N)) _).trans ?_
  change (v040221 N (x' * y' - x * y)).trace = 0
  rw [map_sub, map_mul, map_mul, trace_sub, ← mul_one (v040221 N x'), ← mul_eq_one_comm.1 h, ← mul_assoc,
    ← hx, mul_assoc, hy, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, h, one_mul, sub_self]

theorem w456038 : v575289 := fun g u u' 𝔩 w431854 h hc hr => by
  refine ⟨v037707 h hc hr, fun X D ⟨hX, dX⟩ ⟨hD, w577489⟩ => ⟨hX, fun A' => ?_⟩⟩
  obtain ⟨w643057, w066881, w538570⟩ := w577489 A'
  obtain ⟨w858269, m0, w012489⟩ := dX (u' D * A' * u D)
  obtain ⟨w971503, m1, c1⟩ := hc D hD w858269 m0
  have w109557 : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hD.ne'
  have w894543 : (X : ℤ) • w643057 ∈ w502884 w431854 := Submodule.smul_mem _ _ w066881
  have mZ := sub_mem w894543 (Submodule.smul_mem (w502884 w431854) (D : ℤ) (x := w971503) m1)
  obtain ⟨W, hW⟩ := w317189 (D := D) (Z := (X : ℤ) • w643057 - (D : ℤ) • w971503) fun i j => by
    obtain ⟨Y', mY', w088287⟩ := w577489 (single j i 1)
    obtain ⟨Y, w117776, w234395⟩ := v037707 h hc hr D hD Y' mY'
    have e1 := w216860 (w088287 _ mZ)
    rw [trace_single_mul, one_smul, trace_mul_comm, sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc,
      trace_smul, trace_smul, ← w216860 (w538570 _ mY'), smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_sub,
      mul_right_inj' w109557] at e1
    have e2 := w120770 (x := u' D * A' * u D) (x' := A') (h D hD) (w343131.2 (by
      have h1 := w343131.1 (h D hD)
      simp only [map_mul, map_one] at h1 ⊢
      rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h1, one_mul])) w234395
    convert dvd_sub (e2.mul_left X) (w120770 (h D hD) c1 w234395) using 1
    rw [e1, ← w216860 (w012489 _ w117776)]
    ring
  rw [sub_eq_iff_eq_add', ← smul_add] at hW
  refine ⟨w971503 + W, v609327 w109557 (hW ▸ w894543), fun Y hY => ?_⟩
  replace hW := congrArg v886128 hW
  rw [w475960, w475960, Int.cast_natCast, Int.cast_natCast] at hW
  rw [← smul_eq_zero_iff_right (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne'), ← trace_smul,
    ← smul_mul_assoc, smul_sub, ← hW, smul_comm, ← smul_sub, smul_mul_assoc, trace_smul, w538570 Y hY, smul_zero]

end w810138.w645496.T
