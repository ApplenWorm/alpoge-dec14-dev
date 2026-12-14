module
public import P.M93852
public import P.M78028
public import P.M78373
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private theorem w901457 {M d : ℕ} (hM : 0 < M) {G : w034115 g} (hG : G ∈ w104117 g M d) :
    w395818 ⊤ M G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact (w980476 hM (w666302 g M hF.1)).mono le_top
  | zero => simpa using w995490 (g := g) (L := ⊤) M (Subfield.zero_mem _)
  | add F G _ _ hF hG => exact hF.add hG
  | smul a F _ hF => exact hF.smul (Subfield.mem_top a)

private theorem w442984 {M d : ℕ} (hM : 0 < M) {Γ Γ' : w398124 g M}
    (h : Γ.w925134 = Γ'.w925134) {G : w034115 g} (hG : G ∈ w104117 g M d) : Γ.v576004 G = Γ'.v576004 G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact w398124.w156449 hM h hF.1
  | zero => rw [map_zero, map_zero]
  | add F G _ _ hF hG => rw [map_add, map_add, hF, hG]
  | smul a F _ hF => rw [map_smul, map_smul, hF]

private theorem w236861 {M d : ℕ} (Γ : w398124 g M) :
    ∃ L : w104117 g M d →ₗ[ℂ] w104117 g M d,
      ∀ G F : w104117 g M d, Γ.v576004 (G : w034115 g) = F → L F = G := by
  set P : w104117 g M d →ₗ[ℂ] w034115 g := Γ.v576004.toLinearMap ∘ₗ (w104117 g M d).subtype
  have hP : Function.Injective P := Γ.w811714.comp Subtype.val_injective
  let p : Submodule ℂ (w104117 g M d) := (LinearMap.range P).comap (w104117 g M d).subtype
  let f : p →ₗ[ℂ] w104117 g M d := (LinearEquiv.ofInjective P hP).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range P) ((w104117 g M d).subtype ∘ₗ p.subtype)
      fun x => Submodule.mem_comap.1 x.2
  obtain ⟨L, hL⟩ := LinearMap.exists_extend f
  refine ⟨L, fun G F w927910 => ?_⟩
  have hF : F ∈ p := ⟨G, w927910⟩
  have h := LinearMap.congr_fun hL ⟨F, hF⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [LinearMap.codRestrict_apply, LinearEquiv.ofInjective_apply]
  simp [P, w927910]

private theorem w942847 {m : w574215 g → ℤ} (hm : w249429 m)
    (p : w574215 g) : |m p| ≤ w474517 m := by
  have hdiag : ∀ j, 0 ≤ m (w897838 j) := fun j => by
    have h := hm (w897838 j)
    change 2 * |m (w897838 j)| ≤ m (w897838 j) + m (w897838 j) at h
    linarith [abs_nonneg (m (w897838 j)), le_abs_self (m (w897838 j))]
  have hle : ∀ j, m (w897838 j) ≤ w474517 m := fun j =>
    Finset.single_le_sum (f := fun k => m (w897838 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

theorem w158116 {g M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (w104117 g M d) ∧
      Module.finrank ℂ (w104117 g M d) ≤ C * (d + 1) ^ Fintype.card (w574215 g) := by
  classical
  have w646646 : 0 < M := hL.v585129
  obtain ⟨C, hC⟩ := w464697 hL
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  let K := Equiv.Perm (w935068 g M) × (w935068 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) ×
    ZMod (8 * M ^ 2)
  set N : ℕ := ⌈C⌉₊
  set n := Fintype.card (w574215 g) with hn
  refine ⟨Fintype.card K * (2 * N + 1) ^ n, fun d => ?_⟩
  set T : ℕ := N * (d + 1) with hT
  have w149453 : ∀ k : K, ∃ L : w104117 g M d →ₗ[ℂ] w104117 g M d, ∀ Γ : w398124 g M, Γ.w925134 = k →
      ∀ G F : w104117 g M d, Γ.v576004 (G : w034115 g) = F → L F = G := by
    intro k
    by_cases hk : ∃ Γ : w398124 g M, Γ.w925134 = k
    · obtain ⟨w898412, w781497⟩ := hk
      obtain ⟨L, hL⟩ := w236861 (d := d) w898412
      refine ⟨L, fun Γ hΓ G F w927910 => hL G F ?_⟩
      rw [w442984 w646646 (w781497.trans hΓ.symm) G.2, w927910]
    · exact ⟨0, fun Γ hΓ => absurd ⟨Γ, hΓ⟩ hk⟩
  choose L w149453 using w149453
  let ι := K × (w574215 g → Set.Icc (-(T : ℤ)) T)
  let Φ : w104117 g M d →ₗ[ℂ] ι → ℂ := LinearMap.pi fun i =>
    w852991 M d (fun p => (i.2 p : ℤ)) ∘ₗ (w104117 g M d).subtype ∘ₗ L i.1
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun F hF => Subtype.ext ?_
    refine hC d F.1 F.2 fun Γ G hG w927910 m hm => ?_
    by_cases hadm : w249429 m
    · have w592256 : w474517 m ≤ (T : ℤ) := by
        have h1 : (w474517 m : ℝ) ≤ (T : ℝ) := by
          refine hm.trans ?_
          rw [hT, Nat.cast_mul]
          push_cast
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
        exact_mod_cast h1
      have w046396 : ∀ p, m p ∈ Set.Icc (-(T : ℤ)) T := fun p =>
        abs_le.1 ((w942847 hadm p).trans w592256)
      have w406982 : L Γ.w925134 F = ⟨G, hG⟩ := w149453 _ Γ rfl ⟨G, hG⟩ F w927910
      have h0 := congr_fun hF (Γ.w925134, fun p => ⟨m p, w046396 p⟩)
      simpa [Φ, w406982] using h0
    · exact (w901457 w646646 hG).w601093 w646646 d hadm
  have : FiniteDimensional ℂ (w104117 g M d) := Module.Finite.of_injective Φ hΦ
  refine ⟨this, ?_⟩
  have w581741 : Fintype.card (Set.Icc (-(T : ℤ)) T) = 2 * T + 1 := by
    have h1 := Int.card_fintype_Icc_of_le (a := -(T : ℤ)) (b := T) (by omega)
    omega
  have hcard : Fintype.card ι = Fintype.card K * (2 * T + 1) ^ n := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, w581741, hn]
  have hbound : 2 * T + 1 ≤ (2 * N + 1) * (d + 1) := by
    rw [hT]
    nlinarith
  calc Module.finrank ℂ (w104117 g M d) ≤ Module.finrank ℂ (ι → ℂ) := LinearMap.finrank_le_finrank_of_injective hΦ
    _ = Fintype.card K * (2 * T + 1) ^ n := by rw [Module.finrank_fintype_fun_eq_card, hcard]
    _ ≤ Fintype.card K * ((2 * N + 1) * (d + 1)) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound n)
    _ = Fintype.card K * (2 * N + 1) ^ n * (d + 1) ^ n := by rw [mul_pow, mul_assoc]

theorem w668067 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (w104117 g M d) ∧
      Module.finrank ℂ (w104117 g M d) ≤ C * (d + 1) ^ Fintype.card (w574215 g) := by
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M hM w646646 h4 => w158116 (w140021 M hM w646646 h4)⟩

end w439130.w611278
