module
public import P.M72827
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

noncomputable section

namespace w439130.w611278

open Filter Asymptotics Topology

variable {g : ℕ}

private theorem w761296 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : w935068 g M) : IsNoetherianRing (w558961 M τ b) := by
  classical
  refine isNoetherianRing_of_fg ⟨Finset.univ.image (w225383 M τ b), ?_⟩
  simp [w558961]

private theorem w264300 (hθ : w944295) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) {b : w935068 g M}
    (a : w558961 M τ b) : Continuous (a : w748910 M τ b → ℂ) := by
  have hcont : ∀ c : w935068 g M, Continuous fun z : Fin g → ℂ => w304546 M τ z c :=
    fun c => continuousOn_univ.mp (hθ g M τ hτ c).continuousOn
  obtain ⟨a, ha⟩ := a
  change Continuous a
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ((hcont c).comp continuous_subtype_val).div ((hcont b).comp continuous_subtype_val)
      fun z => z.2
  | algebraMap r => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

private theorem w456925 {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (x y : R)
    (h : ∀ k : ℕ, ∃ a : R, x - y * a ∈ IsLocalRing.maximalIdeal R ^ k) : ∃ c : R, x = y * c := by
  let J : Ideal R := Ideal.span {y}
  have hmem : ∀ k : ℕ, (Submodule.Quotient.mk x : R ⧸ J) ∈
      (IsLocalRing.maximalIdeal R ^ k • ⊤ : Submodule R (R ⧸ J)) := by
    intro k
    obtain ⟨a, ha⟩ := h k
    have hx : x = (x - y * a) * 1 + y * a := by ring
    rw [hx, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero J).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)),
      add_zero, ← smul_eq_mul, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J)
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have w579418 : (Submodule.Quotient.mk x : R ⧸ J) = 0 := by
    rw [← Submodule.mem_bot R, ← hbot, Submodule.mem_iInf]
    exact hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero J).mp w579418)
  exact ⟨c, by rw [← hc, mul_comm]⟩

private theorem w328247 {A : Type*} [CommRing A] (p : Ideal A)
    [p.IsPrime] (x y : A) (c : Localization.AtPrime p)
    (hc : algebraMap A (Localization.AtPrime p) x = algebraMap A (Localization.AtPrime p) y * c) :
    ∃ u v : A, u ∉ p ∧ x * u = y * v := by
  obtain ⟨⟨v, u⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
  dsimp only at hc
  have hrel : algebraMap A (Localization.AtPrime p) (x * u) =
      algebraMap A (Localization.AtPrime p) (y * v) := by
    rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists p.primeCompl _).mp hrel
  refine ⟨u * w, v * w, fun hmem => ?_, by linear_combination hw⟩
  rcases ‹p.IsPrime›.mem_or_mem hmem with hu | hw'
  · exact u.2 hu
  · exact w.2 hw'

theorem w075958 : w285403 := by
  intro hθ g M τ hτ b z₀ w560890 s t ⟨H, hH, w214820⟩
  have := w761296 M τ b
  have w686547 : (fun z : w748910 M τ b => (t : w748910 M τ b → ℂ) z) =O[𝓝 z₀]
      (fun _ => (1 : ℝ)) :=
    ((w264300 hθ hτ t).tendsto z₀).isBigO_one ℝ
  have w424931 : ∀ k : ℕ, ∃ a : w674193 M τ b z₀,
      algebraMap (w558961 M τ b) (w674193 M τ b z₀) s -
        algebraMap (w558961 M τ b) (w674193 M τ b z₀) t * a ∈
        IsLocalRing.maximalIdeal (w674193 M τ b z₀) ^ k := by
    intro k
    obtain ⟨a, ha⟩ := w560890.2 H hH k
    have w619423 : (fun z : w748910 M τ b => ((s - t * a : w558961 M τ b) :
        w748910 M τ b → ℂ) z) =O[𝓝 z₀]
        (fun z : w748910 M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) := by
      have w728137 := w686547.mul ha
      simp only [one_mul] at w728137
      refine w728137.congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [w214820] with z hz
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Pi.sub_apply, Pi.mul_apply, hz]
      ring
    refine ⟨algebraMap (w558961 M τ b) (w674193 M τ b z₀) a, ?_⟩
    rw [← map_mul, ← map_sub]
    exact w560890.1 k (s - t * a) w619423
  obtain ⟨c, hc⟩ := w456925 _ _ w424931
  obtain ⟨u, v, hu, huv⟩ := w328247 _ s t c hc
  exact ⟨u, v, fun h => hu (RingHom.mem_ker.mpr h), huv⟩

end w439130.w611278
