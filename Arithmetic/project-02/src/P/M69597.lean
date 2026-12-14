import P.M84505
import P.M25540

namespace w439130.v240138.w692647
open w563048.V NumberField Module w285463 w285463.v861911.w438935 w507472 WithZero w705092
namespace w305091

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [w523590 K L] {x : v921748 K L} {τ u : L} {ρ : K}

omit [IsAlgClosed K] [w523590 K L] in
theorem w288711 (hρ : ρ ≠ 0) (ou : x.v121985 u = 1) : x.v121985 (ρ⁻¹ • u) = 1 := by
  have u0 : u ≠ 0 := fun h => by simp [h, v921748.v121985] at ou
  rw [Algebra.smul_def, x.v232594 ((map_ne_zero _).2 (inv_ne_zero hρ)) u0, x.w621130, ou, zero_add]

theorem w615984 (w728977 : x.v121985 τ = 1) (ou : x.v121985 u = 1) : x.ev (τ / ρ⁻¹ • u) = x.ev (τ / u) * ρ := by
  have u0 : u ≠ 0 := fun h => by simp [h, v921748.v121985] at ou
  have w416359 : τ ≠ 0 := fun h => by simp [h, v921748.v121985] at w728977
  rw [Algebra.smul_def, map_inv₀, mul_comm, ← div_div, div_inv_eq_mul, x.w254328 _ (w425345 x ρ),
    x.w362701 (f := algebraMap K L ρ) (a := ρ) (by simp)]
  rw [map_div₀, x.w719894 u0, x.w719894 w416359, w728977, ou, div_self exp_ne_zero]

end

variable {E : Type} [Field E] [NumberField E]

theorem w708321 (M : ℕ) : ∑ v : InfinitePlace E, v.mult * Real.log (v (M : E)) = finrank ℚ E * Real.log M := by
  simp only [InfinitePlace.map_natCast]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem w046745 {M M' : ℕ} (hM : M ≠ 0) (hM' : M' ≠ 0) {μ : InfinitePlace E → E} {μ' : FinitePlace E → E}
    (h : ∀ v, μ v ≠ 0) (h' : ∀ v, μ' v ≠ 0) (fin : (Set.range μ').Finite) :
    ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v * (M : E)⁻¹)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v * M')) =
      ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v)) -
        finrank ℚ E * (Real.log M + Real.log M') := by
  have n : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have n' : (M' : E) ≠ 0 := Nat.cast_ne_zero.2 hM'
  have e : ∀ v : InfinitePlace E, Real.log (v (μ v * (M : E)⁻¹)) = Real.log (v (μ v)) - Real.log (v M) := fun v => by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv,
      Real.log_div (InfinitePlace.pos_iff.2 (h v)).ne' (InfinitePlace.pos_iff.2 n).ne']
  have e' : ∀ v : FinitePlace E, Real.log (v (μ' v * M')) = Real.log (v (μ' v)) + Real.log (v M') := fun v => by
    rw [map_mul, Real.log_mul (FinitePlace.pos_iff.2 (h' v)).ne' (FinitePlace.pos_iff.2 n').ne']
  have := w929422 n'
  simp only [e, e', mul_sub, Finset.sum_sub_distrib]
  rw [finsum_add_distrib (w126168 fin h') (w126168 Set.finite_range_const fun _ => n')]
  rw [w708321] at this ⊢
  linarith

theorem w119420 {ν : FinitePlace E → E} (fin : (Set.range ν).Finite) (h : ∀ v, ν v ≠ 0) :
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite :=
  (w126168 fin h).subset fun v w573381 => Real.log_ne_zero_of_pos_of_ne_one (FinitePlace.pos_iff.2 (h v)) w573381

end w305091
open w305091

theorem w159304 (h : w632501) : w692647.w796188 := by
  classical
  intro N hN
  refine ⟨Real.log (8 * N ^ 5 : ℕ) + Real.log (N ^ 3 : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ A I ψ g m x y τ T H hg hm hA ap hI hT ⟨s, hs⟩
  subst hm
  have M0 : 8 * N ^ 5 ≠ 0 := by positivity
  have w064955 : N ^ 3 ≠ 0 := by positivity
  obtain ⟨s₁, h₁⟩ := h.w039080 K L F A ψ _ x y τ hA ap
  choose! s₂ h₂ using fun (ρ : K) (hρ : ρ ≠ 0) (Δ : v930162 K L) (w377402 : Δ ∈ T) => h.w935979 K L F A ψ g _ x y τ
    (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) hA ap (w288711 hρ (hT Δ w377402).1.ord)
  obtain ⟨E, _, _, _, σ, sub⟩ := w693740 F
    ((s ∪ s₁) ∪ (T.biUnion (s₂ ((8 * N ^ 5 : ℕ) : K)⁻¹) ∪ T.biUnion (s₂ (N ^ 3 : ℕ))))
  simp only [Finset.coe_union, Set.union_subset_iff, Finset.coe_biUnion, Set.iUnion₂_subset_iff] at sub
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub.1.1
  obtain ⟨χ, inj, hχ⟩ := h₁ E σ sub.1.2
  have fin := v328050 (σ : E →+* K) T (fun Δ => x.ev (τ / Δ.u)) fun v => (hμ' v).imp fun _ h => ⟨h.1, h.2.1⟩
  have d : ∀ v : InfinitePlace E, ∃ ι, w206849 g χ v.1 ι (μ v * ((8 * N ^ 5 : ℕ) : E)⁻¹) := fun v => by
    obtain ⟨Δ, w377402, e, φ, hφ, w⟩ := hμ v
    refine h₂ _ (inv_ne_zero (Nat.cast_ne_zero.2 M0)) Δ w377402 E σ χ _ _ {a | ‖φ a‖ ≤ 1} (sub.2.1 Δ w377402) hχ ?_
      (fun a m => (hφ a).ge.trans m)
      ((h.w676820 K L g _ N x y Δ _ hg hN ap (hT Δ w377402).1).2 φ (by push_cast; rfl) (hT Δ w377402).2 w)
    rw [w615984 hA.param (hT Δ w377402).1.ord, map_mul, map_inv₀, map_natCast, ← e, RingHom.coe_coe]
  have d' : ∀ v : FinitePlace E, ∃ ι, w206849 g χ v.1 ι (μ' v * (N ^ 3 : ℕ)) := fun v => by
    obtain ⟨Δ, w377402, e, W, hW, w⟩ := hμ' v
    refine h₂ _ (Nat.cast_ne_zero.2 w064955) Δ w377402 E σ χ _ _ W.toSubring (sub.2.2 Δ w377402) hχ ?_ (fun a m => (hW a).1 m)
      ((h.w676820 K L g _ N x y Δ _ hg hN ap (hT Δ w377402).1).1 W.toSubring (by push_cast; rfl) w)
    rw [w615984 hA.param (hT Δ w377402).1.ord, map_mul, map_natCast, ← e, RingHom.coe_coe]
  refine ⟨E, _, inferInstance, _, χ, _, _, inj, fun i f m => σ.injective ?_, d, d', w119420
    ((fin.image (· * ((N ^ 3 : ℕ) : E))).subset ?_) fun v => (d' v).elim fun _ e => e.1, ?_⟩
  · exact ((hχ i f).trans (((y i).w406644 (hI f m i).le).2 (hI f m i))).trans (map_zero σ).symm
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [w046745 M0 w064955 (fun v => (d v).elim fun _ e => left_ne_zero_of_mul e.1)
    (fun v => (d' v).elim fun _ e => left_ne_zero_of_mul e.1) fin, ← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E),
    finrank_mul_finrank]
  linarith

end w439130.v240138.w692647
