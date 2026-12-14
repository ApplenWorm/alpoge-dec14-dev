import P.M52641

noncomputable section
namespace w439130.v240138.w692647
open w563048.V Module Filter WithZero
open w285463 w285463.v861911 w478512
open scoped Classical

namespace w230483

variable {𝒰 : Ultrafilter ℕ} {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {e : (∀ k, E k) →+* K} {ℓ : (∀ k, L k) →+* Ω}
  {M : IntermediateField K Ω}

theorem w921427 (he : v146281 𝒰 e) (hl : v146281 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) (V : ∀ k, Submodule (E k) (L k))
    [∀ k, FiniteDimensional (E k) (V k)] {r : ℕ} (hr : ∀ k, finrank (E k) (V k) = r) (U : Submodule K M)
    (hM : ∀ w, (∀ k, w k ∈ V k) → ℓ w ∈ M) (hU : ∀ (z : M) w, z = ℓ w → (z ∈ U ↔ ∀ᶠ k in 𝒰, w k ∈ V k)) :
    finrank K U = r := by
  have b : ∀ k, Basis (Fin r) (E k) (V k) := fun k => finBasisOfFinrankEq _ _ (hr k)
  let v : Fin r → M := fun i => ⟨ℓ fun k => b k i, hM _ fun k => (b k i).2⟩
  have sum : ∀ c : Fin r → ∀ k, E k, ((∑ i, e (c i) • v i : M) : Ω) = ℓ fun k => (∑ i, c i k • b k i : V k) :=
    fun c => by
      have : (fun k => ((∑ i, c i k • b k i : V k) : L k)) =
          ∑ i, (fun k => algebraMap (E k) (L k) (c i k)) * fun k => (b k i : L k) := by
        funext k
        simp [Algebra.smul_def]
      rw [this, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← hc, ← Algebra.smul_def]
      rfl
  have li : LinearIndependent K v := Fintype.linearIndependent_iff.2 fun a ha i => by
    choose c hc' using fun i => he.1 (a i)
    have := sum c
    simp only [hc', ha] at this
    rw [← hc', he.2]
    exact ((hl.2 _).1 this.symm).mono fun k d =>
      Fintype.linearIndependent_iff.1 (b k).linearIndependent (fun i => c i k) (Subtype.ext d) i
  have sp : Submodule.span K (Set.range v) = U := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun z hz => ?_
    · rintro _ ⟨i, rfl⟩
      exact (hU _ _ rfl).2 (.of_forall fun k => (b k i).2)
    · obtain ⟨w, hw⟩ := hl.1 z
      have ex : ∀ k, ∃ c : Fin r → E k, w k ∈ V k → ((∑ i, c i • b k i : V k) : L k) = w k := fun k => by
        by_cases d : w k ∈ V k
        · exact ⟨(b k).repr ⟨_, d⟩, fun _ => by rw [(b k).sum_repr]⟩
        · exact ⟨0, fun a => (d a).elim⟩
      choose c hc' using ex
      refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun i => e fun k => c k i, Subtype.ext ?_⟩
      rw [sum fun i k => c k i, ← hw, w490561.v453672 hl]
      exact ((hU z w hw.symm).1 hz).mono hc'
  rw [← sp, finrank_span_eq_card li, Fintype.card_fin]

end w230483

theorem w529701 (h : w292747) : w692647.w806502 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc _ _ _ _ g hg M π hM hπ
  have := hM.fn
  have P : ∀ k, v921748 (E k) (L k) := fun k => Classical.arbitrary _
  obtain ⟨n, n1, w570428⟩ : ∃ n, 2 * g ≤ n ∧ 2 * w236986 K M ≤ n := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have a : v750528 (n • v749107 (π P)) = n + 1 - g := w230483.w921427 he hl hc (fun k => w169090 (n • v749107 (P k)))
    (fun k => by
      have d : (n • v749107 (P k)).degree = n := by simp
      have := (h.w515110 (E k) (L k)).1 (n • v749107 (P k)) (by rw [hg]; omega)
      rw [hg, v750528] at this
      omega) _ (fun _ => w186171.w997358 hM) fun z w => hπ.pole P z w n
  have d : (n • v749107 (π P)).degree = n := by simp
  have := (h.w515110 K M).1 (n • v749107 (π P)) (by omega)
  omega

end w439130.v240138.w692647
