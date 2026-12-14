import P.M33989

set_option autoImplicit false
noncomputable section
namespace w258468.w293786.W
open Set w258468.W

section base
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w410477 (O : ValuationSubring K) (o : w955610.Over k O) {x : K} (h : IsIntegral k x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap k K).codRestrict O o) (RingHom.id K) rfl)
  exact y.2

theorem w171540 [Algebra.IsAlgebraic k K] (O : ValuationSubring K) (o : w955610.Over k O) {x : K} (z : x ≠ 0) :
    O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, w410477 O o (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩).1
    (.of_mul_eq_one ⟨_, w410477 O o (Algebra.IsAlgebraic.isAlgebraic x⁻¹).isIntegral⟩ (Subtype.ext (mul_inv_cancel₀ z)))

theorem w907990 {z : Fin 0 → K} (tb : IsTranscendenceBasis k z) : Algebra.IsAlgebraic k K := by
  first
  | exact tb.isEmpty_iff_isAlgebraic.1 inferInstance
  | exact tb.w423342.2 inferInstance
  | exact ⟨fun x => by
      by_contra hx
      have i : AlgebraicIndependent k ((↑) : ({x} : Set K) → K) := algebraicIndependent_unique_type_iff.2 (by simpa using hx)
      have := tb.2 {x} i (by simp)
      simp at this⟩

theorem w468698 {ι : Type} [Fintype ι] (z : ι → K) (O : ValuationSubring K) : 1 ≤ w803620.ht z O := by
  unfold w803620.ht
  exact le_max_left _ _

theorem w355059 {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {x : κ → K} {c c' : ℕ} (h : w806956 k z c x) (e : c ≤ c') :
    w806956 k z c' x := by
  unfold w806956 at h ⊢
  obtain ⟨φ, w425015, hφ⟩ := h
  exact ⟨φ, w425015, fun O o => (hφ O o).trans (by
    first
    | exact pow_le_pow_right' (w468698 z O) e
    | exact pow_le_pow_right_of_le_one' (w468698 z O) e
    | exact (pow_le_pow_iff_right_of_lt_one₀ (w468698 z O) e))⟩
end base

theorem w619839 {n s B B' : ℕ} (h : w123946 n s B) (e : B ≤ B') : w123946 n s B' := by
  unfold w123946 w803620.w046856 at h ⊢
  intro k K _ _ _ _ z θ T d
  obtain ⟨Ξ, c, m, v⟩ := h k K z θ T d
  exact ⟨Ξ, c.trans e, fun ξ hξ => w355059 (m ξ hξ) e, v⟩

theorem w085911 {n s B : ℕ} (e : s < n) : w123946 n s B := by
  unfold w123946 w803620.w046856
  intro k K _ _ _ _ z θ T d
  obtain ⟨hn, -⟩ := d
  omega

theorem w760329 {s B : ℕ} (b : 1 ≤ B) : w123946 0 s B := by
  unfold w123946 w803620.w046856
  intro k K _ _ _ _ z θ T d
  obtain ⟨-, tb, top, -, -, w744651, -⟩ := d
  haveI := w907990 tb
  refine ⟨{1}, by rw [Finset.card_singleton]; exact b, fun ξ hξ => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hξ
    subst hξ
    unfold w806956
    refine ⟨1, one_ne_zero, fun O o => ?_⟩
    have h1 : w803620.ht ![(1 : K)] O ≤ 1 := by
      unfold w803620.ht w955610.w874281
      exact max_le le_rfl (Finset.sup_le fun i _ => by fin_cases i; simp)
    rw [map_one, one_mul]
    refine h1.trans ?_
    first
    | exact one_le_pow_of_one_le' (w468698 z O) B
    | exact one_le_pow' (w468698 z O)
    | exact (pow_zero (w803620.ht z O)).symm.trans_le (pow_le_pow_right' (w468698 z O) (Nat.zero_le B))
  · intro O o
    have fg : (⊤ : IntermediateField k K).FG := by
      unfold IntermediateField.FG
      refine ⟨{θ}, ?_⟩
      rw [Finset.coe_singleton, ← top]
      simp
    refine ⟨{1}, 1, z, subset_rfl, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact O.one_mem, ?_⟩
    refine ⟨⟨Finset.mem_singleton_self 1, one_ne_zero, fun i => i.elim0⟩, fun O' o' _ _ τ hτ => ?_,
      ⟨fun i => i.elim0, ⟨fg, tb, fun a => a.elim0⟩, fun i => i.elim0⟩⟩
    rcases hτ with hτ | ⟨i, -⟩
    · exact w171540 O' o' fun h0 => w744651 (by subst h0; exact Finset.mem_coe.1 hτ)
    · exact i.elim0

theorem w403376 (w225801 : w583614) : ∀ n s, w123946 n s (w199358 6 (5 * n + 1) s) := by
  intro n
  induction n with
  | zero => intro s; exact w760329 (w488775.v952775 (k := 6) (j := 0) (x := s) (a := 1))
  | succ n ih =>
    intro s
    refine w619839 (w225801 n s _ (ih _)) ?_
    have hf : w488775 6 3 s ((s + 2) ^ (s + 2) ^ 9) := .pow (.v639272 .v570375) (.pow (.v639272 .v570375) .v952775)
    have hE : w488775 6 (5 * n + 1 + 3) s (w199358 6 (5 * n + 1) ((s + 2) ^ (s + 2) ^ 9)) := w488775.v987712 le_rfl hf
    have hs := w488775.add hE (hf.mono (by omega))
    exact (pow_two _).trans_le ((w488775.mul hs hs).mono (by omega))

end w258468.w293786.W
