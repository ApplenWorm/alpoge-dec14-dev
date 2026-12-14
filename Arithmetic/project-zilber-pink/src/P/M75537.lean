import P.M23189
import P.M60290
import P.M69168

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Set w581521.v568754
open w810138 (w478944)

theorem w599363 {ι : Type} [Finite ι] (K : Subfield ℂ) {x : ι → ℂ} (a : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧ ∀ i, x i ∈ E :=
  ⟨IntermediateField.adjoin K (range x), IntermediateField.finiteDimensional_adjoin
    (forall_mem_range.2 fun i => ((a i).tower_top K).isIntegral), fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
theorem w117377 (v : w579524) (w685942 : w262357) (w022064 : w275580) (D : w063846) {Γ} {M : ℕ} (ar : v724242 D.L D.y₀ Γ) (M0 : 0 < M) (le : D.w499190 M ≤ Γ) :
    ∃ c : w067722 D.L D.y₀ Γ, ∀ S, w733592 D.L D.y₀ Γ S → dim D.L D.y₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.w943908 ∅ d J := by
  have h := w441847 v ar
  obtain ⟨r, k, u, c, b, a⟩ := w022064 D Γ M M0 le h.g1
  obtain ⟨B, -, d2, d3⟩ := w685942 D
  choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.w457948 i).1.1 (c.w457948 i).2 (b i)
  have q : ∀ y F, w012146 D.L D.y₀ y F → w478944 (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
    ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
  have z : ∀ y F, w012146 D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
    e ▸ smul_ne_zero s0 (c.ne y t.1)
  refine ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (z y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (w864450 (q x F t)
    (w864450 (w096910 (z x F t) (z y G t') m) (w203803 (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩,
    fun T i d y j => ?_⟩
  unfold dim v043199 w989219 at d
  rw [h.e] at d
  have w := v805736.w446365.w253824 ((h.snd v).1 T i).1 j
  obtain ⟨E, e1, e2⟩ := w599363 (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)) fun p : Fin r × Fin r =>
    a y (((v.w059456 D).2.1 y w).2 (Nat.le_zero.1 ((h.w788870 v i j).trans_eq d))) p.1 p.2
  refine ⟨_, w, E, e1, le_rfl, fun F t i j => ?_⟩
  obtain ⟨s, s0, e⟩ := q y F t
  change f i F / f j F ∈ E
  rw [show f i F = s * u y i from congrFun e i, show f j F = s * u y j from congrFun e j, mul_div_mul_left _ _ s0]
  exact e2 (i, j)
theorem w129731 (v : w579524) (w685942 : w262357) (w022064 : w275580) : v801307 := fun n L J _ M m ar M0 le =>
  w117377 v w685942 w022064 ⟨n, L, J, m⟩ ar M0 fun γ g => let t := ((v.lv _ M).1 γ).1 g; le γ t.1 t.2

end w581521.v405338
