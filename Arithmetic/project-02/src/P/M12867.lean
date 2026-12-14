module
public import P.M11172
import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892.w840643
open MvPolynomial w439130.V.w618655

theorem w291260 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (w : σ → A)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (w i)) H = φ (aeval w H) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem w696035 {τ A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : Function.Injective φ) {y : τ → A} {x : A} {g : ℕ} (h : w854558 g (fun t => φ (y t)) (φ x)) :
    w854558 g y x := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  refine ⟨H, w152520, w954584, hφ ?_⟩
  rw [map_zero, ← w291260, ← hH]
  refine congrArg (fun v => aeval v H) (funext fun o => ?_)
  cases o <;> rfl

theorem w649717 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {x : A} {g : ℕ}
    (h : w536890 g fun _ : Unit => x) (y : τ → B) : w854558 g y (φ x) := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  refine ⟨rename (fun _ => none) H, fun h0 => w152520 (rename_injective _ (fun _ _ _ => rfl)
    (h0.trans (map_zero _).symm)), w954584.rename _, ?_⟩
  rw [aeval_rename]
  have h1 := w291260 φ (fun _ : Unit => x) H
  rw [hH, map_zero] at h1
  exact h1

theorem w385598 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : w854558 2 y (y i) := by
  refine ⟨X none - X (some i), fun h => ?_, (w721313 _).v121055 (w721313 _), by simp⟩
  have h1 := congrArg (MvPolynomial.eval fun o : Option τ => if o = none then (1 : ℤ) else 0) h
  simp at h1

theorem w446235 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : w854558 g y a) : w854558 g (y ∘ e) a := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => w152520 ?_, w954584.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem w067298 {F L E ι : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    (v : L →ₐ[F] E) (x : ι → L) (h : ∀ y, v y ∈ IntermediateField.adjoin F (Set.range fun i => v (x i))) :
    IntermediateField.adjoin F (Set.range x) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : v y ∈ (IntermediateField.adjoin F (Set.range x)).map v := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact h y
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
  rwa [v.toRingHom.injective hzy] at hz

end w387988.w430892.w840643
