import P.M08194

noncomputable section
namespace w439130.E.w541061.w727035
open w357961
open w357961.w560388 (w689164 w816080)

theorem w724006 (T : w439130.w673368) (s : w816080) {𝔏 : Type} [Lattice 𝔏] (val : w588642 T → 𝔏)
    (b : Bool) (x₀ : w689164 (w439130.w667447 T.ι T.V)) (l : List (w689164 (w439130.w667447 T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (w689164.v350108 x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (w689164.v350108 x₀ l)).eval val := by
  simp only [up, w689164.w979088]
  exact (w689164.w945229 _).1 (le_refl _)

theorem w531168 : w382404 := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := w724006 T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)

end w439130.E.w541061.w727035
