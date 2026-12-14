import P.M89221
import P.M57683
set_option autoImplicit false

theorem w341306.w839964 : w341306.w308315 := by
  intro K₀ K _ _ _ _ _ h Ω _ _ _ T r w298886
  let : Algebra K₀ Ω := ((algebraMap K Ω).comp (algebraMap K₀ K)).toAlgebra
  have : IsScalarTower K₀ K Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure K₀ Ω := .ofAlgebraic K₀ K Ω
  have : Algebra.IsAlgebraic K₀ Ω := IsAlgClosure.isAlgebraic
  obtain ⟨W, w213160, hW⟩ := w341306.w886707.v062926 K₀ K (Ω := Ω)
  obtain ⟨T₀, f₀, h₀⟩ := w341306.w886707.v010477 K₀ (w213160.union (w298886.image (algebraMap K Ω)))
  obtain ⟨M₀, _, m⟩ := h Ω T₀ (Module.finrank K₀ K * r) f₀
  obtain ⟨M, fd, l⟩ := w341306.w886707.up K₀ K M₀
  refine ⟨M, fd, fun y d u => l y (m y ((w341306.w886707.v957260 K₀ K y).trans (Nat.mul_le_mul_left _ d)) fun O o σ i => ?_)⟩
  obtain ⟨τ, e⟩ := hW O (fun x a => h₀ O o x (.inl a)) σ i
  rw [← e] at i ⊢
  exact u O (fun t a => h₀ O o _ (.inr ⟨t, a, rfl⟩)) τ i
