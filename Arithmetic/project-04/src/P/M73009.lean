import P.M25323
import P.M64000
set_option autoImplicit false

namespace w740347.w821864
open IntermediateField w955610 Submodule
section
variable (k : Type) {K σ : Type} [Field k] [Field K] [CharZero k] [CharZero K] [Algebra k K] [Algebra.IsAlgebraic ℚ k] [Fintype σ]
  [DecidableEq σ] {z : σ → K}
theorem w107603 {D : σ → Derivation ℚ K K} (f : w196953.w196953 z D) : ∃ D' : σ → Derivation k K K, w196953.w196953 z D' ∧ ∀ h, w196953.v511422 D' h = w196953.v511422 D h := by
  choose D' e using fun b => Q.w724474 k (D b)
  have := f.fin
  have := Q.w573935 (k₀ := ℚ) k (Set.range z)
  exact ⟨D', ⟨fun a b => (e _ _).trans (f.dual a b), f.ind.extendScalars k, this, inferInstance⟩,
    fun _ => congrArg Matrix.det (Matrix.ext fun _ _ => e _ _)⟩
theorem w342298 {D : σ → Derivation k K K} (f : w196953.w196953 z D) (h : ∀ a : K, IsAlgebraic ℚ a → ∃ c, algebraMap k K c = a) : w682062 k K :=
  have := f.fin
  { fg := Q.w723335 k (Set.finite_range z), reg := fun a m => IntermediateField.mem_bot.2 (h a (m.restrictScalars ℚ)) }
end
theorem w779472.ex {Ω K : Type} [Field Ω] [Field K] [CharZero Ω] [CharZero K] [Algebra Ω K] (h : w779472 Ω K) (a : K) (m : IsAlgebraic ℚ a) :
    ∃ c : algebraicClosure ℚ Ω, algebraMap _ K c = a := by
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 (h a m)
  exact ⟨⟨b, mem_algebraicClosure_iff.2 ((isAlgebraic_algebraMap_iff (algebraMap Ω K).injective).1 m)⟩, rfl⟩
theorem w664130 : w262921 := fun H ν a n e Ω Y R _ _ _ _ _ _ _ _ _ S w234395 w229224 h f L _ _ _ m ι l X s c l' b w809109 ⟨D₃, w207706⟩ s0 h1 h2 h3 => by
  let k := algebraicClosure ℚ Ω
  have : Algebra.IsAlgebraic ℚ k := algebraicClosure.isAlgebraic ℚ Ω
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, w085608⟩, D, f2, w271445, w630743⟩ := h.fr
  obtain ⟨_, f1, -⟩ := w107603 k f1
  obtain ⟨_, w085608, -⟩ := w107603 k w085608
  obtain ⟨_, f2, e2⟩ := w107603 k f2
  obtain ⟨_, w207706, -⟩ := w107603 k w207706
  have := w342298 k f1 fun a m => ⟨⟨a, mem_algebraicClosure_iff.2 m⟩, rfl⟩
  have := w342298 k w085608 w234395.ex
  have := w342298 k f2 w229224.ex
  have := w342298 k w207706 w809109.ex
  have t := h.tow.1
  rw [← e2] at w271445 w630743
  obtain ⟨M, p, q⟩ := H k ν a n e Ω Y R S ⟨⟨t, .of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply Ω Y R x.1⟩, h.two, ⟨⟨_, f1⟩, ⟨_, w085608⟩, _, f2, w271445, w630743⟩, h.lin.trans (span_le_restrictScalars ℚ k _),
    h.top, h.bas, h.int, h.w455305⟩ f L m ι l X s c l' b ⟨_, w207706⟩ s0 h1 h2 fun O o => h3 O fun c =>
      (IsScalarTower.algebraMap_apply ℚ k R c).symm ▸ o _
  refine ⟨M, p, fun g m O u i D f d => ?_⟩
  obtain ⟨D', f, e⟩ := w107603 k f
  have o := Q.w198202 k d.1
  rw [← e]
  exact q g m O u i D' f ⟨o, d.2.1, Q.w031073 k (fun c => (O.valuation_le_one_iff _).2 (o c)) d.2.2⟩
end w740347.w821864
