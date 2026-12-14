module
public import P.M69270
public import P.M76276
public import P.M30698
public import P.M79541
public import P.M29458
public import P.M24510
public import P.M39219
public import P.M35479
public import P.M76945


@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

theorem w912658 (w927910 : w300647) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {w316707 : Type} {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} {deg : w316707 → ℕ}
    (w178376 : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : w352902 ρ) (hω : ω.v556251) (Z : v963597 k r)
    (w064593 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) I₀ ≠ 0)
    (hnot : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.v455516 ω I₀))) (Z.ξ l)) :
    ∃ (c d : ℕ) (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n), 0 < d ∧
      (Matrix.of fun i j => Z.D (C (.inl j)) (Z.v455516 ω I₀ (R i))).det ≠ 0 ∧
      (∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.v455516 ω I₀ (R i)) = 0) →
        ∀ I, δ (Z.v455516 ω I₀ I) = 0) ∧
      ∀ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K),
        (∀ j I, V j (Z.v455516 ω I₀ I) = 0) →
        (∀ i j, Z.v489398 ω (P i) (V j) = if i = j then 1 else 0) →
        (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.v489398 ω a (V j)) = 0 := by
  classical
  obtain ⟨δ, hδ, w575374, w135205⟩ := w996701 Z.D (Z.w099395 ω) I₀ hI₀
  have w472162 : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0 := hδ
  have w775088 : ∀ I, Z.v455516 ω I₀ I = (Matrix.of fun i p => Z.v489398 ω (I i) (δ p)).det := w575374
  have w107972 : ∀ a p, Z.v489398 ω a (δ p) = Z.v455516 ω I₀ (Function.update I₀ p a) :=
    fun a p => (w135205 a p).trans (w775088 _).symm
  set N := w536540 (fun p => δ p) fun w564880 : Fin ω.g × Fin Z.n => Z.v489398 ω w564880.1 (δ w564880.2)
  have hmem : ∀ u, u ∈ N ↔ ∀ a q, ∑ p, u p * δ p (Z.v489398 ω a (δ q)) = 0 :=
    fun u => ⟨fun h a q => h (a, q), fun h w564880 => h w564880.1 w564880.2⟩
  have hcomm : ∀ p q y, δ p (δ q y) = δ q (δ p y) := fun p q y => by
    have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D y)
      (v963597.w225164 w178376 hω w064593 δ w472162 p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v w573381 u hu
    rw [hmem] at w573381 hu ⊢
    exact w927910 Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.v489398 ω t (δ q)) hcomm
      (fun t p q => v963597.w278870 w178376 hω w064593 δ w472162 t p q) v u w573381 hu
  obtain ⟨m, e, σ, heN, w755944, w477261, w225853⟩ := w930660 (fun p => δ p) N hN
  have w487726 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.v489398 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s :=
    fun u hu => w477261 u ((hmem u).2 hu)
  have hfin := v963597.w199185 δ w775088 w107972 e σ (fun s => (hmem _).1 (heN s)) w755944 w487726
  obtain ⟨c, R, w609503, w819706⟩ :=
    w101522 fun I => w288557 (Z.v455516 ω I₀ I)
  have w441061 : (⨅ i, LinearMap.ker (w288557 (Z.v455516 ω I₀ (R i)))) =
      ⨅ I, LinearMap.ker (w288557 (Z.v455516 ω I₀ I)) := by
    apply le_antisymm <;> intro X hX <;>
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, w356308] at hX ⊢
    · exact w819706 X hX
    · exact fun i => hX (R i)
  obtain ⟨C, hC⟩ := w333515 Z.D
    (fun i => w288557 (Z.v455516 ω I₀ (R i))) w609503 (by rw [w441061, hfin])
  refine ⟨c, m, R, C, ?_, hC, fun X hX I => w819706 X hX I, fun P V hV w161318 => ?_⟩
  ·
    refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine w505944 _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (w288557 (Z.v455516 ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (v963597.w365680 I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact v963597.w189636 w178376 hω w064593 δ w472162 e σ w487726
      (fun u hu => w225853 u ((hmem u).2 hu)) P V
      (fun j => (v963597.w035462 δ w775088 w107972 (V j)).1 (hV j)) w161318

end w387988.w607049
