module
public import P.M01572

@[expose] public section

noncomputable section
namespace w387988.w897473

private lemma w191448 {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : v100803 R M L)
    {a : R} {ρ : ℝ} {l : ℕ} (ha : a ∈ S.V 0 ρ l) (p : ℕ) : a ^ p ∈ S.V 0 (p * ρ) (p * l) := by
  induction p with
  | zero => simpa using S.one_mem
  | succ p ih =>
    have h := S.mul_mem 0 0 (p * ρ) ρ (p * l) l (a ^ p) a ih ha
    rw [add_zero] at h
    rw [pow_succ]
    convert h using 2 <;> push_cast <;> ring

theorem w609965 : w816828 := by
  intro _ hc F M J A _ _ _ L S wt u H ρ l n p hcard hcoeff β
  obtain ⟨S', -, -, w660186, hout⟩ := hc F M L S n J wt
  have hmem : w578634 u H ∈ S'.V 0 ρ (l + n) :=
    w660186 0 ρ l (w578634 u H) (fun β => by simpa using hcoeff β) hcard
  have w462571 : w578634 u (H ^ p) ∈ S'.V 0 (p * ρ) (p * (l + n)) := by
    simpa [w578634, map_pow] using w191448 S' hmem p
  simpa using hout 0 (p * ρ) (p * (l + n)) (w578634 u (H ^ p)) w462571 β

end w387988.w897473
