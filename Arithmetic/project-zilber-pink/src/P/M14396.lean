import P.M62117
import P.M14176
import P.M77392

set_option autoImplicit false
namespace w399838.w561525.w337339
open w399838.K Filter Topology

theorem w400815 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem v957874 : w013658 := fun _ _ _ _ _ _ p0 p1 v w464246 e =>
  ⟨fun h => (w263977 p0 p1 v w464246 e 0 (by rw [h, map_one, pow_zero])).mono fun _ u => by simpa using u,
    fun h => (w263977 p0 p1 v w464246 e 1 (by rw [h, pow_one])).mono fun _ u => by simpa using u⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem w342455 {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {x} (b : w524132 R) (l : Fintype.card σ ≤ R) (h : w671894 R S) (s : S x)
    (i : ∀ᶠ y in 𝓝[≠] x, ¬ S y) : w436018 ℂ (A 5 R) x := fun j => by
  have : w219439 (w407511 b) (Fintype.card σ) 0 := ⟨l⟩
  have := (w673381.v376620 (s := w407511 b) h).v054026.comp
  have d : w580425 (A 1 R) fun p : Unit × (σ → ℂ) => S p.2 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y, S y → (∀ i, ‖y i - p.2 i‖ ≤ ε) → y = p.2 := w078961 b
  have c : v811181 ℝ (σ → ℂ) ≤ A 1 R := w294069 b _
  have r : w816339 ℝ (A 2 (A 1 R)) () x := ((v783589.w352129 Unit _ _ ((w975141 b).w774495 1) (Nat.zero_le _) c _ d () () x ⟨s, w440554.1 i⟩).2 (by simpa only [w440554] using w361913 S)).1
  rw [w400815] at r
  have t : w436018 ℝ (A 1 (A 3 R)) x := v783589.w761550.2.1 Unit _ _ ((w975141 b).w774495 3) (Nat.zero_le _) (c.trans ((w975141 b).up (i := 1) (j := 3))) _ _ (·.elim) r
  rw [w400815] at t
  exact w400815 1 4 R ▸ (v783589.w761550.2.2 _ (x j.1) ((w975141 b).w774495 4)).2 fun k => t (j.1, k)
theorem v939934 : w007594 := fun _ _ _ _ _ b l h s i j => w060607.w758391 (w342455 b l h s i j) ((w975141 b).up (i := 5) (j := 15))

end w399838.w561525.w337339
