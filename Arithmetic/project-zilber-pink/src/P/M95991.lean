import P.M54428

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988.w854751
open w581521 w581521.L w581521.N.w931005 Matrix K
open w810138 (w163463)
variable {D : w063846} {R : ℕ} (s : w224615 D R) {w : w295602 D.n ℝ} {G : w427199 D.n ℤ}
include s
open w964983.G in
theorem w466165 (t : w418446 D w) (g : w467740 R G (N.A.ev w 2)) : ∃ π : Fin 5 → w427199 D.n ℚ, (∀ i, w599178 (A 60 R) (π i)) ∧
    (∀ u, w729349 u ∈ N.A.ev w 2 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.v463352 D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  obtain ⟨x, -, t, -⟩ := t
  have := v783589.w175094.w975141 s.1
  have : w387423 (w975141 s.1) D 0 := ⟨s⟩
  have : ∀ i j, w219439 (w975141 s.1) (G i j).natAbs 0 := fun i j => .v146156 (g.1 i j)
  have W : ∀ u, u ∈ w654877 D.L ((2 : ℝ)⁻¹ • w) 1 ↔ u ∈ N.A.ev w 2 := fun u => by
    rw [w719129, N.A.w484307, w758509, smul_mulVec, one_smul, inv_smul_eq_iff₀ two_ne_zero]; rfl
  generalize (2 : ℝ)⁻¹ • w = h at t W
  obtain ⟨u, hu⟩ : ∃ u : Fin D.n → w295602 D.n ℚ, u = fun j i => (G i j : ℚ) := ⟨_, rfl⟩
  have : K.w779472 ℚ (w975141 s.1) u 9 := ⟨hu ▸ K.v015092 (w975141 s.1) 9⟩
  have u1 : ∀ v, w163463 G *ᵥ v = ∑ j, v j • w729349 (u j) := fun v => funext fun i => by
    simp [hu, w163463, w729349, mulVec, dotProduct, mul_comm]
  have w780697 : ∀ j, w729349 (u j) ∈ w654877 D.L h 1 := fun j => (W _).2 ((g.2 _).2 ⟨Pi.single j 1, by simp [u1, Pi.single_apply]⟩)
  have k : ∀ z : Fin D.n × Fin D.n → ℚ, (∀ p : Fin D.n × Fin D.n, (fun q : Fin D.n × Fin D.n => (ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) ⬝ᵥ z +
      u p.1 p.2 = 0) ↔ ∀ j, ad D.L ℚ (u j) *ᵥ ∑ i, ad D.L ℚ (u i) *ᵥ (fun l => z (i, l)) = -u j := fun z => by
    simp only [funext_iff, Prod.forall, mulVec_sum, mulVec_mulVec]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.neg_apply, add_eq_zero_iff_eq_neg]
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  obtain ⟨p, hp, m, -, -, e1⟩ := t.v153280
  obtain ⟨v, rfl⟩ := (g.2 p).1 ((W p).1 hp)
  have m1 : ∀ p q : Fin D.n × Fin D.n, w123946 (A 28 R) ((ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) := fun p q => v599770 (w975141 s.1) 28
  have w066881 : ∀ p : Fin D.n × Fin D.n, w123946 (A 28 R) (u p.1 p.2) := fun p => v599770 (w975141 s.1) 28
  obtain ⟨z, w617143, w020316⟩ := w333840 (w693945.w641148 (j := 28) s.1) (o097893 (w975141 s.1) _ 28) m1 w066881 (z := fun q => φ (2 * v q.1 * m q.2)) ((k _).2 fun j => by
      have a : φ ∘ h = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => φ (2 * v i * m l) := by
        rw [e1, u1, w963047, sum_mulVec, Finset.smul_sum]
        refine (map_sum (φ.compLeft _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [w758509, smul_mulVec, smul_smul, ← mulVec_smul, w691207]
        exact w717446 φ _ _
      rw [← a, w605519, ← w194913, w719129.1 (w780697 j), one_smul]
      exact congrArg _ (funext fun i => LinearMap.congr_fun e _))
  rw [k] at w617143
  have : K.w779472 ℚ (w975141 s.1) z 29 := ⟨fun q => w060607.w758391 (w020316 q.1) w693945.w400815.le⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => z (i, l) := ⟨_, rfl⟩
  have : K.w779472 ℚ (w975141 s.1) X 39 := ⟨hX ▸ K.v015092 (w975141 s.1) 39⟩
  obtain ⟨π, a, b, c⟩ := w160348 t (X := X) (by
    rw [hX, show w729349 _ = _ from map_sum ((Algebra.linearMap ℚ ℝ).compLeft _) _ _]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, w780697 i, _, (w412362 _ _).symm⟩) fun y m => by
      obtain ⟨v, rfl⟩ := (g.2 y).1 ((W y).1 m)
      rw [u1, mulVec_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul, w412362, w605519, hX, w617143, neg_neg]
  have : ∀ i, K.w779472 ℚ (w975141 s.1) (v253188 i) 9 := fun i => ⟨by unfold v253188; exact K.v015092 (w975141 s.1) 9⟩
  have d : w580425 (A 55 R) fun E : Fin 5 → w427199 D.n ℝ => ∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (w729349 X) * E i = (v253188 i : ℝ) • E i := w946645 (w975141 s.1) 55
  replace d := ((w577477 (w693945.w641148 s.1) (o097893 (w975141 s.1) _ 55) d ((a _).2 rfl)).2
    (Set.Subsingleton.countable fun _ p _ q => ((a _).1 p).trans ((a _).1 q).symm)).1
  exact ⟨π, fun i p q => v343061 (d (i, p, q, ())), fun y m => b y ((W _).2 m), c⟩

end w399838.w276988.w854751
