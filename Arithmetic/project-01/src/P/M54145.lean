import P.M99403
import P.M32536
set_option autoImplicit false

namespace w341306.w618655
open MvPolynomial NumberField IsDedekindDomain

theorem w619739.v952775 (w283160 : w899759) (c : ℕ) {c₁ r b b' P : ℕ} {D : ℝ} (r1 : 1 ≤ r) (D1 : 1 ≤ D) (w277002 : 0 < b) (w334803 : 0 < b') (P0 : 0 < P)
    (h : (b : ℝ) ≤ w236842 c₁ r D) (h' : (b' : ℝ) ≤ w236842 c₁ r D) : ∃ H : ℝ, 1 ≤ H ∧ w236842 c r ((b * b' * P : ℕ) * D) ≤ H ∧
      r * Real.log H ≤ (2 * r) ^ (c + c + (c₁ + c₁) + 4) * (1 + Real.log P + Real.log D) := by
  have w047994 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 P0
  have w778853 : 1 ≤ P * D := one_le_mul_of_one_le_of_one_le w047994 D1
  have ge : ∀ k, P * D ≤ w236842 k r (P * D) := fun k => (w283160 k 0 r r 0 _ 0 r1 w778853).1
  have mu : ∀ k k', w236842 k r (P * D) * w236842 k' r (P * D) ≤ w236842 (k + k' + 1) r (P * D) := fun k k' => (w283160 k k' r r 0 _ 0 r1 w778853).2.2.2.1
  have m : w236842 c₁ r D ≤ w236842 c₁ r (P * D) := (w283160 c₁ c₁ r r 0 D _ r1 D1).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) w047994)
  have a1 : (b : ℝ) * b' ≤ w236842 (c₁ + c₁ + 1) r (P * D) :=
    (mul_le_mul (h.trans m) (h'.trans m) b'.cast_nonneg (b.cast_nonneg.trans (h.trans m))).trans (mu _ _)
  have a2 : ((b * b' * P : ℕ) : ℝ) * D ≤ w236842 (c₁ + c₁ + 1 + 0 + 1) r (P * D) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact (mul_le_mul a1 (ge 0) (by linarith) (by linarith [ge (c₁ + c₁ + 1)])).trans (mu _ _)
  have w966260 : 1 ≤ ((b * b' * P : ℕ) : ℝ) * D := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos w277002 w334803) P0)) D1
  refine ⟨w236842 (c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1) r (P * D), w778853.trans (ge _), ((w283160 c c r r 0 _ _ r1 w966260).2.2.1 le_rfl le_rfl a2).trans
    ((w283160 c _ r r 1 _ 0 r1 w778853).2.2.2.2.2.2.1 (one_mul r).ge).1, (w283160 _ 0 r r 0 _ 0 r1 w778853).2.2.2.2.2.2.2.2.trans_eq ?_⟩
  rw [Real.log_mul (by linarith) (by linarith), ← add_assoc (1 : ℝ), show c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1 + 1 = c + c + (c₁ + c₁) + 4 by ring]

theorem w211442 : w087046 → w899759 → w629461 → w711768 → w996879 → w625984 → w144199 → w088940 → w370456 → w321121 := by
  classical
  intro w292559 w655891 el w582664 gi w281353 sh ⟨cg, w835748, w733344⟩ ⟨cm, km, w845128⟩
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((w292559 f g).2 h h').1
  refine ⟨fun σ => cm σ + cm σ + (cg σ + cg σ) + 4, ad (ad (ad km km) (ad w835748 w835748)) (.const 4), fun n d d3 K _ _ S F hF w779923 => ?_⟩
  obtain ⟨e⟩ := el n d
  have g1 := w733344 (n + d) n (Nat.le_add_right n d)
  have g2 := w733344 (n + d) 1 (by omega)
  have hc := w845128 (n + d) n (Nat.le_add_right n d) d (Nat.le_add_left d n) d3
  obtain ⟨P0, D1, w794754⟩ := w881619.w225675 S
  obtain ⟨w674330, w399631⟩ := w281353.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (w281353.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := w674330 O
      · exact ValuationSubring.mem_top _
      · exact (w399631 S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (w881619.w033074 q)
  have w350296 : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (w582664 n K F).1]
  have w942729 : ∀ (α : Kˣ) (γ : GL (Fin n) K), w209013 (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := w779923 v₀ n0
    rw [w881619.v248192 w582664 F a α g γ, ← q]
    exact w881619.w105508 (Units.isUnit _) ((w582664 n K _).2.2.2.2.1 _ (((w582664 n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, w110838⟩ := e.ne K F d0 hF (w350296 ▸ w942729 1 1)
  obtain ⟨S₀, h₀⟩ := w881619.v187697 (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → w966096 (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := w779923 v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [w350296]
      exact (gi n d e K _ F hF (w881619.v791575 _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, w881619.v791575 _ w110838 k.1 k.2.1⟩
  choose a g w802905 w538570 using ch
  obtain ⟨s, hs⟩ := w881619.w443571 K
  obtain ⟨γ, b, w277002, w283160, hb⟩ := g1 K S₀ g fun v m => (w802905 v m).2
  obtain ⟨γ', b', w334803, bl', hb'⟩ := g2 K S₀ (fun v => s (a v)) fun v m => (congrArg s (w802905 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((w582664 n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos w277002 w334803) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := w674330 O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        w881619.v791575 _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (w942729 α γ)).imp fun _ => t _⟩
    obtain ⟨u, w991243⟩ := w881619.v236714 _ o
    obtain ⟨u1, w780697⟩ := w881619.v236714 _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [w881619.v248192 w582664 F (a v) α (g v) γ]
    refine w881619.move w582664 _ (w881619.v791575 _ (Units.ne_zero _) (mm _ w.1) (w881619.w215329 _ w780697 (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (w538570 v fun m => w399631 S v m w991243)
    rw [mul_inv_rev, inv_inv]
    exact w881619.w215329 _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, w478572⟩ := w619739.v952775 w655891 (cm (n + d)) Module.finrank_pos D1 w277002 w334803 P0 w283160 bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [w881619.w235474, (w582664 n K F).2.1] at y
  rw [v966035, ← w794754]
  exact y.trans w478572

end w341306.w618655
