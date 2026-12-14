import P.M70816
import P.M66281
set_option autoImplicit false

namespace w675311.C
open MvPolynomial hiding funext
open NumberField IsDedekindDomain w341306 Module w675311.B
open w222120 in
theorem w234210 : w725441 → w295982 := by
  classical
  intro o
  have k := o.tov119115.tow566127.tow696729
  obtain ⟨w673381, w930378, w293067⟩ := o.w624103
  obtain ⟨cf, c₁, g1⟩ := o.w817062
  have ad := fun f g a b => ((o.w382273 f g).2 a b).1
  have cp := ad _ _ c₁ (ad _ _ w930378 ((o.w382273 _ _).2 (Computable.const 2) ((o.w382273 _ _).2 (ad _ _ w930378 (Computable.const 1)) Computable.id).2.2.1).2.1)
  obtain ⟨C, w591178, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, cf σ + (w673381 σ + 2 * (w673381 σ + 1) ^ σ) = C σ := ⟨_, cp, fun _ => rfl⟩
  refine ⟨C, w591178, fun σ N n d K _ _ S I hσ hI => ?_⟩
  obtain ⟨w942729, cut, gt, red⟩ := hI
  obtain ⟨w577489, w293067⟩ := w293067 σ
  replace g1 := g1 σ N (le_self_add.trans hσ) K
  replace hC := hC σ
  generalize w673381 σ = D at w577489 w293067 hC
  generalize cf σ = c at g1 hC
  generalize C σ = c' at hC ⊢
  have w857491 := Nat.pow_le_pow_right D.succ_pos (le_self_add.trans hσ)
  obtain ⟨-, D1, -⟩ := w881619.w225675 S
  obtain ⟨w674330, w399631⟩ := o.w927024.2 K
  have m₀ : w887255 n d 0 0 I := ⟨cut, w942729.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (w942729.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.w727006 N n K I).1 d 0 0 m₀).2.2 D ((le_add_self.trans hσ).trans w577489)
  obtain ⟨q, F, hF⟩ := w002935 I D
  have a := fun j => (hF _).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨T, hT⟩ := w124419 k a (w047973 k o.w891976 m₁ a fun f p => w395834 ((hF f).2 p)).2.1
  obtain ⟨S₀, h₀⟩ := w881619.v187697 T
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ g : GL (Fin N) K, (v ∉ S₀ → g = 1) ∧ (v ∉ S → P (N - (n + 1)) D (v.valuation K).valuationSubring (move g I)) := fun v => by
    by_cases m : v ∈ S₀ ∧ v ∉ S
    · obtain ⟨g, h⟩ := red v m.2
      have : IsDiscreteValuationRing (v.valuation K).valuationSubring := inferInstance
      obtain ⟨q, G, e⟩ := w002935 ((move g I).comap (map (v.valuation K).valuationSubring.subtype)) D
      exact ⟨g, fun h => (h m.1).elim, fun _ => ⟨q, G, fun j => (e _).1 (Submodule.subset_span ⟨j, rfl⟩),
        (w293067 N n d 0 0 K _ _ hσ ((k.w298628 N n 0 0 K I g).2 d m₀) h q G this e).1⟩⟩
    · exact ⟨1, fun _ => rfl, fun h => by rw [(k.move N K I 1).1]; exact hT _ (h₀ v fun s => m ⟨s, h⟩)⟩
  choose g w802905 w538570 using ch
  obtain ⟨γ, t, t0, w344057, ht⟩ := g1 S₀ g w802905
  obtain ⟨G, hG⟩ := w478572.v469795 (D := D) (c := c') ((Nat.mul_le_mul_left 2 w857491).trans (le_add_self.trans (le_add_self.trans hC.le))) (move γ I)
  have w504903 := ValuationSubring.mem_top (K := K)
  obtain ⟨G₀, rfl, e₀⟩ := hG ⊤
  have m₂ := (k.w298628 N n 0 0 K I γ).2 D m₁
  obtain ⟨e, -, f, pr⟩ := w047973 k o.w891976 m₂ (G := w910061 (⊤ : ValuationSubring K).subtype G₀)
    (fun j => ((e₀ _).1 (Submodule.subset_span ⟨j, rfl⟩)).imp id fun h => h.map _) fun f h => by
      obtain ⟨f, rfl⟩ := map_surjective (⊤ : ValuationSubring K).subtype (fun x => ⟨⟨x, w504903 x⟩, rfl⟩) f
      rw [((k.gen N _ _ G₀).2.2.2 K _).1]
      exact Ideal.mem_map_of_mem _ (w395834 ((e₀ f).2 ⟨h.1, h.2.of_map (ValuationSubring.subtype_injective _)⟩))
  obtain ⟨R, _, _, x, w583643, w627172, ge⟩ := o.w181810 N n D K _ _ f (pr _)
  refine ⟨D, le_self_add.trans (le_add_self.trans hC.le), γ, t, _, t0, w344057.trans ((o.w848280 c c' _ _ 0 _ _ finrank_pos D1).2.2.1 (le_self_add.trans hC.le) le_rfl le_rfl), e, m₂,
    ⟨f, R, _, _, x, w583643, w627172, ge, gt R _ (w511031 k e w583643)⟩, fun O u => ?_⟩
  obtain ⟨p1, w042049⟩ := w881619.v236714 _ u
  obtain ⟨G₁, b, e₁⟩ := hG O
  refine ⟨G₁, b, P.v301926 k (D := D) (I := move γ I) ?_ fun f h => w395834 ((e₁ f).2 h)⟩
  obtain rfl | ⟨v, rfl⟩ := w674330 O
  · exact (hT _ fun x _ => w504903 x).v481252 k fun _ _ => ⟨w504903 _, w504903 _⟩
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  rw [← mul_inv_cancel_left (g v) γ, ← (k.move N K I (g v)).2.2.1]
  refine (w538570 v fun m => w399631 S v m w042049).v481252 k fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact w881619.w215329 _ p1 (mm _ (ht v i j).2)
end w675311.C
