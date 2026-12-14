import P.M17918
import P.M71501
import P.M76445

set_option autoImplicit false
noncomputable section
open MvPolynomial w341306 w341306.w618655 w675311.E w675311.B
open Filter hiding map

namespace w675311.C

theorem w081573 : w725441 → w557887 → w724312 → w356168 → w871199 → w276790 → w268638 → w217398 →
    E.v875870 w954975 := by
  rintro o fb w648733 ii cc w130284 bi w072722 ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, w568591 (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, w107962 k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ w721095 n d a e G ∧ w960028 (w536605 y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have w942729 := (o.w029661 N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ w942729).2 h2
  have fa : w128340 n d 0 0 G := ⟨hG, w942729, 0, (o.w663973 N d ℂ _ G hG n 0 0 0 hN w942729).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := w341306.w618655.w182288.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → w536605 (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O w702372 l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, w702372, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := w933254.v105279 (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := w933254.lift (K := K)
  have f₀ := w933254.w002935 o.w911034 _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.w181810 N n d K _ G₀ f₀ (w933254.v780494 o.field o.gen φ _ (by rwa [w933254.w128421, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.w689634 N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := w933254.v042171 (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.w676138 ℂ R₂ (o.w689634 N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, w674330, w399631, w514551, w532452⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (w648733 N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  have c1 := cc _ K p m z τ π top w674330 w399631 fun O hO => by
    have h := w532452 O hO
    rwa [show {u | (∀ i, z i ∈ O) ∧ w206144 (N - (n + 1)) O G₀ → O.valuation u = 1} =
      {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
        (w072722.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
  have c2 := bi N n d p _ K R₁ _ φ z τ (w910061 _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) w514551
  rw [w933254.w128421, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨w456038, w475049⟩, w303567⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, w303567, _, (w130284 _ K ℂ _ E k p z _).2 ⟨τ, rfl, w456038 E⟩, w475049⟩⟩

end w675311.C
