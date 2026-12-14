import P.M70313
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w707423 : w775438 := by
  intro hO w418712 w437969 w664639 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G A w w' M₁ M₂ N₁ N₂ h1 h2 h3 h4
  have := hx.closed
  obtain ⟨⟨o, w472461⟩, ⟨o', w955860⟩⟩ := hO 2
  obtain ⟨f1, w884009, w980409⟩ := Submodule.exists_le_ker_of_notMem h2.1
  obtain ⟨w085608, w861894, w605537⟩ := Submodule.exists_le_ker_of_notMem h1.1
  have w036582 : ∀ a ∈ A, f1 a = 0 := fun a ha => w980409 (Submodule.mem_sup_left ha)
  have w921061 : f1 w = 0 := w980409 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have w319232 : ∀ a ∈ A, w085608 a = 0 := fun a ha => w605537 ha
  let g1 : W →ₗ[K] K := (f1 w')⁻¹ • f1
  let w586492 : W →ₗ[K] K := (w085608 w)⁻¹ • w085608 - ((w085608 w)⁻¹ * w085608 w') • g1
  have hg1 : ∀ v, g1 v = (f1 w')⁻¹ * f1 v := fun v => rfl
  have hg0 : ∀ v, w586492 v = (w085608 w)⁻¹ * w085608 v - ((w085608 w)⁻¹ * w085608 w') * g1 v := fun v => rfl
  have w597821 : ∀ a ∈ A, g1 a = 0 := fun a ha => by rw [hg1, w036582 a ha, mul_zero]
  have w541986 : ∀ a ∈ A, w586492 a = 0 := fun a ha => by rw [hg0, w319232 a ha, w597821 a ha]; ring
  have w193549 : g1 w = 0 := by rw [hg1, w921061, mul_zero]
  have w962520 : g1 w' = 1 := by rw [hg1, inv_mul_cancel₀ w884009]
  have w890582 : w586492 w = 1 := by rw [hg0, w193549, inv_mul_cancel₀ w861894]; ring
  have w852917 : w586492 w' = 0 := by rw [hg0, w962520]; ring
  let π : W →ₗ[K] (Fin 2 → K) := LinearMap.pi ![w586492, g1]
  let e := Pi.basisFun K (Fin 2)
  have w291169 : ∀ a ∈ A, π a = 0 := fun a ha => by
    funext i; fin_cases i <;> simp [π, w541986 a ha, w597821 a ha]
  have w760032 : π w = e 0 := by funext i; fin_cases i <;> simp [π, e, w890582, w193549]
  have w590694 : π w' = e 1 := by funext i; fin_cases i <;> simp [π, e, w852917, w962520]
  have w793743 : A.map π = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ ⟨a, ha, h⟩ => h ▸ w291169 a ha
  have w983627 : (A ⊔ K ∙ w).map π = K ∙ e 0 := by
    rw [Submodule.map_sup, w793743, bot_sup_eq, Submodule.map_span, Set.image_singleton, w760032]
  have w349379 : (A ⊔ K ∙ w').map π = K ∙ e 1 := by
    rw [Submodule.map_sup, w793743, bot_sup_eq, Submodule.map_span, Set.image_singleton, w590694]
  set A' := A ⊔ K ∙ w ⊔ K ∙ w' with hA'
  have w188998 : A ≤ A' := le_sup_left.trans le_sup_left
  have w575001 : w ∈ A' := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have w391841 : w' ∈ A' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w')
  have w760379 : A ⊔ K ∙ w ≤ A' := le_sup_left
  have w903876 : A ⊔ K ∙ w' ≤ A' := sup_le w188998 le_sup_right
  have w441061 : A' ⊓ LinearMap.ker π ≤ A := by
    intro v w573381
    have w961853 := LinearMap.mem_ker.mp w573381.2
    obtain ⟨y, hy, z', hz', rfl⟩ := Submodule.mem_sup.mp w573381.1
    obtain ⟨w253539, hy0, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨s', rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have e0 := congrFun w961853 0
    have e1 := congrFun w961853 1
    simp [π, w541986 w253539 hy0, w597821 w253539 hy0, w890582, w852917, w193549, w962520] at e0 e1
    subst e0 e1
    simpa using hy0
  have hk : ∀ A₁, A ≤ A₁ → A' ⊓ LinearMap.ker π ≤ A₁ := fun A₁ h => w441061.trans h
  obtain ⟨G', E, -, w424931⟩ := w418712 L Ω K t x ht hx W (Fin 2 → K) G A' π
  have s1 := (w424931 A w w575001 M₁ (hk A le_rfl) w188998).mp h1
  have s2 := (w424931 _ w' w391841 M₂ (hk _ le_sup_left) w760379).mp h2
  have w624511 := (w424931 A w' w391841 N₁ (hk A le_rfl) w188998).mp h3
  have w886459 := (w424931 _ w w575001 N₂ (hk _ le_sup_left) w903876).mp h4
  rw [w793743, w760032] at s1
  rw [w983627, w590694] at s2
  rw [w793743, w590694] at w624511
  rw [w349379, w760032] at w886459
  have w330225 : {j | w790937 o j (0 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [w472461]
  have w627721 : {j | w790937 o j (1 : Fin 2)} = {0} := by ext j; fin_cases j <;> simp [w472461]
  have w218757 : {j | w790937 o' j (1 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [w955860]
  have w143531 : {j | w790937 o' j (0 : Fin 2)} = {1} := by ext j; fin_cases j <;> simp [w955860]
  have hc : v887503 L Ω o G' e ![M₁ + E, M₂ + E] := by
    intro i; fin_cases i
    · show v155653 L Ω G' (Submodule.span K (e '' {j | w790937 o j 0})) (e 0) (M₁ + E)
      rw [w330225, Set.image_empty, Submodule.span_empty]; exact s1
    · show v155653 L Ω G' (Submodule.span K (e '' {j | w790937 o j 1})) (e 1) (M₂ + E)
      rw [w627721, Set.image_singleton]; exact s2
  have hc' : v887503 L Ω o' G' e ![N₂ + E, N₁ + E] := by
    intro i; fin_cases i
    · show v155653 L Ω G' (Submodule.span K (e '' {j | w790937 o' j 0})) (e 0) (N₂ + E)
      rw [w143531, Set.image_singleton]; exact w886459
    · show v155653 L Ω G' (Submodule.span K (e '' {j | w790937 o' j 1})) (e 1) (N₁ + E)
      rw [w218757, Set.image_empty, Submodule.span_empty]; exact w624511
  have hd := w437969 L Ω K t x ht hx (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have hw1 := w664639 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have w503105 := w664639 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o' G' e _ hc' o _ hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hd hw1 w503105
  have hS : w694117 L Ω (M₁ + M₂) (N₁ + N₂) := fun V hV => by
    have h := hd V hV
    rw [show M₁ + E + (M₂ + E) = (M₁ + M₂) + (E + E) by abel,
      show N₂ + E + (N₁ + E) = (N₁ + N₂) + (E + E) by abel, w962835 (M₁ + M₂), w962835 (N₁ + N₂)] at h
    exact mul_right_cancel₀ (w781220 _ V) h
  refine ⟨hS, ?_⟩
  have hX : B (M₁ + M₂) E = B (N₁ + N₂) E := w900565.both hB hS.v957874 w900565.rfl
  simp only [map_add, LinearMap.add_apply] at hw1 w503105 hX
  rw [hB.symm E M₁, hB.symm E M₂, hB.symm E N₁, hB.symm E N₂] at hw1 w503105
  linarith

end w439130.w893729.w657597
