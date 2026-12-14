import P.M68760
set_option autoImplicit false

open w439130.w611278 w439130.w611278.Dual w439130.w611278.w681870 w249175.P.w868034
open scoped ENNReal NNReal Classical

theorem w249175.P.w447999 (w702451 : w249175.w210925) (am : w439130.w611278.Dual.w296189) (w204465 : w439130.w611278.Dual.w325476) (sh : w439130.w611278.Dual.w658287) (w110838 : w439130.w611278.Dual.w241710) (al : w439130.w611278.Dual.w282408)
    (w085426 : w439130.w611278.Dual.w202453) (sl : w439130.w611278.Dual.w541035) (cl : w439130.w611278.Dual.w875126) (cp : w439130.w611278.Dual.v687229) (w871141 : w439130.w611278.Dual.w736610) (w344057 : w439130.w611278.Dual.w195734)
    (w962180 : w439130.w611278.Dual.v469580) (w499190 : w249175.P.w868034.w143928) : w249175.w289329 := by
  obtain ⟨R, M₂, C₂, w942729, hR⟩ := w499190
  intro K _ A m c s w586492 H w636601 ω reg
  obtain ⟨w669257, w279498, w583508, w494532⟩ := hR A.dim
  have w774495 : ((C₂ (8 * A.dim) (R A.dim) + 1 : ℕ) : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_le.2 (w641148 w586492 w494532)
  clear w494532 hR
  generalize ack 31 A.dim = B at w774495 ⊢
  have nb := w702451 _ s.e s.W s.κ s.ε s.θ s.w457948 _ H w669257 w279498 w636601
  letI : Algebra w687479 ℂ := s.e.toAlgebra
  have g1 : 0 < A.dim := Nat.pos_of_ne_zero w586492
  have w698502 : w208862 s.X.Ω := am _ _ _ s.ε _ s.X.w457948
  have w841399 : w208862 s.W := am _ _ _ s.ε _ s.w457948
  obtain ⟨n, u, n0, hu, hk⟩ := w204465 K s.M A s.ε _ s.X s.π s.un.w774495
  obtain ⟨T, hT⟩ := sh _ s.l s.X.Ω s.W s.π.ker s.φ u.ker s.X.w457948.sg s.un.sg s.un.iso s.un.w069986 s.w381272 hu.low hk
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, d, w456038, w475049, w303567, w824431, w353047, d0, w629055, w839076⟩ := w962180 _ n _ w669257 K A _ _ u s.W T g1 n0 w279498 w698502 w841399 hu hT
  obtain ⟨L, _, _, b, y, F', _, _, ρ, ψ', t1, t2, w823203, w748634, w874698, w673434, -⟩ := w344057 _ _ w669257 s.W w279498 w841399 Ψ x' w303567 (Nat.mul_pos (by omega) g1) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ', rfl⟩ := w673434 (Finset.mem_insert_self _ _)
  choose z hz using fun j => w673434 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ j)))
  obtain rfl : ψ' ∘ z = x₁ := funext hz
  obtain ⟨⟨m', rfl, e⟩, -⟩ := (al L _ _).2 φ' z ((w085426 L _ Ψ b ψ' w874698 _ φ' z).1.2 w824431.1) fun h => w824431.2.1 (by rw [h, map_zero])
  obtain rfl : (fun j => (m'.coord j).1) = z := funext e
  have a' := (v447657 al w085426 w874698 m').2
  have r' : m'.v703907 := fun σ => by
    obtain ⟨τ, rfl⟩ := (sl L b).2.2.1 σ
    rw [← a']
    exact w824431.2.2 τ
  have w582664 := (w942729 _).2 _ w669257 w583508 s.W w841399.1 L _ y t1 t2 w823203 F' ρ w748634 m' r' (w871141 L _ Ψ b ψ' w874698 _ m' w353047)
  have hb := nb L _ y t1
  have h0 : 0 ≤ 2 * Height.logHeight y / Module.finrank ℚ L := div_nonneg (mul_nonneg zero_le_two (Height.logHeight_nonneg y)) (Nat.cast_nonneg _)
  obtain ⟨w330351, w069167⟩ := v447657 al w085426 w456038 ω
  have n1 : ψ ω.coeff ≠ 0 := (map_ne_zero ψ).2 (v130047 ω)
  obtain ⟨f, w160708⟩ := (w475049.2.2 _ _).1 ⟨w330351, n1, fun σ => by rw [w069167]; exact reg _⟩
  have w975834 := fun σ => (w069167 σ).symm.trans ((w475049.2.2 _ _).2 f w330351 n1 w160708 σ)
  have w085608 : f ≠ 0 := fun h => (reg _).1.ne' ((w975834 s.e).trans (by rw [h]; simp))
  refine mono ?_ (cp K _ F _ ψ w456038 L _ Ψ b ψ' w874698 _ _ 8 ω m' (f ^ 8 * d) _ (by omega) (mul_ne_zero (pow_ne_zero _ w085608) d0) reg r'
    (w871141 K _ F _ ψ w456038 _ ω (cl.1 F F (AlgHom.id _ _) _ φ₀ x₀ _ _ f w475049.2.1 w160708)) (fun p => ?_) (fun σ => ?_) w582664)
  · push_cast at w774495 ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (C₂ (8 * A.dim) (R A.dim))]
  · have e1 : w922246 p (ψ ω.coeff) (fun j => ψ (ω.coord j)) = p.v f * w922246 p φ₀ x₀ :=
      Eq.trans (by simp only [w922246, w160708]) ((w110838 F F p _ φ₀ x₀).1 f w085608)
    rw [e1, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_assoc]
    exact mul_le_mul' le_rfl (w629055 p)
  · rw [w975834, ← a', map_mul, map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_pow, mul_assoc, pow_right_comm]
    exact mul_le_mul' le_rfl (w839076 σ)
