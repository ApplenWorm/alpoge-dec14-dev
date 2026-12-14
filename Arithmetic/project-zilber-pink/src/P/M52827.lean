import P.M83538

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open IntermediateField

theorem w288477 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ K, σ a = a := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun σ h a ha => ?_⟩
  exact DFunLike.congr_fun (algHom_ext_of_eq_adjoin ℚ hz.symm (φ₁ := (σ.toRingHom.toRatAlgHom.comp K.val).comp (val ⊤))
    (φ₂ := K.val.comp (val ⊤)) fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h) ⟨⟨a, ha⟩, mem_top⟩
theorem Loc.v269580 {p : ℕ} (e : Loc p) {x : ℂ} : e.w.V.valuation x < 1 ↔ e.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (e.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.w285451]
theorem w233055 (S : w911996) (mod : w933418.w235818 S) (all : w933418.w588762 S) (w641148 : w933418.w710439) (w644784 : w460388) (w763651 : w937554) : w007045 S := fun D w996693 => by
  obtain ⟨𝔱, b⟩ := w641148 D w996693
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, h1, h2, h3, h4, w080042, h5, w911673, h7, N₂, w570428, w376869⟩ := mod D _ 𝔱 b 1 one_pos
  obtain ⟨N₁, w004267, w754179⟩ := all D D
  haveI := h7.fin.2.1
  obtain ⟨-, l₀, H₀, P₀, w457948⟩ := w763651 D 𝔱 w996693 b
  haveI : FiniteDimensional ℚ (adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (w457948.2.2.1 _ _).isIntegral)
  obtain ⟨ζ, w617143, w209388⟩ := w288477 (K ⊔ adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2))
  have w020316 := fun σ h a (ha : a ∈ K) => w209388 σ h a ((le_sup_left : K ≤ _) ha)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, w911673, h7⟩, l₀, H₀, P₀, w457948⟩, N₀ + N₁ + N₂, ζ, w617143, fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', w423014, w, w285451, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := w644784.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', w423014, w, w285451, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (w376869 p (fun e => (Nat.le_of_dvd w570428 e).not_gt (by omega)) w).2 fun a ha w573381 => e.v269580.2 (by
    have := (v'.fr a).2 ((w285451 a).1 w573381)
    rwa [w020316 _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(w644784.2 p e).2.2.1.2, v', w423014, w285451⟩
  have a := (w754179 p hp.out (fun e => (Nat.le_of_dvd w004267 e).not_gt (by omega)) w).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, w911673, h7⟩, l₀, H₀, P₀, w457948, δ, 𝒜, Φ, ⟨n0, w020316 _ hz, fun i j =>
    w209388 _ hz _ ((le_sup_right : _ ≤ K ⊔ _) (subset_adjoin _ _ ⟨(i, j), rfl⟩))⟩, sp, cr, a.1, a.2, w080042⟩, rfl, rfl⟩

end w581521.w380013
