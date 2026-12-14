import P.M64048

noncomputable section
namespace w439130.v240138
open CategoryTheory AlgebraicGeometry w285463

namespace w151931

theorem v964276 {L : Type} [Field L] {C : Subring L} {x y : L} (h : w883243 C x) (h' : w883243 C y) :
    w883243 C (x / y) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem v220501 (h : w788348) {m : ℕ} (σ : v214822 m) : ∃ Φ : w903946, ∀ (F : Type) [Field F] (P : Pair F)
    (E : Type) [Field E] [NumberField E] [Algebra F E] (τ : P.v265048 E m),
    σ.v753664 E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = w461946 (τ.y j).v903378} →
      ∃ w, Φ.w749004 Φ.s Φ.r Φ.k m P w := by
  obtain ⟨S⟩ := h.w904476 σ.K σ.L m σ.Q σ.d 16 σ.A
  have con : GeometricallyConnected S.π := h.w050435 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨θ, c, l, hθ, w667821, hc⟩ := h.w531686 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨Z, z, f, hz, w368920, eqn, hf, supp⟩ := h.w646950 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨w649625, n, n', s, r, w063158⟩ := h.w719834 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) l
    (fun y => c y / f y) fun j hj b χ hχ y hy => by
      have := v964276 (hc j hj b χ hχ y hy) (hf j hj b χ hχ y hy)
      rwa [one_mul, div_div_div_comm, mul_div_assoc, ← map_div₀, div_div] at this
  refine ⟨⟨⟨⟨S.X.X, S.T.X, S.π, S.T.b, θ, hθ, c, w667821⟩, Z, z, f, eqn⟩, n, n', s, r, 16, w649625, by norm_num, w063158⟩, ?_⟩
  rintro F _ P E _ _ _ τ ⟨φ⟩
  obtain ⟨t, i, sq, hi⟩ := h.w805362 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) σ.j σ.mem E τ.C _ f φ hf
  obtain ⟨u, hu, hu'⟩ := w063158 ((τ.x.1 ≫ i) (IsLocalRing.closedPoint E))
  obtain ⟨a, ha⟩ := (v861911.w067306.w278950 _ E _ (τ.x.1 ≫ i) s).1.2 ⟨_, hu⟩
  obtain ⟨b, hb⟩ := (v861911.w067306.w278950 _ E _ (τ.x.1 ≫ i) r).1.2 ⟨_, hu'⟩
  refine ⟨_, E, _, inferInstance, _, τ, t, i, a, b, sq, ?_, ha, hb, rfl⟩
  obtain ⟨-, e, he⟩ := w049560.w878208 E τ.C
  rw [τ.divisor]
  refine Set.ext fun p => ((supp _).trans (hi p)).trans ⟨?_, ?_⟩
  · rintro ⟨O, ⟨j, hj⟩, hO⟩
    exact ⟨j, e.injective (Subtype.ext (ValuationSubring.toSubring_injective
      ((he _).1.trans (hj.symm.trans (hO.trans (he _).1.symm)))))⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(e _).1, ⟨j, (he _).1⟩, (he _).1⟩

end w151931

theorem w163696 (h : w788348) : w285463.v875870 := by
  intro g m hyp
  obtain ⟨N, σ, hσ⟩ := h.w630204 g m hyp
  choose Φ hΦ using fun i => w151931.v220501 h (σ i)
  refine ⟨N, Φ, fun F _ _ P hg hm => ?_⟩
  obtain ⟨M, _, _, _, y, e, inj, H⟩ := h.descend F P m hm
  obtain ⟨i, hi⟩ := hσ M y (e.trans hg) inj
  obtain ⟨E, _, _, _, τ, hτ⟩ := H _ hi
  exact ⟨i, hΦ i F P E τ hτ⟩

end w439130.v240138
