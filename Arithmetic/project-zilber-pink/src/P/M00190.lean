import P.M73849

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w441269.S
open Matrix Complex w581521.L w581521.LT.M
open W (w039537 w093127 w137743 w997872)
open w926680 (w871141 w373212 w697109)
open LT.A (w509195 v921748)
open Top.U (w972854 w246276)
variable {D : w063846} {J : w295602 D.n ℝ} {E : w559729} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : w509195 → ι → ℤ}
  {𝔪 : Submodule ℂ (w892880 ι)} {ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ}
  {z : w427199 m ℝ} {n : w509195 → ℤ} {K : w032377 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : w509195 → w892880 ι} {c : w427199 m ℂ}

theorem w672079 (U : Finset ι) : v424999 Uᶜ = 1 - v424999 U := by
  rw [v424999, v424999, ← diagonal_one, diagonal_sub]; congr; funext p; by_cases d : p ∈ U <;> simp [d]
theorem w869750 (U : Finset ι) : (v424999 U).rank = U.card := by
  classical
  rw [v424999, rank_diagonal]; simp
theorem w975925 (σ : w509195) (Y : w892880 ι) : (v388347 σ Y).rank = Y.rank := w112382 σ.toRingHom Y
theorem v117186 (k : w613442 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {G G' : w892880 ι} (i : G * G' = 1) {U : Finset ι} {t e} {g : w427199 D.n ℝ}
    {A : w427199 m ℝ} (b : ∀ x, ρ (w871141 t *ᵥ x) * (G * w514042 U * G') = G * w514042 U * G' * ρ x) (r : w987681 β (G * v424999 U * G') e)
    (o : g * w093127 t = w093127 t * g ∧ IsUnit A ∧ A * w093127 a = w093127 a * A ∧ ∀ j, A * w093127 (ϱ j) = (∑ l, g l j • w093127 (ϱ l)) * A) :
    ∃ X X', Q β X (v708981 A) ∧ Q β X' (v708981 A⁻¹) ∧ ∀ σ, X' σ * X σ = 1 ∧ ∃ V, (V = U ∨ (V = Uᶜ ∧ V.card = U.card)) ∧
      X σ * v388347 σ (G * v424999 U * G') = v388347 σ (G * v424999 V * G') * X σ ∧ v388347 σ (G * v424999 U * G') * X' σ = X' σ * v388347 σ (G * v424999 V * G') := by
  obtain ⟨w802905, w538570, w179563, w413218⟩ := o
  have i' := mul_eq_one_comm.1 i
  have u := congrArg v708981 (nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 w538570))
  replace w802905 := congrArg v708981 w802905
  replace w179563 := congrArg v708981 w179563
  simp only [map_mul, map_one, w779682] at u w802905 w179563
  have u' := mul_eq_one_comm.1 u
  have v : ∀ x, v708981 A * w373212 ϱ x = w373212 ϱ (v708981 g *ᵥ x) * v708981 A := fun x => by
    have := fun j => congrArg v708981 (w413218 j)
    simp only [map_mul, w779682, w256543 fun l => g l _] at this
    simp only [w373212, Finset.mul_sum, mul_smul_comm, this, ← smul_mul_assoc, ← Finset.sum_mul, Finset.smul_sum, smul_smul, mulVec,
      dotProduct, Finset.sum_smul, mul_comm (x _)]
    rw [Finset.sum_comm]; rfl
  generalize v708981 A⁻¹ = B', v708981 A = B at u u' v w179563
  obtain ⟨X, q⟩ := k.w729349 w179563
  obtain ⟨X', q'⟩ := k.w729349 (c := B') (by linear_combination (norm := noncomm_ring) u * w871141 a * B' - B' * w871141 a * u' - B' * w179563 * B')
  have w : G * w514042 U * G' = 1 - (G * v424999 U * G' + G * v424999 U * G') := by 
    rw [w727561, mul_sub, sub_mul, mul_one, i, mul_add, add_mul]
  have pp : ∀ σ, v388347 σ (G * v424999 U * G') * v388347 σ (G * v424999 U * G') = v388347 σ (G * v424999 U * G') := fun σ => by
    rw [← map_mul, mul_assoc, ← mul_assoc G', ← mul_assoc G', i', one_mul, ← mul_assoc, mul_assoc G, w769761]
  have w745872 : Q β (fun σ => v388347 σ (G * v424999 U * G')) (w871141 e) := Q.v343061 r
  have w020806 := Q.v122109.v121055 (w745872.add w745872)
  have t2 := k.f.ext (w020806.mul w020806) .v122109 fun σ => by linear_combination (norm := noncomm_ring) pp σ + pp σ + pp σ + pp σ
  have w370229 := fun x => k.f.ext ((k.w343542 (w871141 t *ᵥ x)).mul w020806) (w020806.mul (k.w343542 x)) fun σ => by
    have := congrArg (v388347 σ) (b (σ.symm ∘ x))
    rwa [w, map_mul, map_mul, map_sub, map_add, map_one, ← w374940] at this
  generalize 1 - (w871141 e + w871141 e) = T at w020806 t2 w370229
  refine ⟨X, X', q, q', fun σ => ?_⟩
  have y := k.f.inj (q'.mul q) .v122109 u σ
  obtain ⟨l, hl⟩ := k.w480093 (((w020806.mul q').mul w020806).mul q) (fun x => by
    have := w370229 (v708981 g *ᵥ x)
    rw [mulVec_mulVec, ← w802905, ← mulVec_mulVec] at this
    have s : B' * w373212 ϱ (v708981 g *ᵥ w871141 t *ᵥ x) = w373212 ϱ (w871141 t *ᵥ x) * B' := by
      linear_combination (norm := noncomm_ring) u * w373212 ϱ (w871141 t *ᵥ x) * B' - B' * w373212 ϱ (v708981 g *ᵥ w871141 t *ᵥ x) * u' - B' * v _ * B'
    have s' : T * w373212 ϱ (w871141 t *ᵥ x) = w373212 ϱ x * T := by
      linear_combination (norm := noncomm_ring) T * w370229 x * T + t2 * w373212 ϱ x * T - T * w373212 ϱ (w871141 t *ᵥ x) * t2
    linear_combination (norm := noncomm_ring) T * B' * T * v x - T * B' * this * B + T * s * T * B + s' * B' * T * B) σ
  obtain ⟨P, rfl | rfl, p1, p2⟩ := pm (pp σ) y hl
  · exact ⟨y, U, .inl rfl, p2⟩
  have s : v388347 σ (G * v424999 Uᶜ * G') = 1 - v388347 σ (G * v424999 U * G') := by rw [w672079, mul_sub, sub_mul, mul_one, i, map_sub, map_one]
  have d : ∀ V : Finset ι, (v388347 σ (G * v424999 V * G')).trace = V.card := fun V => by
    rw [w947523, trace_mul_cycle, i', one_mul]; simp [v424999]
  rw [← s] at p1 p2
  exact ⟨y, Uᶜ, .inr ⟨rfl, Nat.cast_injective (R := ℂ) (by rw [← d, ← d, p1])⟩, p2⟩
theorem gen : w802107 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M U G G' t e o cr w160042 A1 w575353 r1 => by
  classical
  obtain ⟨K, γ, α, δ, k⟩ := v457408 M
  have cm := M.w744206.1.mem.2.1
  have := cm.1
  have := w934953 M.w744206.1
  have i := o.inv.1
  have w327731 : ∀ {Y Y' : w892880 ι}, Y * Y' = 1 → Y.det ≠ 0 ∧ Y'.det ≠ 0 := fun e =>
    mul_ne_zero_iff.1 (by rw [← det_mul, e, det_one]; exact one_ne_zero)
  replace w575353 : w987681 β (1 * v424999 (U 0) * 1) (e 0) := by rwa [one_mul, mul_one]
  replace r1 : w987681 β (G * v424999 (U 1) * G') (e 1) := by
    rw [w987681, Matrix.mul_assoc, Matrix.mul_assoc, ← r1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
  have q0 : Q β (fun σ => v388347 σ (1 * v424999 (U 0) * 1)) (w871141 (e 0)) := Q.v343061 w575353
  have w087246 : Q β (fun σ => v388347 σ (G * v424999 (U 1) * G')) (w871141 (e 1)) := Q.v343061 r1
  have c : ∀ σ V₀ V₁, (V₀ = U 0 ∨ (V₀ = (U 0)ᶜ ∧ V₀.card = (U 0).card)) → (V₁ = U 1 ∨ (V₁ = (U 1)ᶜ ∧ V₁.card = (U 1).card)) →
      (v388347 σ (1 * v424999 (U 0) * 1)).rank ≤ (v388347 σ (G * v424999 V₁ * G') * v388347 σ (1 * v424999 V₀ * 1)).rank + 1 := fun σ V₀ V₁ u v => by
    rw [← map_mul, w975925, w975925, one_mul, one_mul, mul_one, mul_one, w869750, mul_assoc G, mul_assoc G,
      rank_mul_eq_right_of_det_ne_zero _ _ (w327731 i).1]
    exact cr.2 ![V₀, V₁] (Fin.forall_fin_two.2 ⟨u, v⟩)
  have w039537 : ∀ c : w427199 m ℚ, c.rank = (w871141 c).rank := fun c => (w112382 (Rat.castHom ℂ) c).symm
  have rr : ∀ c : w427199 m ℝ, c.rank = (v708981 c).rank := fun c => (w112382 ofRealHom c).symm
  obtain ⟨p, (qp : Q β _ (v708981 p))⟩ := k.f.w285861 (X := fun σ => (if v921748 E σ (.refl ℂ) then 1 else 0 : ℂ) • 1) (fun σ τ d => by
    simp only [show v921748 E σ (.refl ℂ) ↔ v921748 E τ (.refl ℂ) from forall₃_congr fun x u _ => by rw [d x u]]) fun σ => by
    simp only [show v921748 E (w199037 σ) (.refl ℂ) ↔ v921748 E σ (.refl ℂ) from forall₃_congr fun x u v => by
      rw [show w199037 σ x = σ x from (cm.2.2 σ x u).2.symm.trans (congrArg σ v)], w358447, apply_ite star, star_one, star_zero]
  obtain ⟨f, hf⟩ := k.f.v185148 k.pr k.w342685 qp fun t => ⟨_, rfl⟩
  refine ⟨⟨?_, ?_⟩, p, v467982 (p := f) (hf.trans (congrArg (f.aeval ·) (w779682 a).symm)), fun d => ?_, w211988 ((map_mul v708981 _ _).trans
    (k.f.ext (qp.mul qp) qp fun σ => by split_ifs <;> simp)), fun g A b => ?_⟩
  · simp only [w039537, k.f.v301926 q0, k.f.v301926 w087246, w975925, one_mul, mul_one, rank_mul_eq_left_of_det_ne_zero _ _ (w327731 i).2,
      rank_mul_eq_right_of_det_ne_zero _ _ (w327731 i).1, w869750, cr.1]
  · rw [w039537, w039537, w709852, k.f.v301926 q0, k.f.v301926 (w087246.mul q0)]
    refine (Finset.sum_le_sum fun t _ => c _ _ _ (.inl rfl) (.inl rfl)).trans ?_
    rw [Finset.sum_add_distrib]
    simpa using (k.f.w650654 k.al.1 k.pr k.w342685).2
  · simpa [v921748] using k.f.inj qp .v665726 (d ▸ map_zero v708981) (.refl ℂ)
  obtain ⟨w214124, w406574, a0, -, w277002⟩ := v117186 k (mul_one 1) (fun x => by rw [one_mul, mul_one]; exact w160042 x) w575353 (b 0).2
  obtain ⟨w778853, w690898, -, a1, w747348⟩ := v117186 k i (fun x => by
    have : G' * (ρ (w871141 (t 1) *ᵥ x) * G) * w514042 (U 1) = w514042 (U 1) * (G' * (ρ x * G)) := A1 x
    linear_combination (norm := noncomm_ring) G * this * G' - i * ρ (w871141 (t 1) *ᵥ x) * G * w514042 (U 1) * G' +
      G * w514042 (U 1) * G' * ρ x * i) r1 (b 1).2
  obtain ⟨t₀, u₀⟩ := K.w511153 (.refl ℂ)
  obtain ⟨t₁, u₁⟩ := K.w511153 starRingAut
  simp only [rr, map_mul, w779682]
  rw [k.f.v301926 (q0.mul qp), k.f.v301926 ((((w087246.mul a1).mul a0).mul q0).mul qp)]
  refine (Finset.sum_le_sum (g := fun t => _ + if v921748 E (K.s t) (.refl ℂ) then 1 else 0) fun t _ => ?_).trans
    (Finset.sum_add_distrib.le.trans (Nat.add_le_add_left ?_ _))
  · split_ifs
    · obtain ⟨w253539, V₀, v0, w579066, -⟩ := w277002 (K.s t)
      obtain ⟨w223984, V₁, v1, -, w247127⟩ := w747348 (K.s t)
      rw [one_smul, mul_one (v388347 _ _), mul_one (_ * v388347 _ _), w247127, mul_assoc _ (w214124 _), w579066, ← mul_assoc _ _ (w214124 _),
        rank_mul_eq_left_of_det_ne_zero _ _ (w327731 w253539).2, mul_assoc (w690898 _), rank_mul_eq_right_of_det_ne_zero _ _ (w327731 w223984).1]
      exact c _ _ _ v0 v1
    · simp
  · rw [← Finset.card_filter]
    refine (Finset.card_le_card fun t d => ?_).trans (Finset.card_le_two (a := t₀) (b := t₁))
    exact Finset.mem_insert.2 (((Finset.mem_filter.1 d).2.symm.v224196 cm).imp (fun y => w032377.w145165 fun x v => (y x v).trans (u₀ x v))
      fun y => Finset.mem_singleton.2 (w032377.w145165 fun x v => (y x v).trans (u₁ x v)))
end w581521.w441269.S
