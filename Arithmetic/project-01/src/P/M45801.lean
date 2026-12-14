import P.M38970

namespace w595962.v240081

open w242173.K w123946 Matrix w544855

namespace w024326

variable {g k r m : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ}

noncomputable def v220501 (X : w544855 g k Γ) (r : ℕ) (b : w529675 (Fin g) (r * k)) : V (Fin g) → ℂ :=
  open Classical in if w888744 X.lattice r (w837989 b) then v412643 X.Ω r (w837989 b) else 0

theorem w667329 (hr : Even r) (b : w529675 (Fin g) (r * k)) :
    w463289 X.Ω X.lattice (r ^ 2) (v220501 X r b) := by
  unfold v220501
  split_ifs with h
  · exact w276911 hr h
  · exact (w168773 X.Ω X.lattice (r ^ 2)).zero_mem

theorem w947959 (r₀ : r ≠ 0) (hr : Even r) (F : w168773 X.Ω X.lattice (r ^ 2)) :
    ∃ c : w529675 (Fin g) (r * k) → ℂ, F = ∑ b, c b • (⟨v220501 X r b, w667329 hr b⟩ : w168773 _ _ _) := by
  obtain ⟨c, hc, sum, -⟩ := w454350 r₀ hr F.2
  refine ⟨c, Subtype.ext (sum.trans ?_)⟩
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Submodule.coe_smul]
  show _ = c b • v220501 X r b
  unfold v220501
  split_ifs with d
  · rfl
  · rw [hc b d, zero_smul, zero_smul]

theorem v257294 (r₀ : r ≠ 0) (hr : Even r) (x : V (Fin g)) :
    ∃ F, w463289 X.Ω X.lattice (r ^ 2) F ∧ F x ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (w971493 X.w499241 hr r₀ ((r : ℝ) • x))
  let w : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ))
  let t : w811617 (Fin g) := (r : ℚ)⁻¹ • w647555 w
  have ht : w888744 X.lattice r t := fun l hl => by
    obtain ⟨z, hz⟩ := w334296 (w361434 w) (X.le hl)
    refine ⟨z, ?_⟩
    rw [← hz, ← w545593, w246012 r₀]
  have w428126 : v382633 t = v749107 b := by
    ext i <;> simp [t, w, v382633, v749107, w647555, div_eq_inv_mul]
  refine ⟨v412643 X.Ω r t, w276911 hr ht, ?_⟩
  rw [v412643, w428126]
  rwa [w791820 X.w499241] at hb

theorem w145545 {ρ : Γ →* AddMonoid.End (w168773 X.Ω X.lattice (r ^ 2))}
    (hρ : ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F) {ι : Type} [Fintype ι]
    {G : ι → w168773 X.Ω X.lattice (r ^ 2)} (hG : ∀ F, ∃ c : ι → ℂ, F = ∑ i, c i • G i) (σ : Γ)
    (F : w168773 X.Ω X.lattice (r ^ 2)) : ∃ c : ι → ℂ, F = ∑ i, c i • ρ σ (G i) := by
  obtain ⟨c, hc⟩ := hG (ρ σ⁻¹ F)
  refine ⟨fun i => σ.1 (c i), ?_⟩
  have e : F = ρ σ (ρ σ⁻¹ F) := by
    change F = (ρ σ * ρ σ⁻¹) F
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [e, hc, map_sum]
  simp only [hρ]

variable {σ : Γ} {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ}

theorem w779483 (E : w100347 f Λ) (hΛ : ∀ a, w443008 X.Ω a ∈ Λ ↔ a ∈ X.v610481)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (w443008 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, w463289 X.Ω X.lattice (16 ^ 2) (ψ j)) (hψ' : ∀ j, w463289 X.Ω X.lattice (16 ^ 2) (ψ' j))
    (w488929 : ∀ j, w276763 σ.1 (X.action σ) (ψ j) (ψ' j)) (r₀ : r ≠ 0) (hr : Even r) (a : V (Fin g)) :
    ∃ u, (∃ c : ℂ, (fun j => σ.1 (ψ j a)) = c • (ψ' · u)) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
      w463289 X.Ω X.lattice (r ^ 2) F → w463289 X.Ω X.lattice (r ^ 2) F' →
        w276763 σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' u := by
  obtain ⟨ρ, w764425, hρ⟩ := X.w917216 r₀ hr
  let G : w529675 (Fin g) (r * k) → w168773 X.Ω X.lattice (r ^ 2) := fun b => ⟨v220501 X r b, w667329 hr b⟩
  have span : ∀ F, ∃ c : w529675 (Fin g) (r * k) → ℂ, F = ∑ b, c b • G b := w947959 r₀ hr
  have w420499 := w145545 hρ span σ
  have val {ι : Type} [Fintype ι] {H : w168773 X.Ω X.lattice (r ^ 2)} {c : ι → ℂ}
      {K : ι → w168773 X.Ω X.lattice (r ^ 2)} (h : H = ∑ i, c i • K i) (x : V (Fin g)) :
      H.1 x = ∑ i, c i * (K i).1 x := by
    rw [h, Submodule.coe_sum]
    simp [Finset.sum_apply]
  have ne' : ∀ x, ∃ b, (ρ σ (G b)).1 x ≠ 0 := fun x => by
    obtain ⟨F, hF, w409063⟩ := v257294 r₀ hr x
    obtain ⟨c, hc⟩ := w420499 ⟨F, hF⟩
    by_contra! h
    exact w409063 (by simpa [h] using val hc x)
  obtain ⟨b₀, hb₀⟩ : ∃ b, (G b).1 a ≠ 0 := by
    obtain ⟨F, hF, w409063⟩ := v257294 r₀ hr a
    obtain ⟨c, hc⟩ := span ⟨F, hF⟩
    by_contra! h
    exact w409063 (by simpa [h] using val hc a)
  obtain ⟨u, c, hc⟩ := v950857 (Φ := fun b => (G b).1) (Φ' := fun b => (ρ σ (G b)).1) E hΛ hκ hD hC hψ hψ' w488929
    (fun b => (G b).2) (fun b => (ρ σ (G b)).2) (fun b => w764425 σ (G b)) ne' a
  obtain ⟨j₀, w095346⟩ : ∃ j, ψ j a ≠ 0 := by
    obtain ⟨κ, w568087, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (w443008 X.Ω a))
    refine ⟨j, ?_⟩
    rw [show ψ j a = (κ • f (w443008 X.Ω a)) j from congrFun e j, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero w568087 hj
  have w315632 : σ.1 (ψ j₀ a) ≠ 0 := by simpa using w095346
  have w035463 : σ.1 ((G b₀).1 a) ≠ 0 := by simpa using hb₀
  refine ⟨u, ⟨c * (ρ σ (G b₀)).1 u / σ.1 ((G b₀).1 a), funext fun j => ?_⟩, c * ψ' j₀ u / σ.1 (ψ j₀ a), ?_,
    fun F F' hF hF' cF => ?_⟩
  · have := hc j b₀
    rw [map_mul] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  · intro o
    have := hc j₀ b₀
    rw [map_mul] at this
    rcases div_eq_zero_iff.1 o with o | o
    · exact mul_ne_zero w315632 w035463 (by rw [this, ← mul_assoc, o, zero_mul])
    · exact w315632 o
  · obtain ⟨d, hd⟩ := span ⟨F, hF⟩
    have e₁ : F' = (ρ σ ⟨F, hF⟩).1 := w731617 hF' (ρ σ ⟨F, hF⟩).2 cF (w764425 σ ⟨F, hF⟩)
    have e₂ : ρ σ ⟨F, hF⟩ = ∑ b, σ.1 (d b) • ρ σ (G b) := by
      rw [hd, map_sum]
      simp only [hρ]
    rw [e₁, val e₂ u, show F a = _ from val hd a, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hc j₀ b
    rw [map_mul] at this
    rw [map_mul]
    field_simp
    linear_combination σ.1 (d b) * this

end w024326

open w024326 in
theorem w086093 : w397907 → w024326 := by
  intro hE g k Γ X σ a
  obtain ⟨m, ψ, f, Λ, span, E, hΛ, hκ⟩ := hE g k Γ X
  obtain ⟨ρ, w764425, hρ⟩ := X.w917216 (r := 16) (by norm_num) (by decide)
  have mem (j) : ψ j ∈ w168773 X.Ω X.lattice (16 ^ 2) := by
    rw [← span]
    exact Submodule.subset_span ⟨j, rfl⟩
  let Ψ : Fin m → w168773 X.Ω X.lattice (16 ^ 2) := fun j => ⟨ψ j, mem j⟩
  have w453035 : ∀ F, ∃ c : Fin m → ℂ, F = ∑ j, c j • Ψ j := fun F => by
    have : F.1 ∈ Submodule.span ℂ (Set.range ψ) := by
      rw [span]
      exact F.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨c, Subtype.ext (by rw [Submodule.coe_sum]; simpa [Ψ] using hc.symm)⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin m) (Fin m) ℂ, ∀ x, (fun j => (ρ σ (Ψ j)).1 x) = D *ᵥ (ψ · x) := by
    choose D hD using fun j => w453035 (ρ σ (Ψ j))
    refine ⟨Matrix.of D, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : w168773 X.Ω X.lattice (16 ^ 2) => F.1 x) (hD j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin m) (Fin m) ℂ, ∀ x, (ψ · x) = C *ᵥ (fun j => (ρ σ (Ψ j)).1 x) := by
    choose C hC using fun j => w145545 hρ w453035 σ (Ψ j)
    refine ⟨Matrix.of C, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : w168773 X.Ω X.lattice (16 ^ 2) => F.1 x) (hC j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  have step (r : ℕ) (r₀ : r ≠ 0) (hr : Even r) := w779483 (ψ' := fun j => (ρ σ (Ψ j)).1) E hΛ hκ hD hC
    mem (fun j => (ρ σ (Ψ j)).2) (fun j => w764425 σ (Ψ j)) r₀ hr a
  obtain ⟨u₀, ⟨c₀, hc₀⟩, -⟩ := step 2 two_ne_zero even_two
  refine ⟨u₀, fun r r₀ hr => ?_⟩
  obtain ⟨u, ⟨c, hc⟩, κ, w568087, w495827⟩ := step r r₀ hr
  have w427085 : c ≠ 0 := by
    rintro rfl
    obtain ⟨κ', w329797, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (w443008 X.Ω a))
    have h₁ := congrFun hc j
    have h₂ := congrFun e j
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul] at h₁ h₂
    have h₃ : ψ j a = 0 := by simpa using h₁
    rw [h₂] at h₃
    exact mul_ne_zero w329797 hj h₃
  have w326391 : u - u₀ ∈ X.v610481 := w290939 E hΛ hκ hD hC w427085 (hc.symm.trans hc₀)
  obtain ⟨l, hl, el⟩ := w544855.w030019.1 w326391
  obtain ⟨e, e₀, he⟩ := w024326.w503821 (X := X) (r ^ 2) hl u₀
  refine ⟨κ * e, mul_ne_zero w568087 e₀, fun F F' hF hF' cF => ?_⟩
  rw [w495827 F F' hF hF' cF, show u = u₀ + v382633 l by rw [el]; abel, he F' hF', mul_assoc]

end w595962.v240081
