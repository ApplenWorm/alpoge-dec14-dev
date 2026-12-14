import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w079432

theorem w281753 {M : v827334} (Γ : w233111 M) (x : Γ.V) :
    Γ.ρ x = 0 ↔ Γ.V.valuation x.1 < 1 := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal Γ.ρ Γ.w069986]
  exact Γ.V.valuation_lt_one_iff x

theorem w162710 {M : v827334} (Γ : w233111 M) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal M.O := by
  have h := w281753 Γ ⟨_, Γ.base a⟩
  rw [Γ.const a, map_eq_zero_iff _ (algebraMap M.v760515 Γ.L).injective,
    IsLocalRing.residue_eq_zero_iff] at h
  exact h.symm

theorem w627538 {M : v827334} (hG : w597018) {Γ Γ' : w233111 M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : w214054 Γ Q A)
    (hA' : w214054 Γ' Q' A) {s : M.K} (hs : s ∈ A) (h1 : Γ.V.valuation s = 1) :
    Γ'.V.valuation s = 1 := by
  by_contra w713276
  have hlt : Γ'.V.valuation s < 1 :=
    lt_of_le_of_ne ((Γ'.V.valuation_le_one_iff s).2 (hA'.le hs)) w713276
  obtain ⟨a, ha⟩ := (hG M Γ').2.2.1 s
  have w611282 : algebraMap M.F M.K a ∈ Γ'.V := by
    rw [← Γ'.V.valuation_le_one_iff, ← ha]
    exact hlt.le
  obtain ⟨a0, rfl⟩ := ((hG M Γ').2.2.2.1 a).1 w611282
  rw [← IsScalarTower.algebraMap_apply] at ha
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have w961853 : Γ'.V.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ha0 : algebraMap M.O M.K a0 ≠ 0 := (Valuation.ne_zero_iff _).1 (ha ▸ w961853)
  obtain ⟨g, hg⟩ : ∃ g, g = s * (algebraMap M.O M.K a0)⁻¹ := ⟨_, rfl⟩
  have hsg : a0 • g = s := by
    rw [Algebra.smul_def, hg, mul_comm s, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hg1 : Γ'.V.valuation g = 1 := by
    rw [hg, map_mul, map_inv₀, ← ha, mul_inv_cancel₀ w961853]
  have hgV : g ∈ Γ'.V := (Γ'.V.valuation_le_one_iff g).1 hg1.le
  have hgA : g ∈ A := hA'.w215269 g hgV a0 (by rintro rfl; exact ha0 (map_zero _))
    (by rw [hsg]; exact hs)
  have w713217 : Γ.V.valuation g ≤ 1 := (Γ.V.valuation_le_one_iff g).2 (hA.le hgA)
  have hm : a0 ∈ IsLocalRing.maximalIdeal M.O := (w162710 Γ' a0).1 (ha ▸ hlt)
  have hlt' := (w162710 Γ a0).2 hm
  have hslt : Γ.V.valuation s < 1 := by
    rw [← hsg, Algebra.smul_def, map_mul]
    calc _ ≤ Γ.V.valuation (algebraMap M.O M.K a0) * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  exact absurd h1 hslt.ne

theorem w211067 {M : v827334} (hG : w597018) {Γ Γ' : w233111 M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : w214054 Γ Q A)
    (hA' : w214054 Γ' Q' A) : Γ.V ≤ Γ'.V := by
  intro f hf
  obtain ⟨c, hc, w970366, -⟩ := hA.w667821
  have w093242 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (w970366 hx)
  obtain ⟨s, hs, hs1, w827350⟩ := ((hG M Γ).2.2.2.2 c hc w093242).1 f hf
  have hs' := w627538 hG hA hA' (w970366 hs) hs1
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at hs'
    exact zero_ne_one hs'
  have hinv : s⁻¹ ∈ Γ'.V :=
    (Γ'.V.valuation_le_one_iff _).1 (le_of_eq (by rw [map_inv₀, hs', inv_one]))
  have hfe : f = s⁻¹ * (s * f) := by rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  rw [hfe]
  exact mul_mem hinv (hA'.le (w970366 w827350))

theorem v093008 {K : Type} [Field K] (W : ValuationSubring K) {s : K} (hs : s ∈ W)
    (hsi : s⁻¹ ∈ W) (hs0 : s ≠ 0) : W.valuation s = 1 := by
  have h1 := (W.valuation_le_one_iff s).2 hs
  have h2 := (W.valuation_le_one_iff _).2 hsi
  have hm : W.valuation s * W.valuation s⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = W.valuation s * W.valuation s⁻¹ := hm.symm
    _ ≤ W.valuation s * 1 := by gcongr
    _ = W.valuation s := mul_one _

theorem w059024 {M : v827334} {Γ Γ' : w233111 M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A A' : Subalgebra M.O M.K} (hA : w214054 Γ Q A)
    (hA' : w214054 Γ' Q' A') (W : ValuationSubring M.K) (hW : w685947 W (A : Set M.K))
    (hW' : w685947 W (A' : Set M.K)) : A ≤ A' := by
  intro x hx
  obtain ⟨c, hc, w970366, hloc⟩ := hA.w667821
  obtain ⟨c', hc', w179122, -⟩ := hA'.w667821
  obtain ⟨s, hs, hs0, hsi, hsx⟩ := hloc x hx
  have w673740 : (c.1 : Set M.K) ⊆ W := fun y hy => hW.1 (w970366 hy)
  have w713643 : (c'.1 : Set M.K) ⊆ W := fun y hy => hW'.1 (w179122 hy)
  obtain ⟨t, ht, w038255, htx⟩ := M.atlas.separated W c' hc' c hc w713643 w673740 (s * x) hsx
  obtain ⟨u, hu, hu1, hus⟩ := M.atlas.separated W c' hc' c hc w713643 w673740 s hs
  have hs1 : W.valuation s = 1 := v093008 W (hW.1 (w970366 hs)) (hW.1 hsi) hs0
  have he1 : W.valuation (u * s * t) = 1 := by
    rw [map_mul, map_mul, hu1, hs1, w038255, one_mul, one_mul]
  have he0 : u * s * t ≠ 0 := by
    intro h
    rw [h, map_zero] at he1
    exact zero_ne_one he1
  have w429416 : (u * s * t)⁻¹ ∈ A' := hW'.2 _ (w179122 (c'.1.mul_mem hus ht)) he1
  have hxe : x = (u * s * t)⁻¹ * (u * (t * (s * x))) := by
    rw [show u * (t * (s * x)) = u * s * t * x by ring, ← mul_assoc, inv_mul_cancel₀ he0,
      one_mul]
  rw [hxe]
  exact A'.mul_mem w429416 (A'.mul_mem (w179122 hu) (w179122 htx))

end w079432

theorem w079432 : w700125 := by
  intro hG M Γ Γ' Q Q' A A' hA hA'
  refine ⟨fun W hW hW' => le_antisymm (w079432.w059024 hA hA' W hW hW')
    (w079432.w059024 hA' hA W hW' hW), ?_⟩
  rintro rfl
  exact le_antisymm (w079432.w211067 hG hA hA')
    (w079432.w211067 hG hA' hA)

end w439130.w285463
