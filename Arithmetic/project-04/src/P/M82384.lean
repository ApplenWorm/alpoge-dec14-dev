import P.M55803
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.Integral

noncomputable section

namespace w439130.w824234

open MvPolynomial Module w439130.V.w052580

namespace w055017

theorem w655409 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : IsIntegral ℚ x) : x ∈ O := by
  obtain ⟨⟨m, hm⟩, w978027⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x hx
  have h1 : IsIntegral O ((m : K) * x) := by
    have := w978027.tower_top (A := O)
    simpa [Submonoid.smul_def, zsmul_eq_mul] using this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hm
  have hx' : x = ((m : K) * x) * (((m : ℚ)⁻¹ : ℚ) : K) := by
    push_cast
    field_simp
  rw [hx', ← hz]
  exact mul_mem z.2 (hO _)

theorem w673653 (hT : w930427) (hD : w394570)
    (hF : w892421) (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (n : ℕ) (hK : w502629 k K n) (hG : 0 < n → w612203 k K n) :
    w206673 K := by
  intro n' δ hn'
  obtain ⟨δ₀⟩ := hD K n (hT k K n hK)
  have hnn : n' = n := Fin.equiv_iff_eq.mp ⟨δ.indexEquiv δ₀⟩
  subst hnn
  obtain ⟨-, m, ω, ⟨w038838, g, hg, w695476⟩, hreg⟩ := hG hn'
  obtain ⟨ev, hinj, w000881⟩ := hF k K n' m δ
  have h0 : ev (ω 0) ≠ 0 := fun h => w038838 (hinj (h.trans (map_zero ev).symm))
  refine ⟨m, fun i => ev (ω i), ?_, ?_⟩
  · have w502249 : (fun i : Fin n' => ev (ω i.succ) / ev (ω 0)) = g := by
      funext i
      rw [w695476, map_smul, smul_eq_mul, mul_div_assoc, div_self h0, mul_one]
    rw [w502249]
    exact hg.restrictScalars (algebraMap ℚ k).injective
  · intro i O hO
    have hk : ∀ a : k, algebraMap k K a ∈ O := fun a =>
      w655409 O hO (by
        simpa using (Algebra.IsIntegral.isIntegral (R := ℚ) a).map (IsScalarTower.toAlgHom ℚ k K))
    obtain ⟨t, c, z, hc, hz, w200934⟩ := hreg i O hk
    simp only [w200934, map_sum, map_smul, w000881]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hmem : (∏ e, (Matrix.of fun i j => δ j (z a e i)).det) ∈
        Submodule.span O {w | ∃ z : Fin m → Fin n' → O, w = ∏ e, v882934 δ fun a => z e a} :=
      Submodule.subset_span ⟨fun e b => ⟨z a e b, hz a e b⟩, rfl⟩
    have := Submodule.smul_mem _ (⟨c a, hc a⟩ : O) hmem
    simpa [Algebra.smul_def] using this


variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

def w260498 (e : K ≃+* L) (D : Derivation ℚ L L) : Derivation ℚ K K where
  toFun x := e.symm (D (e x))
  map_add' x y := by simp
  map_smul' q x := by simp [map_rat_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [smul_eq_mul]

theorem w492056 (e : K ≃+* L) (D : Derivation ℚ L L) (x : K) :
    w260498 e D x = e.symm (D (e x)) := rfl

theorem w122983 (e : K ≃+* L) (D : Derivation ℚ K K) :
    w260498 e (w260498 e.symm D) = D := by
  ext x
  simp [w492056]

theorem w805892 (e : K ≃+* L) {n : ℕ} (c : Fin n → L) (D : Fin n → Derivation ℚ L L) :
    w260498 e (∑ i, c i • D i) = ∑ i, e.symm (c i) • w260498 e (D i) := by
  ext x
  simp [w492056, map_sum, smul_eq_mul]

def w141320 (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) :
    Basis (Fin n) K (Derivation ℚ K K) :=
  Basis.mk (v := fun j => w260498 e (δ j))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hL : ∑ j, e (g j) • δ j = 0 := by
        ext y
        have := congrArg (fun D : Derivation ℚ K K => e (D (e.symm y))) hg
        simpa [w492056, Derivation.coe_sum_linearMap, map_sum, smul_eq_mul] using this
      have := Fintype.linearIndependent_iff.mp δ.linearIndependent _ hL i
      simpa using this)
    (by
      rintro D -
      have h := δ.sum_repr (w260498 e.symm D)
      rw [← w122983 e D, ← h, w805892]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

theorem w080952 (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) (j : Fin n)
    (x : K) : w141320 e δ j x = e.symm (δ j (e x)) := by
  simp [w141320, w492056]

theorem w393314 (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L))
    (z : Fin n → K) : e (v882934 (w141320 e δ) z) = v882934 δ fun a => e (z a) := by
  have h : (Matrix.of fun i j => w141320 e δ j (z i)) =
      (e.symm : L →+* K).mapMatrix (Matrix.of fun i j => δ j (e (z i))) := by
    ext i j
    simp [w080952]
  simp only [v882934]
  rw [h, ← RingHom.map_det]
  simp

theorem w556256 (e : K ≃+* L) (hK : w206673 K) : w206673 L := by
  intro n δ hn
  obtain ⟨m, f, hind, w477261⟩ := hK n (w141320 e δ) hn
  refine ⟨m, fun i => e (f i), ?_, ?_⟩
  · convert hind.map' (f := (e : K →+* L).toRatAlgHom) e.injective using 1
    funext i
    simp [map_div₀]
  · intro i O hO
    have w494166 : ∀ q : ℚ, (q : K) ∈ O.comap (e : K →+* L) := fun q => by
      simpa [ValuationSubring.mem_comap] using hO q
    refine Submodule.span_induction
      (p := fun x _ => e x ∈ Submodule.span O
        {w | ∃ z : Fin m → Fin n → O, w = ∏ e, v882934 δ fun a => z e a}) ?_ ?_ ?_ ?_
      (w477261 i _ w494166)
    · rintro _ ⟨z, rfl⟩
      refine Submodule.subset_span ⟨fun b a => ⟨e (z b a), ValuationSubring.mem_comap.mp (z b a).2⟩, ?_⟩
      simp [map_prod, w393314]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have h := Submodule.smul_mem _ (⟨e a, ValuationSubring.mem_comap.mp a.2⟩ : O) hx
      simpa [Algebra.smul_def] using h

end w055017

theorem w610871 : w055017 := by
  intro hT hD hF
  refine ⟨?_, ?_⟩
  · intro k K _ _ _ _ _ n hK hG
    exact w055017.w673653 hT hD hF k K n hK hG
  · intro K L _ _ _ _ e hK
    exact w055017.w556256 e hK

end w439130.w824234
