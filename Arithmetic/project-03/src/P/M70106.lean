module
public import P.M07055

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w607030
open MvPolynomial w439130.V.w618655 Fintype w870249

public theorem w104552 : w870249 := by
  intro hIJ w513829 hR ι α β γ K _ _ _ _ s ρ b n w θ u v π p _ hp ha c hc S _ _ O t y f hf i j a
  obtain ⟨hinj, hfp, w771418, w107972, hF⟩ := hf
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (w357961.w080701.w702044 p) S).injective p
  have w372025 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      aeval (R := w357961.w080701.w702044 p) t (map (Int.castRingHom _) g) = aeval t g := fun g => by
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have w226699 : (map (Int.castRingHom (w357961.w080701.w702044 p)) π.Δ).coeff (Finsupp.single 0 π.Δ.totalDegree) ≠ 0 :=
    w743875 p π.size.2.2.1 hp π.ne_zero.2.2.1
  have w079788 : map (Int.castRingHom (w357961.w080701.w702044 p)) π.Δ ≠ 0 := fun h => w226699 (by rw [h]; simp)
  have w715262 : aeval t π.Δ ≠ 0 := by
    rw [← w372025]
    exact (map_ne_zero_iff _ hinj).2 w079788
  have w454232 := π.homogeneous.1.map (Int.castRingHom (w357961.w080701.w702044 p))
  have w795580 := w454232.totalDegree w079788
  have hres : ∀ g : MvPolynomial (Fin (n + 1)) (w357961.w080701.w702044 p), g ≠ 0 → ¬ f ∣ rename Fin.succ g :=
    fun g hg => hR _ (n + 1) _ f g (by rw [w795580]; exact w454232) (by rw [w795580]; exact w226699) hg hfp w771418
  have w440389 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval t g ∈ O := fun g => by
    rw [← w372025]; exact (w107972 _).1
  have hsep : ∃ (p₁ p₂ : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (e : ℕ), Polynomial.derivative π.F * p₁ + π.F * p₂ = Polynomial.C π.Δ ^ e := by
    obtain ⟨a₁, a₂, h⟩ := Ideal.mem_span_pair.mp π.separable
    exact ⟨a₂, a₁, 1, by rw [pow_one, ← h]; ring⟩
  let w218171 : StandardEtalePair (MvPolynomial (Fin (n + 2)) ℤ) := ⟨π.F, π.monic.1, Polynomial.C π.Δ, hsep⟩
  letI : Algebra (MvPolynomial (Fin (n + 2)) ℤ) S := (aeval (R := ℤ) t).toRingHom.toAlgebra
  have w428092 : w218171.HasMap y := ⟨by rw [Polynomial.aeval_def]; exact hF, by
    rw [Polynomial.aeval_C]; exact w715262.isUnit⟩
  let ev : w218171.Ring →+* S := (w218171.lift y w428092).toRingHom
  have w309013 : ∀ g, ev (algebraMap _ w218171.Ring g) = aeval t g := fun g => (w218171.lift y w428092).commutes g
  have w109309 : ev w218171.X = y := w218171.lift_X y w428092
  set w040587 : Fin (n + 2) → w218171.Ring := fun j => algebraMap (MvPolynomial (Fin (n + 2)) ℤ) w218171.Ring (X j) with w116860
  have w645957 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval w040587 g = algebraMap _ w218171.Ring g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => first | simp | rw [aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf => simp [hf, w040587]
  have w426745 : (aeval w040587).toRingHom = algebraMap _ w218171.Ring := RingHom.ext w645957
  have w795290 : IsUnit (aeval w040587 π.Δ) := by
    rw [w645957]
    have h2 : IsUnit (Polynomial.aeval w218171.X (Polynomial.C π.Δ)) := StandardEtalePair.hasMap_X.2
    rwa [Polynomial.aeval_C] at h2
  have hFH : π.F.eval₂ (aeval w040587).toRingHom w218171.X = 0 := by
    rw [w426745, ← Polynomial.aeval_def]
    exact (StandardEtalePair.hasMap_X (P := w218171)).1
  obtain ⟨i₀, j₀, w167635⟩ := π.point
  have hP := w167635 w218171.Ring w040587 w218171.X w795290.unit w795290.unit_spec.symm hFH
  set xH : Option ι → w218171.Ring := fun o => w795290.unit⁻¹.1 * (π.num o).eval₂ (aeval w040587).toRingHom w218171.X with hxH
  set w059000 : Fin π.N → w218171.Ring := fun k => w795290.unit⁻¹.1 * (π.w083519 k).eval₂ (aeval w040587).toRingHom w218171.X with w787437
  have w682948 : w440010 w (xH ∘ some) := hP.1
  have w175679 : ∀ j, w040587 j = ∑ q, (π.ℓ j q : w218171.Ring) * w335257 ρ θ u xH q := hP.2.2.1
  have w556115 : w059000 ∘ π.base = w040587 := hP.2.2.2.1
  have w981713 : ∀ q, w059000 (π.product q) = π.lead * w335257 ρ θ u xH q := hP.2.2.2.2.1
  have w193674 : ∀ i, aeval w059000 (π.rel i) = 0 := hP.2.2.2.2.2.1
  have w955916 : ∀ k, (π.eqn k).eval₂ (aeval w040587).toRingHom (w059000 k) = 0 := hP.2.2.2.2.2.2
  have w617710 : ev.comp (aeval w040587).toRingHom = (aeval (R := ℤ) t).toRingHom := by
    rw [w426745]; exact RingHom.ext w309013
  have w626606 : ev (w795290.unit⁻¹.1) = (aeval t π.Δ)⁻¹ := by
    rw [map_units_inv, IsUnit.unit_spec]
    exact congrArg _ (RingHom.congr_fun w617710 π.Δ)
  have w655137 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      ev (P.eval₂ (aeval w040587).toRingHom w218171.X) = P.eval₂ (aeval (R := ℤ) t).toRingHom y := fun P => by
    rw [Polynomial.hom_eval₂, w617710, w109309]
  have hL : ∀ o, ev (xH o) = w223371 π t y o := fun o => by
    simp only [xH, w223371, map_mul, w626606, w655137]
  have w032622 : ∀ j, ev (w040587 j) = t j := fun j => by
    show ev (algebraMap (MvPolynomial (Fin (n + 2)) ℤ) w218171.Ring (X j)) = t j
    rw [w309013, aeval_X]
  have w343330 : ∀ j, ev (w059000 (π.base j)) = t j := fun j => by
    rw [show w059000 (π.base j) = w040587 j from congrFun w556115 j, w032622]
  have w327963 : w440010 w (w223371 π t y ∘ some) := fun g hg => by
    have := congrArg ev (w682948 g hg)
    rw [w104209, map_zero] at this
    simpa [Function.comp_def, hL] using this
  have hint : ∀ k, ev (w059000 k) ∈ O := fun k => by
    refine w671795 O ((π.monic.2 k).map (aeval (R := ℤ) t).toRingHom) (fun l => ?_) (r := ev (w059000 k)) ?_
    · rw [Polynomial.coeff_map]; exact w440389 _
    · rw [Polynomial.eval_map, ← w617710, ← Polynomial.hom_eval₂, w955916, map_zero]
  set w676561 : Fin π.N → O := fun k => ⟨ev (w059000 k), hint k⟩ with w067421
  have w490566 : ∀ g : MvPolynomial (Fin π.N) ℤ, ((aeval w676561 g : O) : S) = ev (aeval w059000 g) := fun g => by
    show algebraMap O S _ = _
    rw [w104209, w104209]
    rfl
  have w126630 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      ((aeval (fun j => w676561 (π.base j)) g : O) : S) = aeval t g := fun g => by
    show algebraMap O S _ = _
    rw [w104209]
    exact congrArg (fun x => aeval x g) (funext w343330)
  have w387345 := π.smooth (IsLocalRing.ResidueField O) (fun k => IsLocalRing.residue O (w676561 k))
    (fun i => by
      rw [← w104209, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, w490566, w193674, map_zero,
        map_zero]
      exact zero_lt_one)
    (by
      rw [show ((fun k => IsLocalRing.residue O (w676561 k)) ∘ π.base) =
          (fun j => IsLocalRing.residue O (w676561 (π.base j))) from rfl, ← w104209,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, w126630, ← w372025]
      exact ((w107972 _).2).2 w771418)
    (by
      intro h0
      rw [show ((fun k => IsLocalRing.residue O (w676561 k)) ∘ π.base ∘ Fin.succ) =
          (fun j => IsLocalRing.residue O (w676561 (π.base j))) ∘ Fin.succ from rfl, ← aeval_rename, ← w104209,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, w126630, ← w372025, map_rename] at h0
      exact hres _ (w022776 p π.size.2.2.2.2.2.1 hp π.ne_zero.2.2.2.1) (((w107972 _).2).1 h0))
  have w346771 : w106353 (card (Fin (n + 2))) π.rel (ev ∘ w059000) (O.valuation · = 1) := by
    rw [Fintype.card_fin]
    exact w263771 O (n + 2) π.rel w676561 w387345
  have w615373 : ∀ ξ : Fin (n + 2) → S, ∃ δ, v160468.w221475 p ev 1 δ ∧ ∀ j, δ (w059000 (π.base j)) = ξ j := fun ξ => by
    obtain ⟨δ, hδ, w204492⟩ := w513829 p (Fin (n + 2)) S w218171 ev ξ
    exact ⟨δ, hδ, fun j => by rw [show w059000 (π.base j) = w040587 j from congrFun w556115 j]; exact w204492 j⟩
  obtain ⟨w610409, w271281, w035517⟩ := hIJ p w218171.Ring S (Fin π.N) ℕ (Fin (n + 2)) O ev w059000 π.base π.rel w193674 hint w346771 w615373
  set δ : MvPolynomial ι ℤ → S := fun g => w610409 (aeval (xH ∘ some) g) with w930953
  have w436164 : ev.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom = (aeval (R := ℤ) (w223371 π t y ∘ some)).toRingHom :=
    RingHom.ext fun g => by
      show ev (aeval (xH ∘ some) g) = aeval (w223371 π t y ∘ some) g
      rw [w104209]
      simp [Function.comp_def, hL]
  have w788446 : w477103 p (w364882.v064536 w) (w223371 π t y ∘ some) δ := by
    refine ⟨?_, fun G hG => ?_⟩
    · have := w271281.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom
      rwa [w436164] at this
    · have hG' : aeval w G = 0 := by simpa [w364882.v064536] using hG
      show w610409 (aeval (xH ∘ some) G) = 0
      rw [w682948 G hG', w271281.v558892]
  set w763186 : β × α × α → S := w335257 ρ θ u (w223371 π t y) with w887495
  have w949041 : ∀ q, ev (w335257 ρ θ u xH q) = w763186 q := fun q => by
    simp only [w335257, w763186, map_mul, map_pow, hL]
  have w727681 : (π.lead : S) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff S p]
    intro hd
    have h1 : π.lead ≤ s := by have := π.size.1; omega
    have h2 : s < 2 ^ s := Nat.lt_two_pow_self
    exact absurd (Nat.le_of_dvd π.ne_zero.2.1 hd) (by omega)
  have w290170 : ∀ q, w763186 q ∈ O := fun q => by
    have h := hint (π.product q)
    rw [w981713, map_mul, map_natCast, w949041] at h
    rw [← inv_mul_cancel_left₀ w727681 (w763186 q)]
    exact mul_mem (w954271 p O _) h
  have w610154 : ∀ q, w610409 (w335257 ρ θ u xH q) ∈ O := fun q => by
    refine w496037 p O w271281 π.lead _ w727681 (by rw [w949041]; exact w290170 q) ?_
    rw [← w981713]
    exact w035517 _
  have htS : ∀ j, t j = ∑ q, (π.ℓ j q : S) * w763186 q := fun j => by
    rw [← w032622, w175679 j, map_sum]
    simp only [map_mul, map_intCast, w949041]
  have w038255 : ¬ O.valuation (t 1) < 1 := by
    intro h
    rw [← aeval_X (R := w357961.w080701.w702044 p) t 1] at h
    refine hres (X 0) (X_ne_zero _) ?_
    rw [rename_X, Fin.succ_zero_eq_one]
    exact ((w107972 _).2).1 h
  obtain ⟨qs, hqs⟩ := w232124 O w763186 (π.ℓ 1) w290170 (by rw [← htS]; exact w038255)
  obtain ⟨a₀, ha₀⟩ := ha
  have hθ₀ : w223371 π t y (some (θ a₀)) = 1 := by
    have h := w327963 (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using h
  haveI : Nonempty α := ⟨a₀⟩
  obtain ⟨a', ha'⟩ := Finite.exists_max fun a => O.valuation (w223371 π t y (some (θ a)))
  have h1 : 1 ≤ O.valuation (w223371 π t y (some (θ a'))) := by
    simpa [hθ₀] using ha' a₀
  have hM : O.valuation (w763186 (qs.1, a', a')) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (w290170 _)) ?_
    rw [← hqs]
    simp only [w763186, w335257, map_mul, map_pow]
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (ha' _) ρ) _) (ha' _)
  have w737398 : w223371 π t y (some (θ a')) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact not_le.mpr zero_lt_one h1
  have w564235 : w833366 p O (w223371 π t y ∘ some ∘ θ) (fun b => δ (X (θ b))) a' := by
    refine ⟨w737398, fun b' => ⟨?_, ?_⟩⟩
    · simp only [Function.comp_apply]
      rw [← O.valuation_le_one_iff, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 (by rwa [Ne, map_eq_zero]))).2 (ha' b')
    · simp only [δ, aeval_X, Function.comp_apply]
      set w883187 := xH none * xH (some (u qs.1)) * xH (some (θ a')) ^ ρ with w701725
      have w340144 : ∀ b'', w335257 ρ θ u xH (qs.1, a', b'') = w883187 * xH (some (θ b'')) := fun _ => rfl
      have hE : ∀ b'', ev w883187 ^ p * w610409 (xH (some (θ b''))) + w223371 π t y (some (θ b'')) ^ p * w610409 w883187 ∈ O :=
        fun b'' => by
          rw [← hL, ← w271281.map_mul, ← w340144]
          exact w610154 _
      have w229354 : ∀ b'', ev w883187 * w223371 π t y (some (θ b'')) = w763186 (qs.1, a', b'') := fun b'' => by
        rw [← hL, ← map_mul, ← w340144, w949041]
      exact w237097 O p (by rw [w229354]; exact hM) (hE a') (hE b') (by rw [w229354]; exact w290170 _)
  obtain ⟨i', hi'⟩ := hc S O (w223371 π t y ∘ some) δ a' w327963 w788446 w564235 j
  exact w875513 O p ρ b hi' (ha' a) h1 (w290170 (i', a', a')) (w290170 (i, a', a'))

end w439130.w611278.w960669.w607030
