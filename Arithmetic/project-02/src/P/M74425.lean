module
public import P.M54927
public import P.M65908
public import P.M20018
public import P.M08139
public import P.M02081

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField IsDedekindDomain w351061 Module

theorem w652785.w042818 {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : w652785 K k L l) {x : K} {n : ℕ} {c : F}
    (hc : l.valuation F c ≤ 1) {h : K} (hh : h ∈ r.v922057 x n) : c • h ∈ r.v922057 x n := by
  have hh' : r.reduction.w966935 F x r.coord n h := hh
  show r.reduction.w966935 F x r.coord n (c • h)
  refine ⟨Submodule.smul_mem _ c hh'.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  exact mul_mem ((r.liesOver c).2 hc) hh'.mem

private theorem w386056 {F K ι : Type} [Field F] [Field K] [Algebra F K] {V : Submodule F K}
    (e : Basis ι F V) : Submodule.span F (Set.range fun a => (e a : K)) = V := by
  have h : (Set.range fun a => (e a : K)) = V.subtype '' Set.range e := by
    rw [← Set.range_comp]
    rfl
  rw [h, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]

private theorem w349001 {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : w652785 K k L l) {x : K} {n : ℕ}
    {ι : Type} [Fintype ι] {u : ι → K} (hu : Submodule.span F (Set.range u) = v124024 F k L x n)
    (hiff : ∀ c : ι → F, r.reduction.w966935 F x r.coord n (∑ a, c a • u a) ↔
      ∀ a, algebraMap F L (c a) ∈ r.reduction.W) :
    w023397 l u = r.v922057 x n := by
  ext h
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (hiff c).2 fun a => (r.liesOver (c a)).2 (hc a)
  · intro hh
    have hh' : r.reduction.w966935 F x r.coord n h := hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hu ▸ hh'.mem_sections)
    exact ⟨c, fun a => (r.liesOver (c a)).1 ((hiff c).1 hh' a), rfl⟩

theorem w303689 {g d : ℕ} (hg : 2 ≤ g) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [Algebra (AlgebraicClosure F) L] [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L]
    [Algebra.IsPushout F K (AlgebraicClosure F) L] [w563048.V.w523590 (AlgebraicClosure F) L]
    (hgen : w563048.V.w236986 (AlgebraicClosure F) L = g) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ l ∉ S, w127933 K (AlgebraicClosure F) L l) :
    ∃ (x : K) (hx : Transcendental F x) (r : ∀ l ∉ S, w652785 K (AlgebraicClosure F) L l) (J : ℝ)
      (e : Fin (w738265 g d) → K),
      (w194980.mk F K L hd hgen x hx S r).v162710 J e := by
  classical
  obtain ⟨x, hx⟩ := w450066 F K (AlgebraicClosure F) L
  have hg' : 2 ≤ w563048.V.w236986 (AlgebraicClosure F) L := hgen ▸ hg
  have := w116475 (AlgebraicClosure F) L hx 4
  have hr : finrank F (v124024 F (AlgebraicClosure F) L x 4) = 7 * (g - 1) := by
    rw [w882353 (AlgebraicClosure F) L hx (by norm_num) hg', hgen]
  let b := Module.finBasisOfFinrankEq F _ hr
  let b' : Fin (7 * (g - 1)) → K := fun a => (b a : K)
  have w052888 : Submodule.span F (Set.range b') = v124024 F (AlgebraicClosure F) L x 4 := w386056 b
  have w458809 : LinearIndependent F b' := by
    have h := b.linearIndependent.map' (v124024 F (AlgebraicClosure F) L x 4).subtype (Submodule.ker_subtype _)
    exact h
  have w110546 : w655421.w093574 F x x = 1 := (algebraMap K L).injective (by
    rw [w567621 (AlgebraicClosure F) L hx,
      w655421.w853243 (w798476 (AlgebraicClosure F) L hx), map_one])
  obtain ⟨T, hT⟩ := w507144 (AlgebraicClosure F) L hx (I := Unit)
    (κ := fun _ => Fin (7 * (g - 1))) (u := fun _ => b') fun _ => w458809
  have key : ∀ l (hl : l ∉ S), ∃ (r : w652785 K (AlgebraicClosure F) L l) (u : Fin (7 * (g - 1)) → K),
      Submodule.span F (Set.range u) = v124024 F (AlgebraicClosure F) L x 4 ∧
      w023397 l u = r.v922057 x 4 ∧ (l ∉ T → u = b') := by
    intro l hl
    by_cases w180663 : l ∈ T
    · obtain ⟨w091031, w084172, _, _, _, _, _, R, w953168, w926297⟩ := hS l hl
      obtain ⟨z, hz⟩ := w926297.w408361
      obtain ⟨e, -, he⟩ := w926297.w783860 hx hz 4
      let r : w652785 K (AlgebraicClosure F) L l := ⟨w091031, w084172, R, w953168, w926297, z, hz⟩
      let σ := finCongr hr
      have w477261 : Submodule.span F (Set.range fun a => (e (σ.symm a) : K)) =
          v124024 F (AlgebraicClosure F) L x 4 := by
        refine Eq.trans ?_ (w386056 e)
        congr 1
        exact σ.symm.surjective.range_comp fun a => (e a : K)
      refine ⟨r, _, w477261, w349001 r w477261 fun c => ?_, fun h => absurd w180663 h⟩
      have hs : ∑ a, c a • (e (σ.symm a) : K) = ∑ a, (c ∘ σ) a • (e a : K) := by
        rw [← Equiv.sum_comp σ]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [hs]
      refine (he (c ∘ σ)).trans ⟨fun h a => ?_, fun h a => h (σ a)⟩
      simpa using h (σ.symm a)
    · obtain ⟨w091031, w084172, _, _, _, _, _, R, w953168, w926297, hprim, w118788⟩ := hT l w180663
      let r : w652785 K (AlgebraicClosure F) L l := ⟨w091031, w084172, R, w953168, w926297, x, hprim⟩
      have h1 : ∀ a, b' a / w655421.w093574 F x x ^ 4 = b' a := fun a => by rw [w110546, one_pow, div_one]
      have ho : R.w808210 fun a => algebraMap K L (b' a / w655421.w093574 F x x ^ 4) := by
        simpa only [h1] using w118788 ()
      exact ⟨r, b', w052888, w349001 r w052888
        (v760493.w808210.w379442 (fun a => (b a).2) ho), fun _ => rfl⟩
  choose r u hu hloc w000959 using key
  let U : HeightOneSpectrum (𝓞 F) → Fin (7 * (g - 1)) → K := fun l => if hl : l ∈ S then b' else u l hl
  have hUS : ∀ l ∈ S, U l = b' := fun l hl => by simp [U, hl]
  have hU : ∀ l (hl : l ∉ S), U l = u l hl := fun l hl => by simp [U, hl]
  obtain ⟨e, he, w298783⟩ := w952580 hd b' w458809 U (fun l => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, hu l h, w052888]) T (fun l hl => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, w000959 l h hl])
  obtain ⟨J, w513829⟩ := w788759 (F := F) (m := 8 * g - 8) e
  refine ⟨x, hx, r, J, e, ⟨⟨he.trans w052888, w513829⟩, fun l hl => ?_⟩⟩
  exact (w298783 l).trans (by rw [hU l hl, hloc l hl])

end w439130.w250134
