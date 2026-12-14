import P.M17132

noncomputable section
namespace w439130.w618655.w625482
open w902588 IntermediateField w584360 w059468
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (L : w325526)

omit [w030724 k K] in
theorem w763942 (A B : v211053 k K) : (A + B).v957260 = A.v957260 + B.v957260 := by
  unfold v211053.v957260; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

omit [w030724 k K] in
theorem w814372 {S T : Submodule k K} [FiniteDimensional k T] (h : S ≤ T) :
    Module.finrank k S ≤ Module.finrank k T :=
  LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

include L

theorem v455516 {x y : K} (hP : w300994) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : w668302 k y ≤ n) (f : K) (D : ℕ) (hD : w668302 k f + (n + 1) ^ 2 ≤ D) :
    ∃ c c' : Fin (D + 1) × Fin (Module.finrank k⟮x⟯ K) → k,
      (∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≠ 0 ∧
      f = (∑ p, c p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
        ∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  set N := Module.finrank k⟮x⟯ K with w902749
  have hN1 : 0 < N := by omega
  let v : Fin (D + 1) × Fin N → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  by_cases hf : f = 0
  · refine ⟨0, fun p => if p = (0, ⟨0, hN1⟩) then 1 else 0, ?_, ?_⟩
    · simp
    · simp [hf]
  obtain ⟨w213904, w728580, w917538, hxE⟩ := (hPl.le x (w668302 k x)).mp le_rfl
  obtain ⟨w860522, w808140, w123394, w716559⟩ := (hPl.le y (w668302 k y)).mp le_rfl
  obtain ⟨w351783, w022815, w865201, hfE⟩ := (hPl.le f (w668302 k f)).mp le_rfl
  have w856398 := w073840 w213904 w728580
  have w691250 := w073840 w860522 w808140
  have w935511 := w073840 w351783 w022815
  let E : v211053 k K := (D : ℤ) • w213904 + ((N : ℤ) - 1) • w860522 + w351783
  have w549245 : E.v957260 = (D : ℤ) * w213904.v957260 + ((N : ℤ) - 1) * w860522.v957260 + w351783.v957260 := by
    simp only [E]; rw [w763942, w872734]
  have w203611 : ∀ P, E P = (D : ℤ) * w213904 P + ((N : ℤ) - 1) * w860522 P + w351783 P := by
    intro P; simp [E]
  have a3 : ∀ P, 0 ≤ w351783 P := fun P => by simpa using Finsupp.le_def.mp w022815 P
  have mono : ∀ (p : Fin (D + 1) × Fin N) (P : w877358 k K),
      P.v494659 (-((D : ℤ) * w213904 P + ((N : ℤ) - 1) * w860522 P)) (v p) := by
    intro p P
    have hx := (L.w335429 k K w213904 x).mp hxE P
    have hy' := (L.w335429 k K w860522 y).mp w716559 P
    have h1 := w058150 L (w830022 L hx p.1) (w830022 L hy' p.2)
    apply w826404 L h1
    have a1 : 0 ≤ w213904 P := by simpa using Finsupp.le_def.mp w728580 P
    have a2 : 0 ≤ w860522 P := by simpa using Finsupp.le_def.mp w808140 P
    have w747348 : ((p.1 : ℕ) : ℤ) ≤ D := by have := p.1.2; omega
    have w583709 : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    nlinarith
  let V := Submodule.span k (Set.range v)
  have w601425 : V ≤ w169090 k E := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, L.w335429 k K]
    intro P
    exact w826404 L (mono p P) (by rw [w203611]; linarith [a3 P])
  let W := V.map (LinearMap.mulLeft k f)
  have w445303 : W ≤ w169090 k E := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, L.w335429 k K]
    intro P
    have := w058150 L ((L.w335429 k K w351783 f).mp hfE P) (mono p P)
    exact w826404 L this (by rw [w203611]; linarith)
  haveI := L.w581873 k K E
  have hli : LinearIndependent k v := (w972785 L hxc htop).comp
    (fun p : Fin (D + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  have hV : Module.finrank k V = (D + 1) * N := by
    rw [finrank_span_eq_card hli]; simp
  haveI : FiniteDimensional k V := Submodule.finiteDimensional_of_le w601425
  have hW : Module.finrank k W = (D + 1) * N := by
    rw [← hV]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (mul_right_injective₀ hf) V)).symm
  haveI : FiniteDimensional k W := Submodule.finiteDimensional_of_le w445303
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup : Module.finrank k ↥(V ⊔ W) ≤ Module.finrank k (w169090 k E) :=
    w814372 (sup_le w601425 w445303)
  have w076856 : 0 ≤ E.v957260 := by
    rw [w549245]
    have : (0 : ℤ) ≤ (N : ℤ) - 1 := by omega
    positivity
  have hdim := L.w470990 k K E w076856
  have hinf : V ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    rw [w549245] at hdim
    have c1 : w213904.v957260 ≤ N := by omega
    have c2 : w860522.v957260 ≤ n := by omega
    have w915672 : (N : ℤ) ≤ n := by exact_mod_cast hN
    have w905775 : w351783.v957260 + ((n : ℤ) + 1) ^ 2 ≤ D := by
      have : (w668302 k f : ℤ) + ((n : ℤ) + 1) ^ 2 ≤ D := by exact_mod_cast hD
      linarith
    have w383179 : (((D + 1) * N : ℕ) : ℤ) + ((D + 1) * N : ℕ) ≤ Module.finrank k (w169090 k E) := by
      have := hsup; omega
    push_cast at w383179
    nlinarith
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hwV, w293587⟩ := Submodule.mem_inf.mp hw
  obtain ⟨u, hu, hfu⟩ := Submodule.mem_map.mp w293587
  rw [LinearMap.mulLeft_apply] at hfu
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hfu; exact hw0 hfu.symm
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hwV
  refine ⟨c, c', ?_, ?_⟩
  · show ∑ p, c' p • v p ≠ 0
    rw [hc']; exact hu0
  · show f = (∑ p, c p • v p) / ∑ p, c' p • v p
    rw [hc, hc', ← hfu, mul_div_cancel_right₀ f hu0]

end w439130.w618655.w625482
