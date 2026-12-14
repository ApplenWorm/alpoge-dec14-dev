module
public import P.M47451
public import P.M98814
public import P.M31654
public import P.M53442
public import P.M34917

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] [∀ o, Field (K o)]
  [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ} {x y : ∀ o, K o} {κ : Type} {n m : ℕ} {L : w390194 κ (w314732 F J)}
  {η : ∀ o, Frame (F o) (K o)}

open w314732


private theorem w449416 {k K : Type} [Field k] [Field K] [Algebra k K]
    {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

private theorem w817428 {k K : Type} [Field k] [Field K] [Algebra k K] {L' : w390194 κ k}
    (hL : L'.w169095 n m) (x₀ : K) : aeval x₀ L'.π = aeval (L'.v724479 x₀) (C L'.ρ * X + C L'.b) := by
  have h : L'.v724479 x₀ = algebraMap k K L'.w609053 * (aeval x₀ L'.π - algebraMap k K L'.b) := by
    rw [w390194.v724479, w390194.w393044, map_mul, map_sub, aeval_C, aeval_C]
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, h, ← mul_assoc, ← map_mul, hL.unit, map_one, one_mul,
    sub_add_cancel]

private theorem w463405 {k K : Type} [Field k] [Field K] [Algebra k K] {L' : w390194 κ k}
    {x₀ y₀ : K} (hL : L'.w169095 n m) (hn : 0 < n) (hm : 0 < m) (h : w309741 x₀ y₀ L'.G) (P : k[X][Y])
    {T : K} (hT : T = L'.v724479 x₀) :
    Algebra.trace k⟮T⟯ K (aevalAeval x₀ y₀ P) =
      aeval (AdjoinSimple.gen k T) ((w109326 n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b)) := by
  apply (algebraMap k⟮T⟯ K).injective
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_comp]
  subst hT
  rw [← w817428 hL x₀, ← h.w104493 hL.w116226 hn hm hL.w209693]
  exact w449416 (hL.w977362 x₀) _

private theorem w948006 {k K : Type} [Field k] [Field K] [Algebra k K] {L' : w390194 κ k}
    {x₀ y₀ : K} (hL : L'.w169095 n m) (hn : 0 < n) (hm : 0 < m) (h : w309741 x₀ y₀ L'.G) (P : k[X][Y])
    {ζ : Frame k K} (hζ : ζ.T = L'.v724479 x₀) :
    ζ.w021049 (aevalAeval x₀ y₀ P) = (w109326 n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b) :=
  Frame.w790298 (w463405 hL hn hm h P hζ)

private theorem w688164 {k K : Type} [Field k] [Field K] [Algebra k K] {ζ : Frame k K} {T : K}
    (hζ : ζ.T = T) {w : K} (hw : ζ.v024771 w) :
    Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) (ζ.w021049 w) := by
  subst hζ
  exact hw.w412264

private theorem w387772 (o : Ω) (p : (w314732 F J)[X]) :
    aevalAeval (x o) (y o) ((C (p.comp L.w393044)).map (mapRingHom (v080867 o))) =
      aeval ((L.w560990 (v080867 o)).v724479 (x o)) (p.map (v080867 o)) := by
  rw [map_C, coe_mapRingHom, aevalAeval_C, Polynomial.map_comp, aeval_comp, ← w390194.w722587]
  rfl

private theorem w528351 (hn : 0 < n) (hm : 0 < m) (hL : L.w169095 n m)
    (hxy : ∀ o, w309741 (x o) (y o) (L.w560990 (v080867 o)).G)
    (hη : ∀ o, (η o).T = (L.w560990 (v080867 o)).v724479 (x o)) {u : ∀ o, K o} (hu : u ∈ w179269 F J x y)
    (hreg : ∀ o, (η o).v024771 (u o)) :
    ∃ q : (w314732 F J)[X], ∀ o, q.map (v080867 o) = (η o).w021049 (u o) := by
  obtain ⟨P, Q, hPQ⟩ := hu
  obtain ⟨U, D, hD, W, hW⟩ := w508572 hn hm (G := L.G) hL.w116226 hxy hL.w209693 (b := L.b) hL.unit Q
    fun o => (hPQ o).1
  refine w137020 D ((w109326 n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) hD _ fun o => ?_
  have hG : aevalAeval (x o) (y o) (L.G.map (mapRingHom (v080867 o))) = 0 := (hxy o).aeval_eq_zero
  have w970510 := congrArg (fun p => aevalAeval (x o) (y o) (p.map (mapRingHom (v080867 o)))) hW
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, hG, zero_mul] at w970510
  rw [show C L.w609053 * (L.π - C L.b) = L.w393044 from rfl, w387772, sub_eq_zero] at w970510
  have hmul : aeval ((η o).T) (D.map (v080867 o)) * u o =
      aevalAeval (x o) (y o) ((P * U).map (mapRingHom (v080867 o))) := by
    have h2 := (hPQ o).2
    rw [w576631, w576631] at h2
    rw [hη o, ← w970510, Polynomial.map_mul, map_mul, ← h2]
    ring
  have w592256 := Frame.w102434 (hreg o) (D.map (v080867 o))
  rw [hmul, w948006 (hL.map (v080867 o)) hn hm (hxy o) _ (hη o)] at w592256
  rw [mul_comm, ← w592256, Polynomial.map_comp, ← w744016 (v080867 o) hm hL.w116226.v730958 hL.w209693]
  simp [w390194.w560990]

theorem w768190 (hn : 0 < n) (hm : 0 < m) (hL : L.w169095 n m)
    (hxy : ∀ o, w309741 (x o) (y o) (L.w560990 (v080867 o)).G)
    (hη : ∀ o, (η o).T = (L.w560990 (v080867 o)).v724479 (x o)) {u : ∀ o, K o} (hu : u ∈ w179269 F J x y)
    (hreg : ∀ o, (η o).v024771 (u o)) (i : ℕ) :
    (fun o => ((η o).w021049 (u o)).coeff i) ∈ w314732 F J := by
  obtain ⟨q, hq⟩ := w528351 hn hm hL hxy hη hu hreg
  simp_rw [← hq, coeff_map, w297772]
  exact (q.coeff i).2

private theorem w377979 (hn : 0 < n) (hm : 0 < m) (hL : L.w169095 n m)
    (hxy : ∀ o, w309741 (x o) (y o) (L.w560990 (v080867 o)).G)
    (hη : ∀ o, (η o).T = (L.w560990 (v080867 o)).v724479 (x o)) (o : Ω) : (η o).v838020 = n * m := by
  rw [Frame.v838020, hη o]
  exact (hL.map (v080867 o)).w653394 hn hm (hxy o)

theorem w538825 (hn : 0 < n) (hm : 0 < m) (hL : L.w169095 n m)
    (hxy : ∀ o, w309741 (x o) (y o) (L.w560990 (v080867 o)).G)
    (hη : ∀ o, (η o).T = (L.w560990 (v080867 o)).v724479 (x o)) {u : ∀ o, K o} (hu : u ∈ w179269 F J x y)
    {D : ℕ} (hreg : ∀ o, (η o).v702672 D (u o)) :
    ∃ χ : (w314732 F J)[X][Y], ∀ o, χ.map (mapRingHom (v080867 o)) = (η o).v167555 (u o) := by
  have w795580 := w377979 hn hm hL hxy hη
  have hc := Frame.w296235 η w795580 (fun o => (hreg o).1) fun j _ i =>
    w768190 hn hm hL hxy hη (pow_mem hu (j + 1)) (fun o => (hreg o).1.pow _) i
  obtain ⟨χ, -, -, hχ⟩ := w977158 (fun o => (η o).v167555 (u o)) (n * m * (D + 1))
    (fun o => by
      rw [Frame.w943751, w795580 o]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos D))
    (fun o j => ((hreg o).w470994 j).trans (by
      rw [w795580 o]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ D)))
    fun i j => hc i j
  exact ⟨χ, hχ⟩

private theorem w070338 (c : κ) :
    (fun o => (L.w560990 (v080867 o)).v080867 (x o) (y o) c) ∈ w179269 F J x y := by
  have h : (fun o => (L.w560990 (v080867 o)).v080867 (x o) (y o) c) = fun o =>
      w822991 x y o (L.num c) / w822991 x y o (C (L.D.comp L.w393044)) ^ L.wt c := by
    funext o
    rw [w576631, w576631, w387772]
    rfl
  rw [h]
  exact w179269.v863220 (w179269.v132512 _) (pow_mem (w179269.v132512 _) _)

theorem w703207 [Fintype κ] (N : ℕ) (hn : 0 < n) (hm : 0 < m) (hL : L.w169095 n m)
    (hxy : ∀ o, w309741 (x o) (y o) (L.w560990 (v080867 o)).G) (hD : ∀ o, (L.w560990 (v080867 o)).D ≠ 0)
    (hη : ∀ o, (η o).T = (L.w560990 (v080867 o)).v724479 (x o)) {D : ℕ}
    (hreg : ∀ o c, (η o).v702672 D ((L.w560990 (v080867 o)).v080867 (x o) (y o) c)) :
    ∃ t : w130153 κ N (w314732 F J), ∀ o, (t.w560990 (v080867 o)).w009652 (L.w560990 (v080867 o)) n m ∧
      (∀ c, (t.w560990 (v080867 o)).χ c = (η o).v167555 ((L.w560990 (v080867 o)).v080867 (x o) (y o) c)) ∧
      ∀ γ, (t.w560990 (v080867 o)).τ γ =
        (η o).w021049 (∏ c, (L.w560990 (v080867 o)).v080867 (x o) (y o) c ^ (γ c : ℕ)) := by
  choose χ hχ using fun c => w538825 hn hm hL hxy hη (w070338 c) fun o => hreg o c
  have hmem : ∀ γ : κ → Fin N, (fun o => ∏ c, (L.w560990 (v080867 o)).v080867 (x o) (y o) c ^ (γ c : ℕ)) ∈
      w179269 F J x y := fun γ => by
    have h : (∏ c, (fun o => (L.w560990 (v080867 o)).v080867 (x o) (y o) c) ^ (γ c : ℕ)) ∈
        w179269 F J x y := prod_mem fun c _ => pow_mem (w070338 c) _
    convert h using 1
    funext o
    simp [Finset.prod_apply]
  have w728137 : ∀ (γ : κ → Fin N) o,
      (η o).v024771 (∏ c, (L.w560990 (v080867 o)).v080867 (x o) (y o) c ^ (γ c : ℕ)) := fun γ o =>
    IsIntegral.prod _ fun c _ => ((hreg o c).1).pow _
  choose τ hτ using fun γ : κ → Fin N => w528351 hn hm hL hxy hη (hmem γ) (w728137 γ)
  have w795580 := w377979 hn hm hL hxy hη
  refine ⟨⟨χ, τ⟩, fun o => ⟨?_, fun c => hχ c o, fun γ => hτ γ o⟩⟩
  have w295639 : ∀ c, w829881 (n * m) ((η o).v167555 ((L.w560990 (v080867 o)).v080867 (x o) (y o) c)) := fun c =>
    w597581 (Frame.w802296 _) (by rw [Frame.w943751, w795580 o])
  refine (w130153.w960162 (hL.map (v080867 o)) hn hm (hxy o) (hD o)).2
    ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · show w829881 _ ((χ c).map (mapRingHom (v080867 o)))
    rw [hχ c o]
    exact w295639 c
  · show aevalAeval _ _ ((χ c).map (mapRingHom (v080867 o))) = 0
    rw [hχ c o, ← hη o]
    exact (hreg o c).1.w140837
  · show _ = aeval _ ((τ γ).map (v080867 o))
    rw [hτ γ o]
    exact w688164 (hη o) (w728137 γ o)

end w439130.w250134
