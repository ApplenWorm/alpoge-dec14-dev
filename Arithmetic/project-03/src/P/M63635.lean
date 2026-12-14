module
public import P.M43223
public import P.M05987
public import P.M54963

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField w351061 Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

variable {g d : ℕ} {Ω : Type} {X : Ω → w194980 g d} {J : Ω → ℝ} {e : ∀ o, Fin (w738265 g d) → (X o).K} {c : ℕ}
  {la la' : Fin 3 → Fin (w738265 g d) → Fin (c + 1)}

variable (X J e la) in
structure w030277 (k : ℕ) (s : ∀ o, (X o).K) : Prop where
  mem : ∀ o, s o ∈ (X o).w404988 k
  bounded : (fun o => s o / w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ k) ∈
    w179269 (fun o => (X o).F) J (fun o => w125730 (w816767 (e o) la))
      fun o => w949413 (w816767 (e o) la)

variable (hg : 2 ≤ g) (he : ∀ o, (X o).v047965 (J o) (e o))
include hg he

theorem w030277.w125096 (h : ∀ o, ∃ G, (X o).w889952 (e o) la G)
    {G' : (w314732 (fun o => (X o).F) J)[X][Y]}
    (h' : ∀ o, (X o).w889952 (e o) la' (G'.map (mapRingHom (w314732.v080867 o)))) {k : ℕ} (hk : 0 < k)
    {s : ∀ o, (X o).K} (hs : w030277 X J e la k s) :
    ∃ N : (w314732 (fun o => (X o).F) J)[X][Y], N.degree < (8 * g - 8 : ℕ) ∧
      w856334 (k * (8 * g - 8) ^ 2) N ∧ ∀ o, (X o).w383416 (w125730 (w816767 (e o) la'))
        (w949413 (w816767 (e o) la')) (G'.map (mapRingHom (w314732.v080867 o))) k (s o)
        (N.map (mapRingHom (w314732.v080867 o))) := by
  obtain ⟨w929335, -, -, w075897⟩ := w969739 hg he h
  have hG := fun o => (w075897 o).w342427
  obtain ⟨hu', hv'⟩ := w921644 hg he h la'
  have hD := w179269.w950489 hG (fun o => w093574 (X o).F (X o).x) hu'
  have hY := w179269.w390377 hu' hv' (derivative G')
  have hw := w179269.v863220 (mul_mem hs.bounded (pow_mem hY (k * (8 * g - 8)))) (pow_mem hD k)
  have hN : ∀ o, ∃ q : (X o).F[X][Y], q.degree < (8 * g - 8 : ℕ) ∧ w856334 (k * (8 * g - 8) ^ 2) q ∧
      (s / (fun o => w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ k) *
        (fun o => w822991 (fun o => w125730 (w816767 (e o) la')) (fun o => w949413 (w816767 (e o) la')) o
          (derivative G')) ^ (k * (8 * g - 8)) /
        (fun o => w093574 (X o).F (X o).x (w125730 (w816767 (e o) la')) /
          w093574 (X o).F (X o).x (w125730 (w816767 (e o) la))) ^ k) o =
        aevalAeval (w125730 (w816767 (e o) la')) (w949413 (w816767 (e o) la')) q := by
    intro o
    obtain ⟨N, hN⟩ := (h' o).w549917 hg hk (hs.mem o)
    refine ⟨N, hN.degree_lt, hN.w641877, ?_⟩
    obtain ⟨G, w039175⟩ := h o
    have h1 := w039175.v915263.2.2
    have h2 := (h' o).v915263.2.2
    have he := hN.eq
    simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, w576631, ← derivative_map]
    rw [eq_comm, ← mul_left_inj' (pow_ne_zero k h2), he]
    simp only [div_pow]
    field_simp
  obtain ⟨q, hq, w814094, w221290⟩ := w179269.w222502 hG hu' hv' hw hN
  refine ⟨q, hq, w814094, fun o => ⟨(degree_map_le).trans_lt hq, w814094.map _, ?_⟩⟩
  obtain ⟨G, w039175⟩ := h o
  have h1 := w039175.v915263.2.2
  have h2 := (h' o).v915263.2.2
  have hq := w221290 o
  simp only [Pi.mul_apply, Pi.pow_apply, w576631] at hq
  rw [derivative_map, ← hq]
  simp only [div_pow]
  field_simp

theorem w203675 (h : ∀ o, ∃ G G', (X o).w889952 (e o) la G ∧ (X o).w889952 (e o) la' G' ∧
      (X o).v665085 (e o) la la' G G') {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : Fin ((2 * k - 1) * (g - 1)) → ∀ o, (X o).K, (∀ a, w030277 X J e la k (b a)) ∧ ∀ o,
      LinearIndependent (X o).F (fun a => b a o) ∧
        Submodule.span (X o).F (Set.range fun a => b a o) = (X o).w404988 k := by
  have hla : ∀ o, ∃ G, (X o).w889952 (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have w771293 : ∀ o, ∃ G', (X o).w889952 (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨w929335, -, -, w075897⟩ := w969739 hg he hla
  have hG := fun o => (w075897 o).w342427
  obtain ⟨w664634, -, -, w748873⟩ := w969739 hg he w771293
  have hcov : ∀ o, (X o).v665085 (e o) la la' (w929335.map (mapRingHom (w314732.v080867 o)))
      (w664634.map (mapRingHom (w314732.v080867 o))) := fun o => by
    obtain ⟨G, G', h1, h2, h3⟩ := h o
    rwa [h1.w342427.v633342 (w075897 o).w342427, h2.w342427.v633342 (w748873 o).w342427] at h3
  obtain ⟨hu', hv'⟩ := w921644 hg he hla la'
  have hq := w179269.w950489 hG (fun o => w093574 (X o).F (X o).x) hu'
  have hY := w179269.v132512 (F := fun o => (X o).F) (H := J) (x := fun o => w125730 (w816767 (e o) la))
    (y := fun o => w949413 (w816767 (e o) la)) (derivative w929335)
  have hY' := w179269.w390377 hu' hv' (derivative w664634)
  have hmono : ∀ {u v : ∀ o, (X o).K} {D n : ℕ} (t : Fin (D + 1) × Fin n),
      u ∈ w179269 (fun o => (X o).F) J (fun o => w125730 (w816767 (e o) la))
        (fun o => w949413 (w816767 (e o) la)) →
      v ∈ w179269 (fun o => (X o).F) J (fun o => w125730 (w816767 (e o) la))
        (fun o => w949413 (w816767 (e o) la)) →
      (fun o => w053054 D n (u o) (v o) t) ∈ w179269 (fun o => (X o).F) J
        (fun o => w125730 (w816767 (e o) la)) (fun o => w949413 (w816767 (e o) la)) := fun {u v D n} t hu w573381 => by
    by_cases ht : (t.1 : ℕ) + t.2 ≤ D
    · simp only [w053054, ht, ↓reduceIte]
      exact mul_mem (pow_mem hu _) (pow_mem w573381 _)
    · simp only [w053054, ht, ↓reduceIte]
      exact zero_mem _
  have hf : ∀ i, (fun o => w194980.w185493 (e o) la la' (w929335.map (mapRingHom (w314732.v080867 o)))
      (w664634.map (mapRingHom (w314732.v080867 o))) k i) ∈ w179269 (fun o => (X o).F) J
        (fun o => w125730 (w816767 (e o) la)) (fun o => w949413 (w816767 (e o) la)) := by
    rintro (t | t)
    · have := w179269.v863220 (hmono t w179269.w746649 w179269.w702141)
        (pow_mem hY (k * (8 * g - 8)))
      simpa [w194980.w185493, w576631, derivative_map] using this
    · have := w179269.v863220 (mul_mem (hmono t hu' hv') (pow_mem hq k)) (pow_mem hY' (k * (8 * g - 8)))
      convert neg_mem this using 1
      funext o
      simp [w194980.w185493, w576631, derivative_map]
  obtain ⟨z, hz⟩ := w179269.w484172 hG (fun (_ : Unit) => _) fun _ => hf
  have w359813 := fun o => w194980.w586628 hg (w075897 o) (w748873 o) (hcov o) (by omega) (fun a i => (z a i).1 o)
    fun c => by simpa using hz o c
  have hD : ∀ o, w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ k ≠ 0 := fun o => pow_ne_zero _ (w075897 o).v915263.2.2
  have hinj : ∀ o, Function.Injective (LinearMap.mulRight (X o).F (w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ k)) :=
    fun o x y hxy => mul_right_cancel₀ (hD o) (by simpa using hxy)
  have hw := fun a => w179269.w718711 (fun t => z a (Sum.inl t)) fun t => hf (Sum.inl t)
  obtain ⟨b, hb, hbo⟩ := w179269.v059528 _ hw (r := (2 * k - 1) * (g - 1)) fun o => by
    rw [(Submodule.equivMapOfInjective _ (hinj o) _).finrank_eq, ← w042104, w359813 o,
      w882353 (hx := (X o).transcendental) (hn := hk) (hg := by rw [(X o).w858492]; exact hg), (X o).w858492]
  have w428092 : ∀ o, Submodule.span (X o).F (Set.range fun a => b a o * w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ k) = (X o).w404988 k := fun o => by
    rw [w042104, (hbo o).2, ← w042104, w359813 o]
  refine ⟨fun a o => b a o * w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ k, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨?_, w428092 o⟩⟩
  · rw [← w428092 o]
    exact Submodule.subset_span ⟨a, rfl⟩
  · convert hb a using 1
    funext o
    exact mul_div_cancel_right₀ _ (hD o)
  · exact (hbo o).1.map' _ (LinearMap.ker_eq_bot.2 (hinj o))

theorem w719126 (h : ∀ o, ∃ G G', (X o).w889952 (e o) la G ∧
      (X o).w889952 (e o) la' G' ∧ (X o).v665085 (e o) la la' G G') :
    ∃ t : ∀ o, (X o).F, (∀ o, t o ≠ 0) ∧ ∀ a, w030277 X J e la 4 fun o => t o • e o a := by
  have hla : ∀ o, ∃ G, (X o).w889952 (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have w771293 : ∀ o, ∃ G', (X o).w889952 (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨w929335, -, -, w075897⟩ := w969739 hg he hla
  have hG := fun o => (w075897 o).w342427
  obtain ⟨b, hb, hbo⟩ := w203675 hg he h (k := 4) (by norm_num)
  have hρ := w628980 hg he hla
  have hD : ∀ o, w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ 4 ≠ 0 := fun o => pow_ne_zero _ (w075897 o).v915263.2.2
  have hs0 : ∀ o, w816767 (e o) la 0 ≠ 0 := fun o => (w075897 o).v915263.1
  let w916375 : Fin (w738265 g d) → Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (w738265 g d) × Fin ((2 * 4 - 1) * (g - 1))) →
      ∀ o, (X o).K := fun a => Sum.elim (fun i o => b i o / w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ 4 * (e o a / w816767 (e o) la 0))
    fun p o => if p.1 = a then -(b p.2 o / w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ 4) else 0
  have hu : ∀ a i, w916375 a i ∈ w179269 (fun o => (X o).F) J (fun o => w125730 (w816767 (e o) la))
      (fun o => w949413 (w816767 (e o) la)) := by
    rintro a (i | ⟨a', i⟩)
    · exact mul_mem (hb i).bounded (hρ a)
    · by_cases ha : a' = a
      · simp only [w916375, ha, ↓reduceIte, Sum.elim_inr]
        exact neg_mem (hb i).bounded
      · simp only [w916375, ha, ↓reduceIte, Sum.elim_inr]
        exact zero_mem _
  obtain ⟨z, hz⟩ := w179269.w484172 hG w916375 hu
  have hsum : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (w738265 g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) a,
      ∑ i, c i • w916375 a i o = ((∑ i, c (Sum.inl i) • b i o) * (e o a / w816767 (e o) la 0) -
        ∑ i, c (Sum.inr (a, i)) • b i o) / w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ 4 := by
    intro o c a
    simp only [w916375, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, smul_ite, smul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul, smul_mul_assoc, smul_neg, Finset.sum_neg_distrib,
      sub_eq_add_neg, div_mul_eq_mul_div]
    simp only [add_div, neg_div, Finset.sum_div, smul_div_assoc]
  have hrel : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (w738265 g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F),
      c ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ↔ ∀ a,
        (∑ i, c (Sum.inl i) • b i o) * (e o a / w816767 (e o) la 0) = ∑ i, c (Sum.inr (a, i)) • b i o := by
    intro o c
    rw [← hz o c]
    refine forall_congr' fun a => ?_
    rw [hsum, div_eq_zero_iff, or_iff_left (hD o), sub_eq_zero]
  have hex : ∀ o, ∃ a, ∑ i, (z a (Sum.inl i)).1 o • b i o ≠ 0 := by
    intro o
    by_contra hex
    have w264725 : ∀ a, ∑ i, (z a (Sum.inl i)).1 o • b i o = 0 := fun a => by_contra fun w713276 => hex ⟨a, w713276⟩
    have hmem : ∀ s ∈ (X o).w404988 4, s ∈ Submodule.span (X o).F (Set.range fun i => b i o) := by
      rw [(hbo o).2]
      exact fun s hs => hs
    have w908112 : ∀ a, e o a ∈ (X o).w404988 4 := fun a => (he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
    have w753817 : w816767 (e o) la 0 ∈ (X o).w404988 4 := by
      rw [← (he o).span_eq]
      simp only [w816767, w807636]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [← nsmul_eq_mul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨c0, hc0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ w753817)
    choose γ hγ using fun a => (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ (w908112 a))
    let ψ : (Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (w738265 g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) →ₗ[(X o).F]
        (X o).K := ∑ i, (LinearMap.proj (R := (X o).F) (φ := fun _ => (X o).F)
          (Sum.inl i : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (w738265 g d) × Fin ((2 * 4 - 1) * (g - 1))))).smulRight
            (b i o)
    have hψ : ∀ c, ψ c = ∑ i, c (Sum.inl i) • b i o := fun c => by simp [ψ]
    have hle : Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ≤ LinearMap.ker ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact (hψ _).trans (w264725 a)
    have hc : Sum.elim c0 (fun p => γ p.1 p.2) ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) := by
      rw [hrel]
      intro a
      simp only [Sum.elim_inl, Sum.elim_inr, hc0, hγ]
      exact mul_div_cancel₀ _ (hs0 o)
    have := (hψ _).symm.trans (hle hc)
    simp only [Sum.elim_inl, hc0] at this
    exact hs0 o this
  choose a0 ha0 using hex
  have hmul : ∀ o a, (∑ i, (z (a0 o) (Sum.inl i)).1 o • b i o) * (e o a / w816767 (e o) la 0) =
      ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o =>
    (hrel o _).1 (Submodule.subset_span ⟨a0 o, rfl⟩)
  choose t ht using fun o => w194980.w184148 hg (he o).span_eq (hs0 o) fun a =>
    (hmul o a).symm ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  have key : ∀ o a, t o • e o a = ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o a => by
    rw [← hmul, ht o, smul_mul_assoc, mul_div_cancel₀ _ (hs0 o)]
  refine ⟨t, fun o h0 => ha0 o (by rw [ht o, h0, zero_smul]), fun a => ⟨fun o => ?_, ?_⟩⟩
  · rw [key]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  · convert w179269.w754039 _ (fun a' => w179269.w718711
      (fun i => z a' (Sum.inr (a, i))) fun i => (hb i).bounded) a0 using 1
    funext o
    simp only [key, Finset.sum_div, smul_div_assoc]

theorem w030277.w454350 (h : ∀ o, ∃ G, (X o).w889952 (e o) la G) {k : ℕ} {ι : Type} [Fintype ι]
    {b : ι → ∀ o, (X o).K} (hb : ∀ i, w030277 X J e la k (b i)) {s : ∀ o, (X o).K}
    (hs : w030277 X J e la k s)
    (w477261 : ∀ o, s o ∈ Submodule.span (X o).F (Set.range fun i => b i o)) :
    ∃ t : ι → w314732 (fun o => (X o).F) J, ∀ o, s o = ∑ i, (t i).1 o • b i o := by
  obtain ⟨w929335, -, -, w075897⟩ := w969739 hg he h
  have hG := fun o => (w075897 o).w342427
  have w713276 : ∀ o, w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ k ≠ 0 := fun o =>
    pow_ne_zero _ (h o).choose_spec.v915263.2.2
  obtain ⟨t, ht⟩ := w179269.w454350 hG
    (fun i o => b i o / w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ k) (fun i => (hb i).bounded) hs.bounded fun o => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (w477261 o)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, ?_⟩
    simp only [← hc, Finset.sum_div, smul_div_assoc]
  refine ⟨t, fun o => ?_⟩
  have := congrArg (· * w093574 (X o).F (X o).x (w125730 (w816767 (e o) la)) ^ k) (ht o)
  simpa only [div_mul_cancel₀ _ (w713276 o), Finset.sum_mul, smul_mul_assoc] using this

end w439130.w250134
