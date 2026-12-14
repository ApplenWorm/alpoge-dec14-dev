module
public import P.M88671

@[expose] public section

noncomputable section

namespace w387988.w623502

open Polynomial IntermediateField w387988.w897473

private theorem w041327 {K E : Type} [Field K] [Field E] [Algebra K E] {r : E}
    {f : K} (hr : K⟮r⟯ = ⊤) (hf : r ^ 2 = algebraMap K E f) (e : E) :
    ∃ u w : K, e = algebraMap K E u + algebraMap K E w * r := by
  have halg : IsAlgebraic K r :=
    ⟨X ^ 2 - C f, X_pow_sub_C_ne_zero two_pos f, by simp [hf]⟩
  have he : e ∈ Algebra.adjoin K {r} := by
    rw [(adjoin_simple_eq_top_iff_of_isAlgebraic halg).1 hr]
    trivial
  induction he using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨0, 1, by simp⟩
  | algebraMap u => exact ⟨u, 0, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨u, w, rfl⟩ := hx
    obtain ⟨u', w', rfl⟩ := hz
    exact ⟨u + u', w + w', by simp only [map_add]; ring⟩
  | mul x z _ _ hx hz =>
    obtain ⟨u, w, rfl⟩ := hx
    obtain ⟨u', w', rfl⟩ := hz
    refine ⟨u * u' + w * w' * f, u * w' + w * u', ?_⟩
    simp only [map_add, map_mul]
    linear_combination (algebraMap K E w * algebraMap K E w') * hf

private theorem w829215 {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]}
    {t y : K} (hG : w887255 G t y) (x : K) :
    ∃ c : Fin G.natDegree → k⟮t⟯, ∑ i, c i • y ^ (i : ℕ) = x := by
  have : FiniteDimensional k⟮t⟯ K :=
    Module.finite_of_finrank_pos (hG.natDegree_eq ▸ hG.natDegree_pos)
  have hy : IsIntegral k⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  have htop : k⟮t⟯⟮y⟯ = ⊤ := restrictScalars_injective k <| by
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, hG.adjoin_eq]
  have w795580 : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
    rw [← adjoin.finrank hy, htop, finrank_top', hG.natDegree_eq]
  have hx : x ∈ Algebra.adjoin k⟮t⟯ {y} := by
    rw [(adjoin_simple_eq_top_iff_of_isAlgebraic hy.isAlgebraic).1 htop]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  have hq : (p %ₘ minpoly k⟮t⟯ y).natDegree < G.natDegree :=
    w795580 ▸ natDegree_modByMonic_lt p (minpoly.monic hy) (minpoly.ne_one k⟮t⟯ y)
  refine ⟨fun i => (p %ₘ minpoly k⟮t⟯ y).coeff i, ?_⟩
  change _ = aeval y p
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval k⟮t⟯ y), aeval_eq_sum_range' hq,
    Finset.sum_range]

theorem w014858 : w812731 := by
  intro k K E _ _ _ _ _ _ _ G t y f r n hG hn hr hf
  refine ⟨(transcendental_algebraMap_iff (algebraMap K E).injective).2 hG.transcendental, ?_⟩
  set V := Submodule.span k⟮algebraMap K E t⟯ (Set.range fun p : Fin n × Fin 2 =>
    algebraMap K E y ^ (p.1 : ℕ) * r ^ (p.2 : ℕ))
  have w428092 : k⟮t⟯.map (IsScalarTower.toAlgHom k K E) = k⟮algebraMap K E t⟯ := by
    rw [adjoin_map, Set.image_singleton, IsScalarTower.coe_toAlgHom']
  have hmem (a : k⟮t⟯) (i : Fin G.natDegree) (j : Fin 2) :
      algebraMap K E (a • y ^ (i : ℕ)) * r ^ (j : ℕ) ∈ V := by
    have ha : algebraMap K E a ∈ k⟮algebraMap K E t⟯ := w428092 ▸ ⟨a, a.2, rfl⟩
    convert V.smul_mem ⟨algebraMap K E a, ha⟩ (Submodule.subset_span ⟨(Fin.castLE hn i, j), rfl⟩)
      using 1
    simp [Algebra.smul_def, mul_assoc]
  refine Submodule.eq_top_iff'.2 fun e => ?_
  obtain ⟨u, w, rfl⟩ := w041327 hr hf e
  obtain ⟨c, rfl⟩ := w829215 hG u
  obtain ⟨d, rfl⟩ := w829215 hG w
  rw [map_sum, map_sum, Finset.sum_mul]
  exact add_mem (sum_mem fun i _ => by simpa using hmem (c i) i 0)
    (sum_mem fun i _ => by simpa using hmem (d i) i 1)

end w387988.w623502
