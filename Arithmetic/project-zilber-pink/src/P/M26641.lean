module
public import P.M78757

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Module

variable {g M : ℕ}

private abbrev w036325 (g : ℕ) : Type := {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ}

private def w650741 (M : ℕ) (p : ℂ × w036325 g) : w935068 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => p.1 * w667951 M p.2.1 c)
    (fun f => p.1 ^ w277345 g * w593078 M p.2.1 f)

private def w019792 (g M : ℕ) :
    MvPolynomial (w935068 g M ⊕ Frame g M) ℂ →ₗ[ℂ] (ℂ × w036325 g → ℂ) :=
  LinearMap.pi fun p => (aeval (w650741 M p)).toLinearMap

private def w415523 (g M : ℕ) :
    MvPolynomial (w935068 g M ⊕ Frame g M) ℂ →ₗ[ℂ] (w036325 g → ℂ) :=
  LinearMap.pi fun τ => (aeval (w167748 M τ.1)).toLinearMap

private def w264443 (g k : ℕ) : (w036325 g → ℂ) →ₗ[ℂ] (ℂ × w036325 g → ℂ) :=
  LinearMap.pi fun p => p.1 ^ k • LinearMap.proj p.2

private def w939295 (g M : ℕ) (K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (w935068 g M ⊕ Frame g M) ℂ),
    (∀ G ∈ s, G.IsWeightedHomogeneous (w098135 g M) k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} =>
      aeval (w167748 M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

private lemma w993790 (M : ℕ) (p : ℂ × w036325 g) :
    w650741 M p = fun x => p.1 ^ w098135 g M x * w167748 M p.2.1 x := by
  funext x
  cases x <;> simp [w650741, w098135, w167748]

private lemma w432919 (x : w935068 g M ⊕ Frame g M) :
    w098135 g M x ≠ 0 := by
  cases x <;> simp [w098135, w277345]

private lemma w850488 (x : w935068 g M ⊕ Frame g M) :
    w098135 g M x ≤ w277345 g := by
  rcases x with x | x
  · simp only [w098135, Sum.elim_inl, w277345]
    omega
  · simp [w098135]

private lemma w533175 {σ : Type*} {w : σ → ℕ}
    {G : MvPolynomial σ ℂ} {k : ℕ} (hG : G.IsWeightedHomogeneous w k) (s : ℂ) (v : σ → ℂ) :
    aeval (fun i => s ^ w i * v i) G = s ^ k * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.1 hd)
  calc G.coeff d * ∏ i ∈ d.support, (s ^ w i * v i) ^ d i
      = G.coeff d * ((∏ i ∈ d.support, s ^ (d i * w i)) * ∏ i ∈ d.support, v i ^ d i) := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm (w i)]
    _ = s ^ k * (G.coeff d * ∏ i ∈ d.support, v i ^ d i) := by
        rw [Finset.prod_pow_eq_pow_sum, ← hw, Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul]
        ring

private lemma w837917 {G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous (w098135 g M) k) :
    w019792 g M G = w264443 g k (w415523 g M G) := by
  funext p
  change aeval (w650741 M p) G = p.1 ^ k * aeval (w167748 M p.2.1) G
  rw [w993790]
  exact w533175 hG _ _

private lemma w759312 {K : ℝ} (hK : w939295 g M K) {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} [Fintype ι] (G : ι → MvPolynomial (w935068 g M ⊕ Frame g M) ℂ)
    (hG : ∀ i, (G i).IsWeightedHomogeneous (w098135 g M) k)
    (hli : LinearIndependent ℂ (w415523 g M ∘ G)) :
    (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  have hinj : Function.Injective G := hli.injective.of_comp
  have hcard : (Finset.univ.image G).card = Fintype.card ι :=
    Finset.card_image_of_injective _ hinj
  have hon : LinearIndepOn ℂ (w415523 g M) (Set.range G) := by
    have h := (linearIndepOn_univ_iff.2 hli).image_of_comp G (w415523 g M)
    rwa [Set.image_univ] at h
  have w181343 : ((Finset.univ.image G : Finset _) : Set _) = Set.range G := by simp
  rw [← w181343] at hon
  rw [← hcard]
  refine hK k hk _ ?_ hon
  intro G' hG'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hG'
  exact hG i

private def w430127 (g M k : ℕ) : Submodule ℂ (ℂ × w036325 g → ℂ) :=
  (weightedHomogeneousSubmodule ℂ (w098135 g M) k).map (w019792 g M)

private lemma w970390 : Module.rank ℂ (w430127 g M 0) ≤ (1 : ℕ) := by
  have hle : w430127 g M 0 ≤ ℂ ∙ (fun _ => 1 : ℂ × w036325 g → ℂ) := by
    rintro _ ⟨G, hG, rfl⟩
    have hG' : G.IsWeightedHomogeneous (w098135 g M) 0 :=
      (mem_weightedHomogeneousSubmodule _ _ _ _).1 hG
    have hC := hG'.weightedHomogeneousComponent_same
    rw [weightedHomogeneousComponent_zero (hw := w432919)] at hC
    refine Submodule.mem_span_singleton.2 ⟨G.coeff 0, ?_⟩
    rw [← hC]
    funext p
    simp [w019792]
  calc Module.rank ℂ (w430127 g M 0)
      ≤ Module.rank ℂ (ℂ ∙ (fun _ => 1 : ℂ × w036325 g → ℂ)) := Submodule.rank_mono hle
    _ ≤ (1 : ℕ) := by simpa using rank_span_le ({fun _ => 1} : Set (ℂ × w036325 g → ℂ))

private lemma w528370 {K : ℝ} (hK : w939295 g M K) {k : ℕ} (hk : 1 ≤ k) :
    Module.rank ℂ (w430127 g M k) ≤ (⌊K * (k : ℝ) ^ (g * (g + 1) / 2)⌋₊ : ℕ) := by
  refine rank_le fun s hs => ?_
  have hmem : ∀ v : s, ∃ G, G ∈ weightedHomogeneousSubmodule ℂ (w098135 g M) k ∧
      w019792 g M G = ((v : w430127 g M k) : ℂ × w036325 g → ℂ) :=
    fun v => Submodule.mem_map.1 (v : w430127 g M k).2
  choose G w654377 w405861 using hmem
  have hhom : ∀ v, (G v).IsWeightedHomogeneous (w098135 g M) k :=
    fun v => (mem_weightedHomogeneousSubmodule _ _ _ _).1 (w654377 v)
  have hli : LinearIndependent ℂ (w415523 g M ∘ G) := by
    refine LinearIndependent.of_comp (w264443 g k) ?_
    have hcomp : (w264443 g k ∘ w415523 g M ∘ G) =
        (w430127 g M k).subtype ∘ fun v : s => (v : w430127 g M k) := by
      funext v
      simp only [Function.comp_apply, Submodule.subtype_apply]
      rw [← w837917 (hhom v), w405861 v]
    rw [hcomp]
    exact hs.map' _ (Submodule.ker_subtype _)
  have h := w759312 hK hk G hhom hli
  simp only [Fintype.card_coe] at h
  exact Nat.le_floor h

private lemma w166812 {V : Submodule ℂ (ℂ × w036325 g → ℂ)} {b : ℕ}
    (h : Module.rank ℂ V ≤ b) : FiniteDimensional ℂ V ∧ finrank ℂ V ≤ b :=
  ⟨Module.rank_lt_aleph0_iff.1 (h.trans_lt (Cardinal.natCast_lt_aleph0)),
    Module.finrank_le_of_rank_le h⟩

private def w662580 (g M : ℕ) : ℕ → Submodule ℂ (ℂ × w036325 g → ℂ)
  | 0 => w430127 g M 0
  | L + 1 => w662580 g M L ⊔ w430127 g M (L + 1)

private lemma w481158 {k L : ℕ} (h : k ≤ L) : w430127 g M k ≤ w662580 g M L := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact le_rfl
  | succ L ih =>
    rcases Nat.lt_or_ge k (L + 1) with hk | hk
    · exact (ih (by omega)).trans le_sup_left
    · obtain rfl : k = L + 1 := by omega
      exact le_sup_right

private lemma w918096 {K : ℝ} (hK : w939295 g M K) (hK0 : 0 ≤ K) (L : ℕ) :
    FiniteDimensional ℂ (w662580 g M L) ∧
      (finrank ℂ (w662580 g M L) : ℝ) ≤ 1 + K * (L : ℝ) ^ (g * (g + 1) / 2 + 1) := by
  set n := g * (g + 1) / 2
  induction L with
  | zero =>
    obtain ⟨h1, h2⟩ := w166812 (w970390 (g := g) (M := M))
    refine ⟨h1, ?_⟩
    change (finrank ℂ (w430127 g M 0) : ℝ) ≤ 1 + K * ((0 : ℕ) : ℝ) ^ (n + 1)
    have h3 : (finrank ℂ (w430127 g M 0) : ℝ) ≤ 1 := by exact_mod_cast h2
    simpa using h3
  | succ L ih =>
    obtain ⟨hf, hb⟩ := ih
    obtain ⟨hf', hb'⟩ := w166812 (w528370 hK (k := L + 1) (by omega))
    have hfl := Nat.floor_le (a := K * ((L + 1 : ℕ) : ℝ) ^ n) (by positivity)
    have hsum := Submodule.finrank_add_le_finrank_add_finrank (w662580 g M L)
      (w430127 g M (L + 1))
    refine ⟨Submodule.finiteDimensional_sup _ _, ?_⟩
    change (finrank ℂ ↥(w662580 g M L ⊔ w430127 g M (L + 1)) : ℝ) ≤ _
    have hcast : (finrank ℂ ↥(w662580 g M L ⊔ w430127 g M (L + 1)) : ℝ) ≤
        (finrank ℂ (w662580 g M L) : ℝ) + (finrank ℂ (w430127 g M (L + 1)) : ℝ) := by
      exact_mod_cast hsum
    have w449436 : (finrank ℂ (w430127 g M (L + 1)) : ℝ) ≤ K * ((L : ℝ) + 1) ^ n := by
      have h4 : (finrank ℂ (w430127 g M (L + 1)) : ℝ) ≤
          (⌊K * ((L + 1 : ℕ) : ℝ) ^ n⌋₊ : ℝ) := by exact_mod_cast hb'
      push_cast at h4 hfl
      linarith
    have w462571 : (L : ℝ) ^ n ≤ ((L : ℝ) + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h5 : K * (L : ℝ) ^ (n + 1) ≤ K * ((L : ℝ) * ((L : ℝ) + 1) ^ n) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w462571 (by positivity)) hK0
    have w911673 : K * ((L : ℝ) * ((L : ℝ) + 1) ^ n) + K * ((L : ℝ) + 1) ^ n =
        K * ((L : ℝ) + 1) ^ (n + 1) := by ring
    push_cast
    linarith

private lemma w489285 {σ : Type*} {w : σ → ℕ}
    {W k : ℕ} (hw : ∀ i, w i ≤ W) (G : MvPolynomial σ ℂ) (hk : W * G.totalDegree < k) :
    weightedHomogeneousComponent w k G = 0 := by
  refine weightedHomogeneousComponent_eq_zero' k G fun d hd => ?_
  have h1 : Finsupp.weight w d ≤ W * d.sum (fun _ e => e) := by
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_right _ (hw i)
  exact ((h1.trans (Nat.mul_le_mul_left W (le_totalDegree hd))).trans_lt hk).ne

private lemma w368442 {G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ}
    {L : ℕ} (hL : w277345 g * G.totalDegree ≤ L) : w019792 g M G ∈ w662580 g M L := by
  classical
  have hsupp : (Function.support fun k => weightedHomogeneousComponent (w098135 g M) k G)
      ⊆ (Finset.range (L + 1) : Set ℕ) := by
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra w394241
    exact hk (w489285 w850488 G
      (hL.trans_lt (by omega)))
  have hG := sum_weightedHomogeneousComponent (w098135 g M) G
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hG
  rw [← hG, map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  exact w481158 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    (Submodule.mem_map_of_mem (weightedHomogeneousComponent_mem _ _ _))

theorem w473355 : w144771 := by
  classical
  intro hS g M
  obtain ⟨K₀, hK₀⟩ := hS g M
  set n := g * (g + 1) / 2
  intro q
  by_contra w713276
  set K := max K₀ 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : w939295 g M K := fun k hk s hs hli =>
    (hK₀ k hk s hs hli).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have w441061 : LinearMap.ker ((w019792 g M).comp (aeval q).toLinearMap) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun R hR => ?_
    by_contra w221876
    refine w713276 ⟨R, w221876, ?_⟩
    rw [w351290, mem_vanishingIdeal_iff]
    rintro x ⟨τ, hτ, s, rfl⟩
    simpa [w019792, w650741] using congr_fun hR (s, ⟨τ, hτ⟩)
  set D := ∑ j, (q j).totalDegree
  set c := w277345 g * ((n + 2) * D) with hc
  obtain ⟨m, hm⟩ : ∃ m : ℕ, K * (c : ℝ) ^ (n + 1) < m :=
    ⟨⌈K * (c : ℝ) ^ (n + 1)⌉₊ + 1, by push_cast; linarith [Nat.le_ceil (K * (c : ℝ) ^ (n + 1))]⟩
  let w986759 : (Fin (n + 2) → Fin (m + 1)) → (Fin (n + 2) →₀ ℕ) :=
    fun a => Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)
  have w734427 : Function.Injective w986759 := by
    intro a b hab
    have h := Finsupp.equivFunOnFinite.symm.injective hab
    funext i
    exact Fin.ext (congr_fun h i)
  have hmono : ∀ a, aeval q (monomial (w986759 a) (1 : ℂ)) = ∏ i, q i ^ (a i : ℕ) := by
    intro a
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [w986759]
  have w795580 : ∀ a, w277345 g * (aeval q (monomial (w986759 a) (1 : ℂ))).totalDegree ≤ c * m := by
    intro a
    rw [hmono]
    have h : (∏ i, q i ^ (a i : ℕ)).totalDegree ≤ (n + 2) * (m * D) := by
      calc (∏ i, q i ^ (a i : ℕ)).totalDegree ≤ ∑ i, (q i ^ (a i : ℕ)).totalDegree :=
            totalDegree_finsetProd _ _
        _ ≤ ∑ _i : Fin (n + 2), m * D := Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.lt_succ_iff.1 (a i).2)
              (Finset.single_le_sum (fun j _ => Nat.zero_le ((q j).totalDegree))
                (Finset.mem_univ i)))
        _ = (n + 2) * (m * D) := by simp
    calc w277345 g * (∏ i, q i ^ (a i : ℕ)).totalDegree
        ≤ w277345 g * ((n + 2) * (m * D)) := Nat.mul_le_mul_left _ h
      _ = c * m := by rw [hc]; ring
  obtain ⟨hfin, hbound⟩ := w918096 hK hK0 (c * m)
  let f : (Fin (n + 2) → Fin (m + 1)) → w662580 g M (c * m) :=
    fun a => ⟨w019792 g M (aeval q (monomial (w986759 a) 1)), w368442 (w795580 a)⟩
  have hli : LinearIndependent ℂ f := by
    refine LinearIndependent.of_comp (w662580 g M (c * m)).subtype ?_
    have h := ((basisMonomials (Fin (n + 2)) ℂ).linearIndependent.comp w986759 w734427).map' _ w441061
    convert h using 1
    funext a
    simp [f, coe_basisMonomials]
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have w688553 : ((m : ℝ) + 1) ^ (n + 2) ≤ 1 + K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at h hbound
    have h' : K * ((c : ℝ) * m) ^ (n + 1) = K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) := by ring
    linarith
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have h1 : K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) < (m : ℝ) * (m : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right hm (by positivity)
  have h2 : (m : ℝ) ^ (n + 1) ≤ ((m : ℝ) + 1) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (n + 1) := one_le_pow₀ (by linarith)
  have h4 : ((m : ℝ) + 1) ^ (n + 2) = (m : ℝ) * ((m : ℝ) + 1) ^ (n + 1) + ((m : ℝ) + 1) ^ (n + 1) :=
    by ring
  have h5 : (m : ℝ) * (m : ℝ) ^ (n + 1) ≤ (m : ℝ) * ((m : ℝ) + 1) ^ (n + 1) :=
    mul_le_mul_of_nonneg_left h2 hm0.le
  linarith

end w439130.w611278
