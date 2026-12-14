module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open MvPolynomial

theorem w461738 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (w439130.v447140.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, w439130.v447140.wt]

def w072106 (a b u : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (((Finset.range (u + 1)) ×ˢ (Finset.range (u + 1))).image
    fun q => Finsupp.single 0 q.1 + Finsupp.single 1 q.2).filter
      fun d => Finsupp.weight (w439130.v447140.wt a b) d = u

theorem w077032 {a b u : ℕ} (ha : 0 < a) (hb : 0 < b) (d : Fin 2 →₀ ℕ) :
    d ∈ w072106 a b u ↔ Finsupp.weight (w439130.v447140.wt a b) d = u := by
  unfold w072106
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨⟨(d 0, d 1), ?_, ?_⟩, h⟩⟩
  · rw [w461738] at h
    have h0 := Nat.le_mul_of_pos_right (d 0) ha
    have h1 := Nat.le_mul_of_pos_right (d 1) hb
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · refine Finsupp.ext fun i => ?_
    fin_cases i <;> simp

theorem w338069 (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    weightedHomogeneousSubmodule K (w439130.v447140.wt a b) u =
      restrictSupport K (↑(w072106 a b u) : Set (Fin 2 →₀ ℕ)) := by
  ext f
  rw [mem_weightedHomogeneousSubmodule, mem_restrictSupport_iff]
  constructor
  · intro hf d hd
    rw [Finset.mem_coe, w077032 ha hb]
    exact hf (mem_support_iff.1 hd)
  · intro hs d hd
    exact (w077032 ha hb d).1 (hs (mem_support_iff.2 hd))

theorem w534817 (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    FiniteDimensional K (weightedHomogeneousSubmodule K (w439130.v447140.wt a b) u) := by
  rw [w338069 K ha hb u]
  exact Module.Finite.of_basis (basisRestrictSupport K _)

theorem w947041 (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    Module.finrank K (weightedHomogeneousSubmodule K (w439130.v447140.wt a b) u) = (w072106 a b u).card := by
  rw [w338069 K ha hb u, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  simp

theorem w013898 {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ((w072106 a b w).filter fun d => d 0 < n * b).card ≤ n := by
  have key := Finset.card_le_card_of_injOn (s := (w072106 a b w).filter fun d => d 0 < n * b)
    (t := Finset.range n) (fun d : Fin 2 →₀ ℕ => d 0 / b)
    (by
      intro d hd
      have hd' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      simp only [Finset.mem_coe, Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hb).2 hd')
    (by
      intro d hd d' hd' heq
      have e := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).1
      have e' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).1
      rw [w077032 ha hb, w461738] at e e'
      simp only at heq
      have hm : d 0 * a % b = d' 0 * a % b := by
        have := congrArg (· % b) (e.trans e'.symm)
        simpa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right] using this
      have w245098 : d 0 % b = d' 0 % b := Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hab) hm
      have h0 : d 0 = d' 0 := by
        rw [← Nat.div_add_mod (d 0) b, ← Nat.div_add_mod (d' 0) b, heq, w245098]
      have h1 : d 1 = d' 1 := by
        rw [h0] at e
        exact Nat.eq_of_mul_eq_mul_right hb (by omega)
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
  simpa using key

theorem w508892 {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hw : n * b * a ≤ w) :
    (w072106 a b w).card ≤ (w072106 a b (w - n * b * a)).card + n := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := w072106 a b w) fun d => d 0 < n * b
  have hlt := w013898 (w := w) (n := n) ha hb hab
  have w112245 : ((w072106 a b w).filter fun d => ¬ d 0 < n * b).card ≤ (w072106 a b (w - n * b * a)).card := by
    refine Finset.card_le_card_of_injOn (fun d : Fin 2 →₀ ℕ => d - Finsupp.single 0 (n * b)) ?_ ?_
    · intro d hd
      obtain ⟨e, hd'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
      rw [w077032 ha hb, w461738] at e
      rw [Finset.mem_coe, w077032 ha hb, w461738]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [Finsupp.single_eq_of_ne (by decide), Nat.sub_zero, Nat.sub_mul]
      have : n * b * a ≤ d 0 * a := Nat.mul_le_mul_right a (by omega)
      omega
    · intro d hd d' hd' heq
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).2
      have l1 : Finsupp.single 0 (n * b) ≤ d := Finsupp.single_le_iff.2 (by omega)
      have w079641 : Finsupp.single 0 (n * b) ≤ d' := Finsupp.single_le_iff.2 (by omega)
      simp only at heq
      rw [← tsub_add_cancel_of_le l1, ← tsub_add_cancel_of_le w079641, heq]
  omega

theorem w134591 {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hw : w < n * b * a) : (w072106 a b w).card ≤ n := by
  have w264725 : ((w072106 a b w).filter fun d => d 0 < n * b) = w072106 a b w := by
    refine Finset.filter_true_of_mem fun d hd => ?_
    rw [w077032 ha hb, w461738] at hd
    exact Nat.lt_of_mul_lt_mul_right (a := a) (by omega)
  rw [← w264725]
  exact w013898 ha hb hab

theorem w805656 : w797495 := by
  intro p _ a b δ m w h ha hb hab w157548 w767044 hh
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = m * (δ / (a * b)) := ⟨_, rfl⟩
  rw [← hn]
  have hk : δ = a * b * (δ / (a * b)) := (Nat.mul_div_cancel' w157548).symm
  have hδ : m * δ = n * b * a := by
    rw [hn]
    conv_lhs => rw [hk]
    ring
  let V := weightedHomogeneousSubmodule (w646443 p) (w439130.v447140.wt a b) w
  let I : Submodule (w646443 p) (w669257 p) := (Ideal.span {h ^ m}).restrictScalars (w646443 p)
  let w376745 : Submodule (w646443 p) V := I.comap V.subtype
  haveI : FiniteDimensional (w646443 p) V := w534817 (w646443 p) ha hb w
  have hV : Module.finrank (w646443 p) V = (w072106 a b w).card := w947041 (w646443 p) ha hb w
  have hsum := Submodule.finrank_quotient_add_finrank w376745
  have hq : Module.finrank (w646443 p) (V ⧸ w376745) ≤ n := by
    by_cases hw : n * b * a ≤ w
    · let V' := weightedHomogeneousSubmodule (w646443 p) (w439130.v447140.wt a b) (w - n * b * a)
      haveI : FiniteDimensional (w646443 p) V' := w534817 (w646443 p) ha hb (w - n * b * a)
      have w264864 : ∀ g : V', h ^ m * (g : w669257 p) ∈ V := fun g => by
        rw [mem_weightedHomogeneousSubmodule]
        have := (hh.pow m).mul ((mem_weightedHomogeneousSubmodule _ _ _ _).1 g.2)
        convert this using 1
        rw [smul_eq_mul, hδ]
        omega
      let φ : V' →ₗ[w646443 p] w376745 :=
        LinearMap.codRestrict w376745
          (LinearMap.codRestrict V ((LinearMap.mulLeft (w646443 p) (h ^ m)).comp V'.subtype) w264864)
          (fun g => by
            simp only [w376745, I, Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype,
              LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Ideal.mem_span_singleton]
            exact dvd_mul_right _ _)
      have hφ : Function.Injective φ := by
        intro g g' hgg
        have e : h ^ m * (g : w669257 p) = h ^ m * (g' : w669257 p) := congrArg (fun x : w376745 => ((x : V) : w669257 p)) hgg
        exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero m w767044) e)
      have h1 := LinearMap.finrank_le_finrank_of_injective hφ
      have h2 : Module.finrank (w646443 p) V' = (w072106 a b (w - n * b * a)).card := w947041 (w646443 p) ha hb (w - n * b * a)
      have h3 := w508892 ha hb hab hw
      omega
    · have h3 := w134591 (w := w) (n := n) ha hb hab (by omega)
      omega
  obtain ⟨j, hj⟩ : ∃ j : (V ⧸ w376745) →ₗ[w646443 p] (Fin n → w646443 p), Function.Injective j := by
    let e := (Module.finBasis (w646443 p) (V ⧸ w376745)).equivFun
    let ext : (Fin (Module.finrank (w646443 p) (V ⧸ w376745)) → w646443 p) →ₗ[w646443 p] (Fin n → w646443 p) :=
      LinearMap.pi fun i => if hi : (i : ℕ) < Module.finrank (w646443 p) (V ⧸ w376745) then LinearMap.proj ⟨i, hi⟩ else 0
    refine ⟨ext ∘ₗ e.toLinearMap, fun x y hxy => e.injective (funext fun i => ?_)⟩
    have := congrFun hxy ⟨i, lt_of_lt_of_le i.2 hq⟩
    simpa [ext] using this
  let P : w669257 p →ₗ[w646443 p] V := LinearMap.codRestrict V (weightedHomogeneousComponent (w439130.v447140.wt a b) w)
    (fun f => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
  refine ⟨j ∘ₗ w376745.mkQ ∘ₗ P, fun f hf hL => ?_⟩
  have h0 : j (w376745.mkQ (P f)) = j 0 := by
    rw [map_zero]
    exact hL
  have h1 : w376745.mkQ (P f) = 0 := hj h0
  have h2 : P f ∈ w376745 := by
    rw [← Submodule.ker_mkQ w376745, LinearMap.mem_ker]
    exact h1
  have h3 : ((P f : V) : w669257 p) = f := hf.weightedHomogeneousComponent_same
  have h4 : ((P f : V) : w669257 p) ∈ I := h2
  rw [h3] at h4
  simpa [I, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] using h4

end w439130.v447140.w851393
