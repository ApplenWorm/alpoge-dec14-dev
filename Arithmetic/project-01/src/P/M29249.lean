module
public import P.M57594
public import P.M98932

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w287580
open MeasureTheory
open scoped ENNReal NNReal

theorem w560068 : ∀ (J : Type) [Fintype J] (α : J → Type) (h : ∀ j, α j → ℝ≥0∞),
    ∑' t : (∀ j, α j), ∏ j, h j (t j) = ∏ j, ∑' a, h j a := by
  refine Fintype.induction_empty_option ?_ ?_ ?_
  · intro J J' _ e ih α h
    letI : Fintype J := Fintype.ofEquiv J' e.symm
    rw [← (Equiv.piCongrLeft α e).tsum_eq]
    have key : ∀ t : (∀ j, α (e j)), ∏ j', h j' (Equiv.piCongrLeft α e t j') = ∏ j, h (e j) (t j) := by
      intro t
      rw [← Fintype.prod_equiv e (fun j => h (e j) (t j)) (fun j' => h j' (Equiv.piCongrLeft α e t j'))]
      intro j
      rw [Equiv.piCongrLeft_apply_apply]
    simp_rw [key]
    rw [ih (fun j => α (e j)) (fun j => h (e j))]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  · intro α h
    simp only [Finset.univ_eq_empty, Finset.prod_empty, tsum_const, ENNReal.tsum_const]
    simp
  · intro J _ ih α h
    rw [← (Equiv.piOptionEquivProd (β := α)).symm.tsum_eq, ENNReal.tsum_prod']
    simp only [Fintype.prod_option, Equiv.piOptionEquivProd_symm_apply]
    simp_rw [ENNReal.tsum_mul_left, ih (fun j => α (some j)) (fun j => h (some j)), ENNReal.tsum_mul_right]

section
variable {J : Type} [Fintype J] {E : J → Type} [∀ j, Field (E j)] [∀ j, Algebra w687479 (E j)] {F : Type} [Field F]
  [Algebra w687479 F] (i : ∀ j, E j →ₐ[w687479] F) (R : ∀ j, Subalgebra w687479 (E j))

abbrev v881502 : Subalgebra w687479 F := Algebra.adjoin w687479 (⋃ j, i j '' (R j : Set (E j)))

theorem w964163 (j : J) {r : E j} (hr : r ∈ R j) : i j r ∈ v881502 i R :=
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨j, r, hr, rfl⟩)

def inclusion (j : J) : R j →ₐ[w687479] v881502 i R :=
  ((i j).comp (R j).val).codRestrict _ fun r => w964163 i R j r.2

@[simp] theorem v804227 (j : J) (r : R j) : (inclusion i R j r : F) = i j r := rfl

theorem w073247 (hR : ∀ j, (R j).FG) : (v881502 i R).FG := by
  classical
  choose s hs using hR
  refine ⟨Finset.univ.biUnion fun j => (s j).image (i j), le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Finset.coe_image,
      Set.mem_iUnion, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨j, a, ha, rfl⟩ := hy
    exact w964163 i R j (hs j ▸ Algebra.subset_adjoin ha)
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    obtain ⟨j, a, ha, rfl⟩ : ∃ j, ∃ a ∈ R j, i j a = y := by simpa using hy
    have h2 : i j a ∈ (Algebra.adjoin w687479 (s j : Set (E j))).map (i j) := ⟨a, (hs j).symm ▸ ha, rfl⟩
    rw [AlgHom.map_adjoin] at h2
    refine Algebra.adjoin_mono ?_ h2
    intro b hb
    obtain ⟨c, hc, rfl⟩ := hb
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Finset.coe_image,
      Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    exact ⟨j, c, hc, rfl⟩

theorem w817663 (hR : ∀ j, IsFractionRing (R j) (E j))
    (htop : IntermediateField.adjoin w687479 (⋃ j, Set.range (i j)) = ⊤) : IsFractionRing (v881502 i R) F := by
  have key : ∀ z : F, ∃ r ∈ v881502 i R, ∃ s ∈ v881502 i R, z = r / s := by
    intro z
    refine IntermediateField.mem_adjoin_iff_div.1 ?_
    have hle : IntermediateField.adjoin w687479 (⋃ j, Set.range (i j)) ≤
        IntermediateField.adjoin w687479 (⋃ j, i j '' (R j : Set (E j))) := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      obtain ⟨j, e, rfl⟩ : ∃ j, ∃ e, i j e = y := by simpa using hy
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R j) e
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, a, a.2, rfl⟩))
        (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, b, b.2, rfl⟩))
    exact hle (htop ▸ IntermediateField.mem_top)
  exact
    { map_units := fun ⟨y, hy⟩ => IsUnit.mk0 _ fun h => mem_nonZeroDivisors_iff_ne_zero.mp hy (Subtype.ext h)
      surj := fun z => by
        obtain ⟨r, hr, s, hs, rfl⟩ := key z
        by_cases h0 : s = 0
        · exact ⟨⟨0, 1⟩, by simp [h0]⟩
        · refine ⟨⟨⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h => h0 (congrArg Subtype.val h)⟩⟩, ?_⟩
          simp [div_mul_cancel₀ _ h0]
      exists_of_eq := fun {x y} h => ⟨1, by rw [Subtype.ext h]⟩ }

def w803593 {g G : ℕ} (m : ∀ j, w219925 w687479 (E j) g) (e : Fin G ≃ J × Fin g)
    (htop : IntermediateField.adjoin w687479 (⋃ j, Set.range (i j)) = ⊤)
    (hT : IsTranscendenceBasis w687479 fun n =>
      (inclusion i (fun j => (m j).ring) (e n).1 ((m (e n).1).coord (e n).2) : F)) : w219925 w687479 F G where
  ring := v881502 i fun j => (m j).ring
  w045900 := w073247 i _ fun j => (m j).w045900
  isFractionRing := w817663 i _ (fun j => (m j).isFractionRing) htop
  coord n := inclusion i _ (e n).1 ((m (e n).1).coord (e n).2)
  isTranscendenceBasis := hT
  coeff := ∏ j, inclusion i _ j (m j).coeff
  coeff_ne_zero := by
    intro h
    have h' : ((∏ j, inclusion i (fun j => (m j).ring) j (m j).coeff : v881502 i fun j => (m j).ring) : F) = 0 := by
      rw [h]; rfl
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_eq_zero_iff] at h'
    obtain ⟨j, -, hj⟩ := h'
    rw [v804227, map_eq_zero] at hj
    exact (m j).coeff_ne_zero (Subtype.ext hj)
end

theorem w416647 {F : Type} [Field F] [Algebra w687479 F] {n : ℕ} {y : Fin n → F}
    (h : v359387 w687479 y) : IsTranscendenceBasis w687479 y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance


theorem w931866 (hH : w954320) (w251804 : w337725) : w844246 := by
  intro w080602 w109318 J _ E _ _ F _ _ i g G e φ x hind htop hx hφ σ hfin
  have hm : ∀ j, ∃ m : w219925 w687479 (E j) g, (m.coeff : E j) = φ j ∧ ∀ k, (m.coord k : E j) = x j k :=
    fun j => ((w080602 w687479 (E j) g).2 (φ j) (x j) (hx j) (hφ j)).1
  choose m w171211 w978027 using hm
  have hnorm : ∀ j, w144350 σ (φ j) (x j) = (m j).w484065 σ := by
    intro j
    have h := ((w080602 w687479 (E j) g).1 (m j)).2 σ
    rw [w171211 j] at h
    convert h using 2
    funext k
    exact (w978027 j k).symm
  have hT : IsTranscendenceBasis w687479 fun n =>
      (inclusion i (fun j => (m j).ring) (e n).1 ((m (e n).1).coord (e n).2) : F) := by
    refine w416647 ?_
    convert w109318 J E F i g G e φ x hind htop hx hφ using 2 with n
    simp [w978027]
  set w682062 : ∀ j, Subalgebra w687479 (E j) := fun j => (m j).ring
  set M := w803593 i m e htop hT
  have w406952 := ((w080602 w687479 F G).1 M).2 σ
  have hcoeff : (M.coeff : F) = ∏ j, i j (φ j) := by
    show ((∏ j, inclusion i w682062 j (m j).coeff : v881502 i w682062) : F) = _
    rw [SubmonoidClass.coe_finset_prod]
    simp [w171211]
  have w721131 : (fun n => (M.coord n : F)) = fun n => i (e n).1 (x (e n).1 (e n).2) := by
    funext n
    show i (e n).1 ((m (e n).1).coord (e n).2 : E (e n).1) = _
    rw [w978027]
  rw [hcoeff, w721131] at w406952
  rw [w406952]
  simp_rw [hnorm] at hfin ⊢
  letI : Algebra w687479 ℂ := σ.toAlgebra
  choose ext w855606 using fun t => hH J E F i w682062 ℂ hind t
  let Q := fun (j : J) (w : Fin g → ℂ) =>
    {ρ : (m j).ring →+* ℂ // ρ.comp (algebraMap w687479 (m j).ring) = σ ∧ ∀ k, ρ ((m j).coord k) = w k}
  let w107386 : ∀ j w, Q j w → (w682062 j →ₐ[w687479] ℂ) := fun j w ρ =>
    { ρ.1 with commutes' := fun c => congrArg (fun f : _ →+* ℂ => f c) ρ.2.1 }
  have hc : ∀ j k, M.coord (e.symm (j, k)) = inclusion i w682062 j ((m j).coord k) := by
    intro j k
    have key : ∀ p : J × Fin g, p = (j, k) →
        inclusion i w682062 p.1 ((m p.1).coord p.2) = inclusion i w682062 j ((m j).coord k) := by
      rintro _ rfl; rfl
    exact key _ (e.apply_symm_apply _)
  have w557215 : ∀ z : Fin G → ℂ,
      (∑' ρ : {ρ : M.ring →+* ℂ // ρ.comp (algebraMap w687479 M.ring) = σ ∧ ∀ n, ρ (M.coord n) = z n},
        (‖ρ.1 M.coeff‖₊ : ℝ≥0∞) ^ 2) =
      ∏ j, ∑' ρ : Q j (fun k => z (e.symm (j, k))), (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 := by
    intro z
    let w495851 := {ρ : M.ring →+* ℂ // ρ.comp (algebraMap w687479 M.ring) = σ ∧ ∀ n, ρ (M.coord n) = z n}
    let fwd : w495851 → ∀ j, Q j (fun k => z (e.symm (j, k))) := fun ρ j =>
      ⟨ρ.1.comp (inclusion i w682062 j).toRingHom, RingHom.ext fun c => by
          have h := congrArg (fun f : _ →+* ℂ => f c) ρ.2.1
          show ρ.1 (inclusion i w682062 j (algebraMap w687479 _ c)) = σ c
          rw [AlgHom.commutes]
          exact h,
        fun k => by show _ = z (e.symm (j, k)); rw [← ρ.2.2 (e.symm (j, k)), hc]; rfl⟩
    let bwd : (∀ j, Q j (fun k => z (e.symm (j, k)))) → w495851 := fun t =>
      ⟨(ext fun j => w107386 j _ (t j)).toRingHom, by exact (ext _).comp_algebraMap, fun n => by
        have h1 := w855606 (fun j => w107386 j _ (t j)) (e n).1 ((m (e n).1).coord (e n).2)
          (w964163 i w682062 (e n).1 ((m (e n).1).coord (e n).2).2)
        refine h1.trans ?_
        refine ((t (e n).1).2.2 (e n).2).trans ?_
        simp⟩
    let Φ : w495851 ≃ ∀ j, Q j (fun k => z (e.symm (j, k))) :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun ρ => by
          apply Subtype.ext
          let w709331 : v881502 i w682062 →ₐ[w687479] ℂ :=
            { ρ.1 with commutes' := fun c => congrArg (fun f : _ →+* ℂ => f c) ρ.2.1 }
          have h : ext (fun j => w107386 j _ (fwd ρ j)) = w709331 := by
            apply AlgHom.adjoin_ext
            intro y hy
            obtain ⟨j, r, hr, rfl⟩ : ∃ j, ∃ r ∈ w682062 j, i j r = y := by simpa using hy
            exact w855606 _ j ⟨r, hr⟩ _
          exact congrArg AlgHom.toRingHom h
        right_inv := fun t => by
          funext j
          apply Subtype.ext
          exact RingHom.ext fun r => w855606 _ j r _ }
    calc (∑' ρ : w495851, (‖ρ.1 M.coeff‖₊ : ℝ≥0∞) ^ 2)
        = ∑' ρ : w495851, ∏ j, (‖(Φ ρ j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 := by
          refine tsum_congr fun ρ => ?_
          have hmul : ρ.1 M.coeff = ∏ j, (Φ ρ j).1 (m j).coeff := map_prod ρ.1 _ _
          rw [hmul, nnnorm_prod, ENNReal.coe_finset_prod, ← Finset.prod_pow]
      _ = ∑' t : (∀ j, Q j (fun k => z (e.symm (j, k)))), ∏ j, (‖(t j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 :=
          Φ.tsum_eq (fun t => ∏ j, (‖(t j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2)
      _ = _ := w560068 J (fun j => Q j (fun k => z (e.symm (j, k))))
          (fun j ρ => (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2)
  have w149870 := w251804 J g G e (fun j w => ∑' ρ : Q j w, (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2) hfin
  unfold w219925.w484065
  exact (lintegral_congr w557215).trans w149870

end w287580

public theorem w029497 : w844246 :=
  w287580.w931866 w287580.w443685 w287580.w089531


end w439130.w611278.Dual
