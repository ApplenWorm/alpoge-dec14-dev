module
public import P.M86291

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open Height Module Fintype Matrix

namespace w307469

theorem w177938 {ι K : Type*} [Finite ι] [Field K] [AdmissibleAbsValues K]
    (x : ι → K) (hx : ∀ i, x i = 0 ∨ x i = 1) : logHeight x = 0 := by
  rw [logHeight_eq_logHeight_restrict_support]
  have : (fun i : x.support => x i.val) = 1 := funext fun i => (hx i).resolve_left i.prop
  rw [this, logHeight_one]

theorem w481249 {ι K : Type*} [Finite ι] [Field K] [AdmissibleAbsValues K] (c : K) :
    logHeight (fun _ : ι => c) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact logHeight_zero
  · have : (fun _ : ι => c) = c • (1 : ι → K) := funext fun _ => by simp
    rw [this, logHeight_smul_eq_logHeight _ hc, logHeight_one]

theorem w932788 {m θ R : Type*} [Fintype m] [DecidableEq m] [Fintype θ] [CommRing R]
    (V : Matrix m θ R) (W : Matrix θ m R) :
    (V * W).det = ∑ I : m → θ, (∏ t, W (I t) t) * (V.submatrix id I).det := by
  rw [← det_transpose]
  have h : (V * W)ᵀ = fun t => ∑ c, W c t • fun s => V s c := by
    ext t s
    simp [Matrix.mul_apply, mul_comm, Finset.sum_apply]
  rw [h]
  change detRowAlternating (fun t => ∑ c, W c t • fun s => V s c) = _
  refine ((detRowAlternating (n := m) (R := R)).toMultilinearMap.map_sum
    fun t c => W c t • fun s => V s c).trans (Finset.sum_congr rfl fun I _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, ← det_transpose (V.submatrix id I)]
  rfl

theorem w242974 {θ τ F : Type} [Fintype θ] [DecidableEq θ] [Fintype τ] [DecidableEq τ] [Field F]
    (y : θ → F) (v : τ → θ → F) (a : θ) (ρ : τ → θ → F) (M : Matrix τ τ F)
    (hy : ∀ t, ∑ c, ρ t c * y c = 0) (w573381 : ∀ s t, y a ^ 2 * M s t = ∑ c, ρ t c * v s c) :
    y a ^ (2 * card τ + 1) * M.det =
      ∑ J : τ → θ, (∏ t, ρ t (J t)) * w290733 y v (fun o => o.elim a J) := by
  let V : Matrix (Option τ) θ F := Matrix.of fun s c => s.elim y v c
  let W : Matrix θ (Option τ) F := Matrix.of fun c t => t.elim (if c = a then 1 else 0) fun t => ρ t c
  let e : τ ⊕ PUnit.{1} ≃ Option τ := (Equiv.optionEquivSumPUnit τ).symm
  have w150941 : (V * W).submatrix e e =
      fromBlocks (y a ^ 2 • M) (Matrix.of fun s _ => v s a) 0 (Matrix.of fun _ _ => y a) := by
    ext i j
    rcases i with s | _ <;> rcases j with t | _
    · simpa [V, W, e, Matrix.mul_apply, mul_comm] using (w573381 s t).symm
    · simp [V, W, e, Matrix.mul_apply]
    · simpa [V, W, e, Matrix.mul_apply, mul_comm] using hy t
    · simp [V, W, e, Matrix.mul_apply]
  have w557112 : (V * W).det = y a ^ (2 * card τ + 1) * M.det := by
    rw [← det_submatrix_equiv_self e, w150941, det_fromBlocks_zero₂₁, det_smul]
    simp only [det_unique, of_apply]
    ring
  rw [← w557112, w932788, ← (Equiv.piOptionEquivProd).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.prod_option]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun J _ => ?_
    have hI : (Equiv.piOptionEquivProd (β := fun _ => θ)).symm (a, J) = fun o => o.elim a J := by
      funext o
      cases o <;> rfl
    rw [hI]
    congr 1
    simp [W]
  · intro c _ hc
    refine Finset.sum_eq_zero fun J _ => ?_
    simp [W, Equiv.piOptionEquivProd, hc]
  · simp

end w307469

open w307469 in
public theorem w205788 : w307469 := by
  intro G G' hG s g θ E τ F _ _ _ _ _ _ y v H B r hs hvol hy hr hy0
  classical
  let Z : θ × (τ → E × E) → F := fun p => (y ^ (2 * card τ + 1)) p.1 * v542752 B H p.2
  let A : (θ × (τ → E × E)) × (θ × (τ → θ)) → F := fun q =>
    (if q.2.1 = q.1.1 then 1 else 0) * ∏ t, r (q.1.1, (q.1.2 t).1, (q.1.2 t).2, q.2.2 t)
  let f : θ × (τ → θ) → Option τ → θ := fun j o => o.elim j.1 j.2
  have w512847 : Z = fun p => ∑ j, A (p, j) * (w290733 y v ∘ f) j := by
    funext p
    obtain ⟨a, q⟩ := p
    simp only [Z, A, f, Pi.pow_apply, v542752, Function.comp_apply]
    rw [w242974 y v a (fun t c => r (a, (q t).1, (q t).2, c))
      (Matrix.of fun s t => H (q t).1 ⬝ᵥ B s *ᵥ H (q t).2) (fun t => hy _ _ _)
      (fun s t => by simpa using hr a (q t).1 (q t).2 s), Fintype.sum_prod_type,
      Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have w286368 : y ^ (2 * card τ + 1) ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hy0
    have ha' : y a ≠ 0 := by simpa using ha
    exact Function.ne_iff.mpr ⟨a, by simpa using pow_ne_zero (2 * card τ + 1) ha'⟩
  have h1 : logHeight Z = (2 * card τ + 1) * logHeight y + logHeight (v542752 B H) := by
    rw [show Z = fun p => (y ^ (2 * card τ + 1)) p.1 * v542752 B H p.2 from rfl,
      logHeight_fun_mul_eq w286368 hvol, logHeight_pow]
    push_cast
    ring
  have h2 : logHeight Z ≤ totalWeight F * Real.log (Nat.card (θ × (τ → θ))) + logHeight A +
      logHeight (w290733 y v ∘ f) := by
    rw [w512847]
    exact logHeight_linearMap_apply_le A _
  have h3 : logHeight (w290733 y v ∘ f) ≤ logHeight (w290733 y v) := logHeight_comp_le f _
  have h4 : logHeight A ≤ card τ * logHeight r := by
    let ind : (θ × (τ → E × E)) × (θ × (τ → θ)) → F := fun q => if q.2.1 = q.1.1 then 1 else 0
    let w939384 : (τ → θ × E × E × θ) → F := fun I => ∏ t, r (I t)
    let e : (θ × (τ → E × E)) × (θ × (τ → θ)) → τ → θ × E × E × θ :=
      fun q t => (q.1.1, (q.1.2 t).1, (q.1.2 t).2, q.2.2 t)
    have hA : A = ind * (w939384 ∘ e) := rfl
    have hind : logHeight ind = 0 := w177938 _ fun q => by
      by_cases h : q.2.1 = q.1.1 <;> simp [ind, h]
    have w434411 : logHeight w939384 ≤ card τ * logHeight r := by
      rcases eq_or_ne r 0 with h0 | h0
      · have : w939384 = fun _ => ∏ _t : τ, (0 : F) := by
          funext I
          simp [w939384, h0]
        rw [this, w481249, h0, logHeight_zero]
        simp
      · have := logHeight_fun_prod_eq (ι := fun _ : τ => θ × E × E × θ) (x := fun _ => r) (fun _ => h0)
        refine le_of_eq ?_
        simp only [w939384]
        rw [this]
        simp
    calc logHeight A ≤ logHeight ind + logHeight (w939384 ∘ e) := hA ▸ logHeight_mul_le _ _
      _ ≤ 0 + card τ * logHeight r := by
        rw [hind]
        gcongr
        exact (logHeight_comp_le e w939384).trans w434411
      _ = card τ * logHeight r := zero_add _
  have h5 : (totalWeight F : ℝ) * Real.log (Nat.card (θ × (τ → θ))) ≤ G' s * finrank ℚ F := by
    rw [NumberField.totalWeight_eq_finrank]
    have hN : Nat.card (θ × (τ → θ)) ≤ G' s := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun]
      refine hG.le (i := 1) ?_ (by norm_num)
      simp only [Function.iterate_one]
      calc card θ * card θ ^ card τ = card θ ^ (card τ + 1) := by ring
        _ ≤ (s + 2) ^ (s + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G s := hG.1.2 s
    have w463900 : Real.log (Nat.card (θ × (τ → θ))) ≤ G' s :=
      (Real.log_le_self (by positivity)).trans (by exact_mod_cast hN)
    rw [mul_comm]
    gcongr
  linarith [h1, h2, h3, h4, h5]

end w439130.w611278.w960669
