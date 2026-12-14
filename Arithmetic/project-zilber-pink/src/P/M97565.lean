import P.M81192
import P.M86607
import P.M32157
import P.M12420
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w442963
open Matrix MvPowerSeries w559729
open w692049 (w555103)
variable {n l p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A : Type} [CommRing A]
theorem w240908 : w977735 := fun n l H s => (w056184 s).v817128 fun c hc => ⟨hc.1, fun Λ p μ hp cp w A _ φ₀ G₀ h1 h2 h3 ⟨g₀, a₀, e₀⟩ => by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}
  replace e := e.symm
  obtain ⟨φ, h, -⟩ := (w105050 p m A φ₀ hp h1 h2).1
  have G : w161820 H μ (w413510 m A) := (hc.2 p μ hp cp w).2 _ _ (v758983 h1).2 (Ideal.mem_span_singleton_self _)
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have w175595 : IsAdicComplete (w165267 (Fin m) A) (w413510 m A) := inferInstance
  have w955980 : ∀ i, (X i ^ (r + 1) : w413510 m A) ∈ w165267 (Fin m) A := fun i => Ideal.pow_mem_of_mem _ (w598701 i) _ r.succ_pos
  have dX : ∀ i j, v592540 i (X j : w413510 m A) = if i = j then 1 else 0 := fun i j => by
    rw [show v592540 i (X j : w413510 m A) = _ from pderiv_X i j, Pi.single_apply]; simp only [eq_comm]
  have w506766 : ∀ i j, v592540 i (φ (X j)) = if i = j then ((r + 2 : ℕ) : w413510 m A) * X i ^ (r + 1) else 0 := fun i j => by
    rw [h.2.2.1, w037234, dX]
    split_ifs with z
    · subst z; simp
    · simp
  have w128438 : ∀ i f, v592540 i (φ f) = ((r + 2 : ℕ) : w413510 m A) * X i ^ (r + 1) * φ (v592540 i f) := fun i f => by
    rw [w531895 h hp _ (w277546 i)]; simp only [w506766, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let u : Fin m → w295602 n (w413510 m A) := fun i => Pi.single (e i).1 1
  have w573261 : ∀ i, w135607 H μ Λ (u i) := fun i c z => by
    obtain rfl : c = (e i).1 := by_contra fun y => z (Pi.single_eq_of_ne y _)
    exact (e i).2
  have du : ∀ i j c, v592540 i (u j c) = 0 := fun i j c => by simp [u, Pi.single_apply, apply_ite (v592540 i), w592690]
  let Z : w295602 n (w413510 m A) := ∑ i, (X i : w413510 m A) • u i
  have w957407 : w135607 H μ Λ Z := fun c z => by
    obtain ⟨i, -, y⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply c _ _).symm.trans_ne z)
    exact w573261 i c (right_ne_zero_of_mul y)
  have w517678 : ∀ i, v592540 i ∘ Z = u i := fun i => funext fun c => by simp [Z, du, dX, w098465]
  obtain ⟨g, hg⟩ : ∃ g, g = g₀.map C * ex H Z := ⟨_, rfl⟩
  have w412269 : w231902 H Λ g := hg ▸ w939312 (w179757 a₀ C) (G.w107602 w957407)
  have dg : ∀ i, g.map (v592540 i) = g * ad H.L _ (u i) := fun i => by
    rw [hg, w759003, w066027 G _ w957407 (w517678 i ▸ w573261 i), w517678, show (g₀.map C).map (v592540 i) = 0 from Matrix.ext fun _ _ => w277546 i _,
      zero_mul, zero_add, mul_assoc]
  set Q := w926911 (r + 2) H μ (w413510 m A) with hQ
  choose B hB using fun i => w968583 w175595 (fun v => (X i ^ (r + 1) : w413510 m A) • (g⁻¹ * Q) *ᵥ (φ ∘ v) - u i) fun k v v' z c => by
    rw [← Pi.sub_apply, sub_sub_sub_cancel_right, ← smul_sub, ← mulVec_sub]
    exact w657277 (w955980 i) (w430380 _ _ fun j _ => by simpa using w024962 h hp (z j))
  have w889255 : ∀ i, g *ᵥ (u i + B i) = (X i ^ (r + 1) : w413510 m A) • Q *ᵥ (φ ∘ B i) := fun i => by
    nth_rewrite 1 [← hB i]
    rw [add_sub_cancel, mulVec_smul, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (w433939 w412269)]
  refine ⟨m, ⟨X, v592540, B, φ, w237790 _ H μ _ * g⟩, ⟨⟨v758983 h1, lift hp h2 h.2.2.1 h.2.2.2⟩,
    fun T _ I hI w584435 x τ hτ => w368920 hp h2 h3.2 hI w584435 x τ hτ, dX, fun i c => not_imp_comm.1 fun z => ?_,
    fun i j c => ?_, ⟨e, ?_⟩, fun i => ?_, g, w412269, rfl⟩, h, fun i => ⟨rfl, w277546 i⟩, ?_⟩
  · refine v750018 w175595 fun k => ?_
    show B i c ∈ _
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [← hB i, Pi.sub_apply, show u i c = 0 from by_contra fun y => z (w573261 i c y).2, sub_zero]
      refine w657277 (w955980 i) (w430380 _ _ fun j y => w024962 h hp (ih j fun y' => z ?_))
      rw [hQ, w926911, mul_diagonal] at y
      simpa using add_mem ((w860305 w412269).2 c j (left_ne_zero_of_mul y)) y'
  · show v592540 i (B j c) - v592540 j (B i c) = (ad H.L _ (B i) *ᵥ B j) c
    by_cases w842588 : i = j
    · subst w842588
      have := congrFun (L.w605519 (L := H.L) (B i) (B i)) c
      rw [sub_self, ← one_mul ((ad H.L _ (B i) *ᵥ B i) c), ← G.v224196]
      rw [Pi.neg_apply] at this
      linear_combination -Ring.inverse (2 : w413510 m A) * this
    have D : ∀ i j, i ≠ j → g *ᵥ (ad H.L _ (u i) *ᵥ B j + v592540 i ∘ B j) =
        (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : w413510 m A) : w413510 m A) • Q *ᵥ (φ ∘ v592540 i ∘ B j) := fun i j w842588 => by
      have := congrArg (v592540 i ∘ ·) (w889255 j)
      simp only [← mulVec_smul, w742129] at this
      rw [dg, show Q.map (v592540 i) = 0 from w617408 _ _, zero_mulVec, zero_add, ← mulVec_mulVec, ← mulVec_add, mulVec_add (ad _ _ _),
        G.w085426 (w573261 i) (w573261 j), zero_add] at this
      rwa [show v592540 i ∘ (u j + B j) = v592540 i ∘ B j from funext fun c => by simp [du],
        show v592540 i ∘ ((X j ^ (r + 1) : w413510 m A) • φ ∘ B j) = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : w413510 m A) : w413510 m A) • φ ∘ v592540 i ∘ B j
          from funext fun c => w383664 (v592540 i) (r + 1) ((dX i j).trans (if_neg w842588)) (w128438 i (B j c)), mulVec_smul] at this
    have E := L.w954675.w059037 w412269.1.2 (u i + B i) (u j + B j)
    rw [w889255, w889255, L.w758509, smul_mulVec, mulVec_smul, smul_smul, mulVec_mulVec _ _ Q, hQ, w456724 w, ← hQ, smul_mul_assoc,
      smul_mulVec, smul_smul, ← mulVec_mulVec, w600122, w045393, L.w512220, add_mulVec, mulVec_add (ad _ _ _), mulVec_add (ad _ _ _),
      G.w085426 (w573261 i) (w573261 j), L.w605519 (B i) (u j)] at E
    let K : w295602 n (w413510 m A) := v592540 i ∘ B j - v592540 j ∘ B i - ad H.L _ (B i) *ᵥ B j
    have F : g *ᵥ K = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : w413510 m A) : w413510 m A) • Q *ᵥ (φ ∘ K) := by
      rw [show φ ∘ K = φ ∘ v592540 i ∘ B j - φ ∘ v592540 j ∘ B i - φ ∘ (ad H.L _ (B i) *ᵥ B j) from funext fun c => by simp [K],
        mulVec_sub Q, mulVec_sub Q, smul_sub, smul_sub, ← D i j w842588, ← E, mul_comm (X i ^ _), ← D j i (Ne.symm w842588),
        ← mulVec_sub, ← mulVec_sub]
      congr 1
      simp only [K]; abel
    replace F := congrArg (g⁻¹ *ᵥ ·) F
    simp only [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (w433939 w412269), one_mulVec] at F
    refine sub_eq_zero.1 (v750018 w175595 (x := K c) fun k => ?_)
    clear_value K
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [F]
      exact w657277 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (w955980 i))) (w430380 _ _ fun j _ => w024962 h hp (ih j))
  · rw [isUnit_iff_constantCoeff, RingHom.map_det, show constantCoeff.mapMatrix _ = -1 from Matrix.ext fun i j => ?_]
    · exact (isUnit_iff_isUnit_det _).1 isUnit_one.neg
    show constantCoeff (B i (e j).1) = _
    rw [← hB i]
    clear * -
    by_cases z : i = j <;> simp [u, Pi.single_apply, one_apply, Subtype.val_inj, eq_comm, z]
  · show (w237790 _ H μ _ * g).map (v592540 i) + w237790 _ H μ _ * g * ad H.L _ (B i) =
      ad H.L _ (∑ j, v592540 i (φ (X j)) • φ ∘ B j) * (w237790 _ H μ _ * g)
    simp only [w506766, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [w759003, show (w237790 _ H μ _).map (v592540 i) = 0 from w617408 _ _, zero_mul, zero_add, dg, mul_assoc, ← mul_add, ← mul_add,
      ← L.w512220, w412269.1.2, w889255, L.w758509, L.w758509, ← mul_assoc, ← mul_assoc, mul_smul_comm, hQ, w736730 w, mul_comm _ (X i ^ _),
      mul_smul, smul_mul_assoc _ (_ • _)]
  · show (w237790 _ H μ _ * g).map constantCoeff = G₀
    rw [e₀, hg, Matrix.map_mul, Matrix.map_mul, w449680, G.w477719, show constantCoeff ∘ Z = 0 from funext fun c => by simp [Z],
      show (g₀.map C).map constantCoeff = g₀ from Matrix.ext fun _ _ => constantCoeff_C _]
    simp [ex, L.w611040]⟩
end w581521.w380013.w442963
