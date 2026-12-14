import P.M84417

set_option autoImplicit false
noncomputable section
open MvPolynomial w341306 Set
namespace w675311.E.w263788
variable {s N d c : ℕ} {A B J : Type} [CommRing A] [CommRing B]
theorem w835024 {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] (I : Ideal A) (w : n → κ → A) (v : κ → n → A) (h : ∀ ι : n → κ, (Matrix.of fun a => v (ι a)).det ∈ I) :
    (Matrix.of fun a b => ∑ β, w a β * v β b).det ∈ I := by
  have e : (Matrix.of fun a b => ∑ β, w a β * v β b).det = (Matrix.detRowAlternating (n := n) (R := A)).toMultilinearMap fun a => ∑ β, w a β • v β :=
    congrArg Matrix.det (Matrix.ext fun a b => (Finset.sum_apply b _ fun β => w a β • v β).symm)
  rw [e, MultilinearMap.map_sum]
  refine sum_mem fun ι _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact I.mul_mem_left _ (h ι)
def v276258 (F : w572068 s N A) (z : v973332 s N → A) : v288669 N A := aeval (fun q => if q.1 = 0 then X q.2 else C (z q)) F
def v458770 (c : ℕ) (G : J → v288669 N A) : J ⊕ (Fin c → J) × (Fin c → Fin N) → v288669 N A := Sum.elim G fun u => v015178 G u.1 u.2
def w514042 (F : w572068 s N A) (r : Fin N × Fin N) : w572068 s N A := ∑ l, X (l, r.2) * pderiv (l, r.1) F
theorem w090596 {F : w572068 s N A} (h : w294144 d F) (z : v973332 s N → A) : v276258 F z ∈ Submodule.span A (range (w553143 d F)) := by
  have e : ∀ F : w572068 s N A, v276258 F z = eval (fun q => C (z (q.1.succ, q.2))) (w101995.w353116 F) := fun F => by
    unfold v276258
    induction F using MvPolynomial.induction_on with
    | C a => simp [w101995.w987188]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p q hp =>
      obtain ⟨l, i⟩ := q
      simp only [map_mul, hp]
      refine congrArg _ (Fin.cases ?_ (fun l => ?_) l) <;> simp [w101995.w974619, w101995.w936609]
  rw [e, eval_eq']
  refine sum_mem fun β _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [mul_comm, C_mul']
  exact Submodule.smul_mem _ _ (w101995.v657442 (w101995.hom h) (AlgHom.id _ _) β)
variable (ψ : A →+* B)
theorem w234202 (F : w572068 s N A) (z : v973332 s N → A) : map ψ (v276258 F z) = v276258 (map ψ F) (ψ ∘ z) := by
  unfold v276258
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp => simp only [map_mul, hp, map_X, aeval_X, apply_ite (map ψ), map_C, Function.comp_apply]
theorem w818388 (G : J → v288669 N A) (u : J ⊕ (Fin c → J) × (Fin c → Fin N)) : map ψ (v458770 c G u) = v458770 c (fun j => map ψ (G j)) u := by
  obtain u | u := u
  · rfl
  · exact (RingHom.map_det _ _).trans (congrArg Matrix.det (Matrix.ext fun _ _ => pderiv_map.symm))
theorem w116663 (F : w572068 s N A) (z : v973332 s N → A) (r : Fin N × Fin N) : eval (ψ ∘ z) (w514042 (map ψ F) r) = ψ (eval z (w514042 F r)) := by
  rw [show w514042 (map ψ F) r = map ψ (w514042 F r) by simp only [w514042, map_sum, map_mul, map_X, pderiv_map], eval_map, eval₂_comp]
variable [Fintype J] {F : w572068 s N A} {z : J → v973332 s N → A} {m : Fin N × Fin N → J → A}
theorem v232864 : (∀ (Y : Matrix (Fin N) (Fin N) A) u, ∑ t, m u t * eval (z t) (w393319 Y F) = Y u.1 u.2) ↔ ∀ u r, ∑ t, m u t * eval (z t) (w514042 F r) = if u = r then 1 else 0 := by
  have e : ∀ Y : Matrix (Fin N) (Fin N) A, w393319 Y F = ∑ r : Fin N × Fin N, C (Y r.1 r.2) * w514042 F r := fun Y => by
    simp only [w393319, w514042, Finset.mul_sum, ← Fintype.sum_prod_type']
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [e, map_sum, map_mul, eval_C]
  refine ⟨fun h u r => ?_, fun h Y u => ?_⟩
  · simpa using h (fun i j => if (i, j) = r then 1 else 0) u
  · simp only [Finset.mul_sum, mul_left_comm (m u _)]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, h]
theorem w769529 (u r : Fin N × Fin N) : (∑ t, ψ (m u t) * eval (ψ ∘ z t) (w514042 (map ψ F) r) = if u = r then 1 else 0) ↔ ψ (∑ t, m u t * eval (z t) (w514042 F r)) = ψ (if u = r then 1 else 0) := by
  simp only [w116663, map_sum, map_mul, apply_ite ψ, map_one, map_zero]
theorem v501117 (l : Fin N) (e : ℕ) (q : J ⊕ (Fin c → J) × (Fin c → Fin N) → v288669 N A) : X l ^ e = ∑ j, map ψ (q j) * v458770 c (fun t => v276258 (map ψ F) (ψ ∘ z t)) j ↔
    map ψ (X l ^ e) = map ψ (∑ j, q j * v458770 c (fun t => v276258 F (z t)) j) := by
  simp only [map_pow, map_X, map_sum, map_mul, w818388, w234202]
theorem v301926 (h : w294144 d F) {e : ℕ} (H : ∀ l, ∃ q : _ → v288669 N A, X l ^ e = ∑ j, q j * v458770 c (fun t => v276258 F (z t)) j) : v589840 c (w553143 d F) := fun k _ φ x o => by
  by_contra! n
  obtain ⟨l, xl⟩ := Function.ne_iff.1 o.1
  obtain ⟨q, H⟩ := H l
  choose w hw using fun t => (Submodule.mem_span_range_iff_exists_fun A).1 (w090596 h (z t))
  have : X l ^ e ∈ RingHom.ker (eval₂Hom φ x) := H ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (by
    obtain t | u := j
    · exact o.2 _ (Submodule.span_le_restrictScalars A _ _ (w090596 h (z t)))
    · have := w835024 (RingHom.ker (eval₂Hom φ x)) (fun a β => C (w (u.1 a) β)) (fun β b => pderiv (u.2 b) (w553143 d F β)) fun ι => n ι u.2
      simp only [C_mul', ← Derivation.map_smul, ← map_sum, hw] at this
      exact this)
  rw [RingHom.mem_ker, map_pow, eval₂Hom_X'] at this
  exact pow_ne_zero e xl this
theorem v791575 [IsLocalRing A] (H : ∀ u r, ∑ t, m u t * eval (z t) (w514042 F r) = if u = r then 1 else 0) : ∃ I, IsUnit (w141780 I F).det := by
  classical
  by_contra! n
  let S := Finset.univ.biUnion fun r => (w514042 F r).support
  have := w835024 (IsLocalRing.maximalIdeal A) (fun u (α : S) => ∑ t, m u t * ∏ i, z t i ^ α.1 i) (fun α r => (w514042 F r).coeff α.1) fun ι => n fun u => ι u
  refine this (Eq.subst (motive := IsUnit) (Matrix.det_one.symm.trans (congrArg Matrix.det (Matrix.ext fun u r => (H u r).symm.trans ?_))) isUnit_one)
  simp only [Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, eval_eq', Finset.sum_coe_sort S fun α => (∏ i, z t i ^ α i) * (w514042 F r).coeff α,
    Finset.sum_subset (Finset.subset_biUnion_of_mem (fun r => (w514042 F r).support) (Finset.mem_univ r)) fun α _ q => by rw [notMem_support_iff.1 q, zero_mul]]
  simp only [mul_comm]
  rfl
omit [Fintype J] in
theorem w620623 {P : MvPolynomial J B} (h : ∀ α, P.coeff α ∈ range ψ) : ∃ Q, map ψ Q = P := by
  choose a ha using h
  exact ⟨∑ α ∈ P.support, monomial α (a α), by simp only [map_sum, map_monomial, ha, ← P.as_sum]⟩
end w675311.E.w263788
