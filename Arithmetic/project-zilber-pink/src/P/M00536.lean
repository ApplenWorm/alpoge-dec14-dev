import P.M54671
import P.M54618
import P.M02392
import P.M23711

set_option autoImplicit false
noncomputable section
namespace w581521.w882884.w915899
open Matrix w581521.w397618 w581521.w243304 w581521.L
open w933418 (v921748 w940399 Eqv w524132 w277309 v083616 v159054 v261831)
open w581521.v169275

section
variable {P Q : ∀ p, v921748 p → Prop} {a : ℂ}
theorem w423463 (h : w119390 P) (k : ∀ p v, p.Prime → P p v → Q p v) : w119390 Q :=
  h.imp fun _ a => ⟨a.1, fun p c d V l l' => k p _ c (a.2 p c d V l l')⟩
theorem w675419 (h : w119390 P) (k : w119390 Q) : w119390 fun p v => P p v ∧ Q p v :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l l' => ⟨b p i (mt (·.mul_right N) j) V l l', d p i (mt (·.mul_left M) j) V l l'⟩⟩
theorem w782594 (N : ℕ) : w119390 fun p _ => N < p := ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem w376479 {ι : Type} [Finite ι] {P : ι → ∀ p, v921748 p → Prop} (h : ∀ i, w119390 (P i)) : w119390 fun p v => ∀ i, P i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l l' i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l l'⟩
theorem w344757 (h : a ∈ w340002) : w119390 fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := w389279 (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, w925854 a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact w586507 this
theorem w907868 {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : v327689 w340002.toSubalgebra.toSubring A) : w119390 fun _ v => v327689 v.V.toSubring A :=
  w376479 fun i => w376479 fun j => w344757 (h i j)
theorem w119200 {n : ℕ} {S : Set (w427199 n ℚ)} {X} (h : X ∈ Submodule.span ℚ S) : w119390 fun _ v => ∀ A B : w427199 n ℂ,
    (∀ s ∈ S, v327689 v.V.toSubring (A * v083616 s * B)) → v327689 v.V.toSubring (A * v083616 X * B) := by
  induction h using Submodule.span_induction with
  | mem x m => exact w423463 (w782594 0) fun _ _ _ _ _ _ k => k x m
  | zero => exact w423463 (w782594 0) fun _ _ _ _ _ _ _ _ _ => by simp
  | add x y _ _ a b =>
    refine w423463 (w675419 a b) fun _ _ _ c A B k => ?_
    rw [show v083616 (x + y) = v083616 x + v083616 y from map_add (Rat.castHom ℂ).mapMatrix x y, mul_add, add_mul]
    exact (c.1 A B k).add (c.2 A B k)
  | smul t x _ a =>
    refine w423463 (w675419 a (w344757 (SubfieldClass.ratCast_mem w340002 t))) fun _ _ _ c A B k => ?_
    rw [show v083616 (t • x) = (t : ℂ) • v083616 x from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, smul_mul_assoc]
    exact (c.1 A B k).smul c.2
end

theorem w504400 {n p : ℕ} [Fact p.Prime] {F : Type} [Field F] [DecidableEq F] (ι : ZMod p →+* F) {ω K : w427199 n (ZMod p)} {E E' : w427199 n F}
    {a : Fin n → F} (s : F) (i : E' * E = 1) (e : ω.map ι = E * diagonal a * E') (c : Fintype.card {j // a j = s} ≤ 3)
    (w419095 : ωᵀ * K = K * ω) (k : K.det ≠ 0) : ∃ W : Submodule (ZMod p) (w295602 n (ZMod p)), Module.finrank (ZMod p) W ≤ 3 ∧
      (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ K *ᵥ y = 0) → x = 0) ∧ ∀ x, ι ∘ (ω *ᵥ x) = s • ι ∘ x → x ∈ W := by
  by_cases h : s ∈ ι.fieldRange
  swap
  · refine ⟨⊥, by simp, fun x m _ => m, fun x q => funext fun j => by_contra fun n => h ⟨(ω *ᵥ x) j / x j, ?_⟩⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero ι).2 n)]
    exact congrFun q j
  obtain ⟨t, rfl⟩ := h
  have i' := mul_eq_one_comm.1 i
  have m : ∀ d d' : Fin n → F, E * diagonal d * E' * (E * diagonal d' * E') = E * diagonal (fun j => d j * d' j) * E' := fun d d' => by
    rw [← diagonal_mul_diagonal]; simp only [mul_assoc]; rw [← mul_assoc E', i, one_mul]
  have o : (ω - t • 1).map ι = E * diagonal (fun j => a j - ι t) * E' := by
    rw [← diagonal_sub, mul_sub, sub_mul, ← e, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, i']
    ext x y; simp [one_apply, apply_ite ι]
  have pr : ∀ {l : Type} (X : Matrix (Fin n) l (ZMod p)), (ω - t • 1) * X = 0 →
      E * diagonal (fun j => if a j = ι t then 1 else 0) * E' * X.map ι = X.map ι := fun X z => by
    have := congrArg (fun Y : Matrix _ _ _ => (E * diagonal (fun j => (a j - ι t)⁻¹) * E' : Matrix _ _ _) * (Y.map ι : Matrix _ _ F)) z
    simp only [Matrix.map_mul, o, ← Matrix.mul_assoc _ _ (X.map ι), m, Matrix.map_zero _ (map_zero ι), Matrix.mul_zero] at this
    rw [← add_zero (_ * X.map ι), ← this, ← Matrix.add_mul, ← add_mul, ← mul_add, diagonal_add, show diagonal _ = 1 from congrArg _
      (funext fun j => by by_cases q : a j = ι t <;> simp [q, sub_eq_zero]), mul_one, i', Matrix.one_mul]
  refine ⟨LinearMap.ker (ω - t • 1).mulVecLin, ?_, fun x hx q => ?_, fun x q => ?_⟩
  · set W := LinearMap.ker (ω - t • 1).mulVecLin
    let b := Module.finBasis (ZMod p) W
    obtain ⟨g, r⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    have u := congrArg (fun f => (LinearMap.toMatrix b b f).map ι) r
    simp only [LinearMap.toMatrix_comp b (Pi.basisFun _ _) b, LinearMap.toMatrix_id, Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)] at u
    rw [← pr (LinearMap.toMatrix b _ W.subtype) (Matrix.ext fun x y => by
      simpa [mul_apply, LinearMap.toMatrix_apply, mulVec, dotProduct] using congrFun (show (ω - t • 1) *ᵥ _ = 0 from (b y).2) x)] at u
    have := congrArg rank u
    rw [rank_one, Fintype.card_fin] at this
    refine this ▸ (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)))
    simpa [rank_diagonal] using c
  · have d : LinearMap.ker (ω - t • 1).mulVecLin ⊔ LinearMap.range (ω - t • 1).mulVecLin = ⊤ :=
      Submodule.eq_top_of_disjoint _ _ ((add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker _)).ge (Submodule.disjoint_def.2 (by
        rintro _ z ⟨y, rfl⟩
        have := pr ((ω - t • 1) * replicateCol Unit y) (by
          rw [← replicateCol_mulVec, ← replicateCol_mulVec]; exact (congrArg _ z).trans replicateCol_zero)
        rw [Matrix.map_mul, ← Matrix.mul_assoc, congrArg (_ * ·) o, m, show diagonal _ = 0 from (congrArg _ (funext fun j => by
          by_cases q : a j = ι t <;> simp [q])).trans diagonal_zero, mul_zero, zero_mul, Matrix.zero_mul, ← Matrix.map_mul] at this
        exact funext fun j => ι.injective ((congrFun₂ this j ()).symm.trans (map_zero ι).symm)))
    refine eq_zero_of_vecMul_eq_zero k (dotProduct_eq_zero _ fun y => ?_)
    obtain ⟨w, hw, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (d.ge (Submodule.mem_top (x := y)))
    rw [← dotProduct_mulVec, mulVec_add, dotProduct_add, q w hw, zero_add, mulVecLin_apply, mulVec_mulVec,
      show K * (ω - t • 1) = (ω - t • 1)ᵀ * K by simp [mul_sub, sub_mul, w419095], ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      show (ω - t • 1) *ᵥ x = 0 from hx, zero_dotProduct]
  · exact funext fun j => ι.injective (by simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using congrFun q j)

variable {D : w063846} {𝔱 : w508236 D.n} {ρ : w816339 D 𝔱} {p M d : ℕ} {v : v921748 p} {σ : Fin ρ.r} {β β' δ : w427199 D.n ℚ} {γ : w473129 D.n}
theorem w399548 {R : Type} [CommRing R] {z : w427199 D.n R} (h : ∀ t, z * ad D.L R t = ad D.L R t * z) : zᵀ * w825663 D.L R = w825663 D.L R * z := by
  have e : ∀ t, ad D.L R (z *ᵥ t) = z * ad D.L R t := fun t => ext_iff_mulVec.2 fun w => by
    rw [w605519, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, w605519 t, mulVec_neg]
  exact w307637 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, w891079, w891079, e, e, h a, mul_assoc]
theorem w661033 (ρ : w816339 D 𝔱) (R : Type) [CommRing R] : (ρ.ω.map Int.cast)ᵀ * w825663 D.L R = w825663 D.L R * ρ.ω.map Int.cast := by
  have := congrArg (Int.castRingHom R).mapMatrix (w399548 ρ.w481399.2.1)
  rw [map_mul, map_mul] at this
  exact this
open w234091.w674209 in
theorem w489657 (w207706 : w234091.w931733) (d : 3 ∣ M) (h : γ ∈ D.w499190 M) {z : w427199 D.n ℤ} (c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) : γ.1 * z = z * γ.1 := by
  obtain ⟨a, b⟩ := ((w229411 D M).1 γ).1 h
  have k : ∀ z, w290879 (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := w902996 w207706 (w396750 D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => w234091.w608540) (fun _ _ => γ.mul_inv ▸ w234091.w608540) (w234091.w825642 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨w180654 (w204346 c) _, _, fun x => ?_, k z⟩) z c _ (k z)
  · conv_rhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.w954675.v308409 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
theorem w745033 (γ : w473129 D.n) : (w277309 γ.1)⁻¹ = w277309 γ⁻¹.1 := inv_eq_right_inv (w619373 γ).1
theorem w316940 (h : γ ∈ D.w499190 M) : w940399 D D 1 (w277309 γ.1) := by
  have k : ∀ γ ∈ D.w499190 M, D.Hom D (w277309 γ.1) := fun γ h => ((w229411 D M).2 γ (((w229411 D M).1 γ).1 h).1).2.2
  rw [w991203, w745033, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (w619373 γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem w555943 {n : ℕ} (A : w427199 n ℤ) : v083616 (w277309 A) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w446092 {n : ℕ} {S : Subring ℂ} (A : w427199 n ℤ) : v327689 S (v083616 (w277309 A)) := w555943 A ▸ fun _ _ => intCast_mem S _
theorem w984563 : β ∈ ρ.H v.V p M σ ↔ w940399 D D p β ∧ Eqv p M β 1 ∧ Commute β (w277309 ρ.ω) ∧
    v327689 v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * v083616 β) ∧ ¬ v327689 v.V.toSubring (v083616 β) := by
  simp only [v327689, not_forall]; rfl
theorem w287521 (h : Commute β (w277309 ρ.ω)) : (ρ.ω.map Int.cast - ρ.a σ • 1) * v083616 β = v083616 β * (ρ.ω.map Int.cast - ρ.a σ • 1) := by
  rw [← w555943, sub_mul, mul_sub, ← w728465, ← w728465, h.eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
theorem w223749 (h : w940399 D D d β) {z} (c : Commute β z) : Commute β⁻¹ z := show β⁻¹ * z = z * β⁻¹ by
  linear_combination (norm := noncomm_ring) w840396 h * z * β⁻¹ - β⁻¹ * z * w518282 h - β⁻¹ * c.eq * β⁻¹
theorem w090977 (h : w940399 D D d β) : w825663 D.L ℂ * v083616 β⁻¹ = (v083616 β)ᵀ * w825663 D.L ℂ := by
  conv_lhs => rw [← (w320326 h).w825663 (w233892 h), mul_assoc, w233892 h, mul_one]
theorem w310585 {S : Subring ℂ} : v327689 S (w825663 D.L ℂ) := fun _ _ => intCast_mem _ _
section
variable (k : (w825663 D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem w484959 {X : w427199 D.n ℂ} (h : v327689 v.V.toSubring (w825663 D.L ℂ * X)) : v327689 v.V.toSubring X := fun i j =>
  w310585.w333840 (x := fun i => X i j) k (inv_mul_cancel₀ (w084195 D.mem)) (fun i => h i j) i
theorem w887911 (h : β ∈ ρ.H v.V p M σ) : β⁻¹ ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := w984563.1 h
  refine w984563.2 ⟨w991288 a, w136838 ?_, w223749 a c, w484959 k ?_, fun m => n (w484959 k ?_)⟩
  · have := w039007 (j := 1) ((pow_one p).symm ▸ (w991203.1 a).2.2.2.2.2) b
    rwa [w840396 a, mul_one] at this
  · rw [w287521 (w223749 a c), ← mul_assoc, w090977 a, mul_assoc, show w825663 D.L ℂ * (ρ.ω.map Int.cast - ρ.a σ • 1) =
      (ρ.ω.map Int.cast - ρ.a σ • 1)ᵀ * w825663 D.L ℂ by simp [mul_sub, sub_mul, w661033], ← mul_assoc, ← transpose_mul]
    exact v327689.mul (fun i j => e j i) w310585
  · rw [← w657196 a, w090977 (w991288 a)]
    exact v327689.mul (fun i j => m j i) w310585
theorem w840257 (h : β ∈ ρ.H v.V p M σ) (m : ∀ i, v327689 v.V.toSubring (v083616 β⁻¹ * v083616 (ad D.L ℚ (Pi.single i 1)) * v083616 β)) : False := by
  refine (w984563.1 (w887911 k h)).2.2.2.2 (w484959 k fun i j => ?_)
  have e := m j
  rw [show v083616 (ad D.L ℚ _) = _ from w600122 (Rat.castHom ℂ) _, ← (w320326 (w991288 h.1)).w819044 (w625542 h.1),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (w825663 D.L ℂ * v083616 β⁻¹) i j = Pi.single i 1 ⬝ᵥ w825663 D.L ℂ *ᵥ v083616 β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], w891079]
  refine sum_mem fun y _ => (v327689.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem w108332 (w207706 : w234091.w931733) (d : 3 ∣ M) (g : γ ∈ D.w499190 M) (h : β ∈ ρ.H v.V p M σ) : w277309 γ.1 * β ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := w984563.1 h
  have o : Commute (w277309 γ.1) (w277309 ρ.ω) := (w418333 ..).symm.trans ((congrArg w277309 (w489657 w207706 d g ρ.w481399.2.1)).trans (w418333 ..))
  refine w984563.2 ⟨one_mul p ▸ w138600 (w316940 g) a, w104452 ?_ b, o.mul_left c, ?_, fun m => n ?_⟩
  · simpa only [w086039, one_mul] using w742393 (j := 1) ((pow_one p).symm ▸ (w991203.1 a).2.2.2.2.1) (w418969 (((w229411 D M).1 γ).1 g).2)
  · rw [w728465, ← mul_assoc, w287521 o, mul_assoc]; exact (w446092 _).mul e
  · simpa only [← w728465, ← mul_assoc, ← w745033, w840396 (w316940 g), one_mul] using (w446092 γ⁻¹.1).mul m
theorem w748516 (ρ : w816339 D 𝔱) : ∃ (E E' : w427199 D.n ℂ) (t : Fin D.n ≃ Fin ρ.r × Fin 3), E' * E = 1 ∧ v327689 w340002.toSubalgebra.toSubring E ∧
    v327689 w340002.toSubalgebra.toSubring E' ∧ (∀ i j, E i j = ρ.e (t j) i) ∧
      ∀ (X : w427199 D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ ρ.e i = l i • ρ.e i) → X = E * diagonal (l ∘ t) * E' := by
  let t := (Pi.basisFun ℂ (Fin D.n)).indexEquiv ρ.e
  let e := ρ.e.reindex t.symm
  let E : w427199 D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have r : ∀ j, e j = ρ.e (t j) := ρ.e.reindex_apply _
  have q : v327689 w340002.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (show IsAlgebraic ℚ (e j i) from r j ▸ ρ.alg _ i)
  refine ⟨E, _, t, i, q, fun a j => q.w333840 (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (w340002.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => (i' ▸ v327689.v122109 : v327689 _ (E * _)) a j) a, fun a j => congrFun (r j) a, fun X l h => ?_⟩
  rw [show E * diagonal (l ∘ t) = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans
    (congrFun (show X *ᵥ e j = l (t j) • e j from r j ▸ h _) a).symm), mul_assoc, i', mul_one]
theorem w833227 {S : Subring ℂ} {E E' : w427199 D.n ℂ} (i : E' * E = 1) (a : v327689 S E) (a' : v327689 S E') {l : Fin D.n → ℂ} :
    v327689 S (E * diagonal l * E') ↔ ∀ j, l j ∈ S := by
  refine ⟨fun h j => ?_, fun h => (a.mul fun x y => ?_).mul a'⟩
  · simpa only [← mul_assoc, i, one_mul, mul_assoc _ E' E, mul_one, diagonal_apply_eq] using (a'.mul h).mul a j j
  · rw [diagonal_apply]; split_ifs; exacts [h x, zero_mem _]

open IsLocalRing in
theorem o097893 (w207706 : w234091.w931733) (w389817 : w343389) (w292208 : w558234) (w915672 : w815129) : w375998 := fun D 𝔱 ρ M M0 w654583 w109547 => by
  classical
  obtain ⟨E, E', t, i, w770846, w082116, -, dg⟩ := w748516 ρ
  have w191678 := dg _ _ ρ.w481399.2.2
  have am : ∀ {S : Subring ℂ}, v327689 S E → v327689 S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (w833227 i a a').1 (w191678 ▸ w555943 ρ.ω ▸ w446092 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  obtain ⟨N, w314287, H⟩ := w675419 (w675419 (w782594 M) (w675419 (w907868 w770846) (w907868 w082116))) (w675419 (w675419 (w344757 (w340002.inv_mem (w310585 (D := D) (S := w340002.toSubalgebra.toSubring)).det))
    (w376479 fun σ => w376479 fun τ => w344757 (w340002.inv_mem (w340002.sub_mem (am w770846 w082116 σ) (am w770846 w082116 τ)))))
      (w376479 fun j => w119200 (w389817 D M M0 w654583 w109547 (Pi.single j 1))))
  refine ⟨N, w314287, fun p hp d V l σ => ?_⟩
  obtain ⟨⟨w641148, a, a'⟩, ⟨k, u⟩, sp⟩ := H p hp d V l l
  obtain ⟨v, rfl⟩ : ∃ v : v921748 p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have := Nat.le_of_dvd M0 w654583
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using w942729 m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have m768693 : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (m768693 β ▸ w887911 k h), fun γ m => ?_, by_contra fun n => w840257 k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact w108332 w207706 w654583 b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, m768693, e] at b
      rw [← w728465, ← w728465]
      exact (congrArg (fun X => v327689 _ (v083616 X)) b).mpr (w446092 _)
    have := Fact.mk hp
    have := w532367 (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : w427199 D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : w427199 D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (w191678.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have w451517 : ∀ (R : Type) [CommRing R], (w825663 D.L R).det = (w825663 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, w247127, w187560, w850106⟩ := w504400 ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.w481399.1.ne n)) (u _ _) ((w620971 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (w661033 ρ _) (fun z => nu (w084195 D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((w451517 _).symm.trans z)
        rw [w451517, e, Int.cast_mul, Int.cast_natCast]; exact w942729 (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := w915672 _ p _ W (by omega) w804354 w247127 w187560
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have w433707 : ∀ {B B' : w427199 D.n ℤ} {β β'}, w277309 B = (p : ℚ) • β → w277309 B' = (p : ℚ) • β' → w277309 (Bᵀ * w825663 D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * w825663 D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [w418333, w418333, show w277309 Bᵀ = (w277309 B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let w688233 := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, w277309 B = (p : ℚ) • μ β ∧ w217210 (p ^ 2) (Bᵀ * w825663 D.L ℤ * B) 0 ∧
      ∃ u : w295602 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, w688233 β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := w984563.1 h
      obtain ⟨-, w747348, w583709, -, ⟨B, eB⟩, -⟩ := w991203.1 b
      have o : Bᵀ * w825663 D.L ℤ * B = (p : ℤ) ^ 2 • w825663 D.L ℤ := w096662 (by rw [w433707 eB eB, L.w954675.w825663 w583709.1 w747348, w693582]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ w825663 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, w825663, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have w164545 : B.map Int.cast = (p : ℂ) • v083616 (μ β) := (w555943 B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have w482496 : ∀ j, x j ∈ W := fun j => w850106 _ (funext fun y => by
        have := (w620971 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : w427199 D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * v083616 (μ β) : w427199 D.n ℂ) := by
            rw [← mul_smul_comm, ← w164545, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (w942729 (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * v083616 (μ β) y j by simpa [e] using congrFun₂ w164545 y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (w482496 j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (w482496 j) _ (w482496 j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨w825663 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, w688233 β s → w688233 β' s → v327689 v.V.toSubring (v083616 ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using w292208 _ p _ B B' s hp (by omega) w804354 (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : w277309 (of Z) = (μ β)ᵀ * w825663 D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (w433707 e e') x y))
      refine w484959 k ?_
      have := w446092 (S := v.V.toSubring) (of Z)
      rwa [o, w728465, w728465, show v083616 (w825663 D.L ℚ) = w825663 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show v083616 (μ β)ᵀ = (v083616 (μ β))ᵀ from rfl, ← w090977 h.1, mul_assoc, ← w728465] at this
    choose! y hy using fun s (h : ∃ β, w688233 β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := w728312 hp (Nat.coprime_of_lt_prime M0.ne' w641148 hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (w104452 c'.1.2.1 (w136838 h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, m768693, e, ← mul_assoc, w840396 c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using w509195.w257273 ρ.wt (w320326 hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (v083616 δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (w124005 δ _).symm.trans (congrArg v337716 ((w506176 δ a).trans (congrArg w729349 (f a m))))) (ρ.tor τ)
  have w333905 := dg _ _ hx
  have w944199 : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk w333905 fun j => w944199 _
  obtain ⟨-, h1, h2, h3, -⟩ := w991203.1 hk
  have q' := w300222 (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (w991203.1 h).2.2.2.2.1.choose_spec (w991203.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (w717904 (v := v) hp co h).le w454151
  have r' := (w717904 (v := v) hp co (w991288 h)).le w454151
  refine w984563.2 ⟨w597554 hp v co h (w991288 h) (w991203.2 ⟨hp.pos, h1, h2, h3, w048594 hp hk c1, w048594 hp (w991288 hk) c2⟩) (w086039.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (w223749 h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((w728465 ..).trans (Eq.trans ?_ (w728465 ..).symm))
    exact w509195.w231635 ρ.e fun j => by simp only [w555943, ← mulVec_mulVec, ρ.w481399.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [w728465, w728465, ← mul_assoc, ← mul_assoc, w287521 c, mul_assoc (v083616 η), dg (_ * v083616 δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.w481399.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((w833227 i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (w586507 (by simp [w944199, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← w728465, ← w728465, mul_assoc, mul_assoc, w840396 h, mul_one, ← mul_assoc, w840396 h, one_mul, w333905, w833227 i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (w586507 ?_) l
    simpa [w944199] using w389279 (this (t.symm (σ, 2)))

end w581521.w882884.w915899
