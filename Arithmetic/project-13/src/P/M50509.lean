import P.M54040
import P.M66038
import P.M10645
import P.M00129
import P.M95267
import P.M35502
import P.M39858

noncomputable section
namespace w439130.w078010
open NumberField Matrix
open scoped Classical

namespace w200448

theorem w098786 {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def w139599 (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem w233056 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (w053625 d B *ᵥ a) 0 = d * a 0 := by
  simp [w053625, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem w124312 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (w053625 d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [w053625, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem w236001 (w : FinitePlace F) :
    w094627 (n + 1) w = ((w094627 1 w).prod (w094627 n w)).comap (w139599 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem w733833 (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    w277190 w (w053625 d B) =
      ((w277190 w !![d]).prod (w277190 w B)).comap (w139599 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((w053625 d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, w233056, w124312]
  simp [Matrix.mulVec, dotProduct]

end w200448

theorem w126348 : w200448 := by
  intro F _ _ n w d B
  unfold w180521
  change (w094627 (n + 1) w).relIndex (w277190 w (w053625 d B)) =
    (w094627 1 w).relIndex (w277190 w !![d]) * (w094627 n w).relIndex (w277190 w B)
  rw [w200448.w236001, w200448.w733833,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (w200448.w139599 F n).symm.injective,
    w200448.w098786]

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Matrix
open scoped Classical

namespace w510944

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem w102449 {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem w420464 {U V : Matrix (Fin n) (Fin n) F} (hU : w568947 w U)
    (hV : w568947 w V) : w568947 w (U * V) :=
  ⟨w102449 w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem w773916 (σ : Equiv.Perm (Fin n)) :
    w568947 w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def w446626 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def w396685 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem w995542 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    w568947 w (w446626 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [w446626, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [w446626]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [w446626, hij'.ne, hj]

theorem w040000 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    w568947 w (w396685 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [w396685, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [w396685]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [w396685, hij'.ne', hi]

theorem w738678 : w568947 w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem w795333 {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem w680402 (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    w446626 (fun i => -(C i 0 / C 0 0)) * C * w396685 (fun k => -(C 0 k / C 0 0)) =
      w053625 (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, w446626, w396685, w053625,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end w510944

open w510944 in
theorem w319916 : w510944 := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, w738678 w, w738678 w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [w053625, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with w517777
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [w517777, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have w819175 : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have w357194 : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, w819175]; exact hmax (σ i, τ k)
  have w586385 : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := w819175 ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (w357194 i k) (apply_nonneg w _)
  refine ⟨w446626 (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * w396685 (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    w420464 w (w995542 w _ fun i => hquot i 0) (w773916 w σ),
    w420464 w (w773916 w τ) (w040000 w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← w680402 C hp, w517777]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (w586385 _ _) ?_)
    rw [map_neg_eq_map]
    exact w795333 w (w586385 _ _) (w357194 _ _)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Matrix
open scoped Classical

namespace w395477

variable {F ι : Type} [Field F] {n : ℕ}

theorem w561701 [NumberField F] (w : FinitePlace F) (c b : Fin n → F) (hc : ∀ r, w (c r) ≤ 1)
    (hb : ∀ r, w (b r) ≤ 1) : w (∑ r, c r * b r) ≤ 1 := by
  refine Finset.sum_induction _ (fun x => w x ≤ 1) (fun x y hx hy => ?_) (by simp) ?_
  · exact (FinitePlace.add_le w x y).trans (max_le hx hy)
  · intro r _
    rw [map_mul]
    simpa using mul_le_mul (hc r) (hb r) (by positivity) zero_le_one

theorem v710023 (N : Matrix ι (Fin n) F) (τ : Fin n → ι) (l : ι) (c : Fin n → F)
    (hc : ∀ k, N l k = ∑ r, c r * N (τ r) k) (a : Fin n → F) :
    (N *ᵥ a) l = ∑ r, c r * (N.submatrix τ id *ᵥ a) r := by
  simp only [mulVec, dotProduct, submatrix_apply, id, hc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

end w395477

open w395477 in
theorem w250811 : w395477 := by
  intro hInj w755378 F ι _ _ _ _ n M Φ w hM w557112 hint
  have hN : Function.Injective (Φ w * M).mulVec := by
    intro a b hab
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    exact hM ((mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit w557112))) hab)
  obtain ⟨τ, hτ, hmax, hrows⟩ := w755378 F ι w.1 n (Φ w * M) (hInj F ι n _ hN)
  refine ⟨τ, hτ, hmax, ?_⟩
  ext a
  simp only [w124352, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r => h1 w rfl (τ r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro v w573381 l
    rw [w573381]
    obtain ⟨c, hc, w005232⟩ := hrows l
    rw [v710023 _ τ l c w005232 a]
    exact w561701 w c _ hc h1

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Matrix

theorem w054961 : w180215 := by
  intro w306706 w361885 F ι _ _ _ _ n M Φ G w o hG hinj w557112 hint hbound
  obtain ⟨τ, hτ, -, w181343⟩ := w306706 F ι n M Φ w hinj w557112 hint
  have w219502 := w361885 F n ((Φ w * M).submatrix τ id) w G (hG.trans w181343) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := w219502

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Matrix w231041

namespace w342654

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

omit [Fintype ι] in
theorem w130576 (w : FinitePlace F) (A : Matrix ι (Fin n) F) (a : Fin n → F)
    (hA : ∀ l k, w (A l k) ≤ 1) (ha : ∀ k, w (a k) ≤ 1) (l : ι) : w ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine w393526 w _ _ fun k _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA l k) (ha k) (apply_nonneg w _) zero_le_one

theorem w802486 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (h : ∀ k, Pi.single k 1 ∈ w213331 M Φ) (w : FinitePlace F) (l : ι) (k : Fin n) :
    w ((Φ w * M) l k) ≤ 1 := by
  have hk : ∀ (w : FinitePlace F) l, w (((Φ w * M) *ᵥ Pi.single k 1) l) ≤ 1 := h k
  simpa [Matrix.mulVec_single_one] using hk w l

def w840384 (x : F) (hx : IsIntegral ℤ x) : 𝓞 F := ⟨x, (mem_integralClosure_iff ℤ F).2 hx⟩

omit [NumberField F] in
@[simp] theorem w740030 (x : F) (hx : IsIntegral ℤ x) : (w840384 x hx : F) = x := rfl

theorem v533992 (G : AddSubgroup (Fin n → F)) (N : ℕ) (hN : 0 < N)
    (hG : ∀ a ∈ G, ∀ k, IsIntegral ℤ ((N : F) * a k)) :
    ((w599833 F n).addSubgroupOf G).index ≠ 0 := by
  let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN.ne'
  have : Finite (𝓞 F ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let f : G →+ (Fin n → 𝓞 F ⧸ I) :=
    { toFun := fun a k => Ideal.Quotient.mk I (w840384 ((N : F) * a.1 k) (hG a.1 a.2 k))
      map_zero' := by
        funext k
        simp only [AddSubgroup.coe_zero, Pi.zero_apply, mul_zero]
        exact (Ideal.Quotient.mk I).map_zero
      map_add' := fun a b => by
        funext k
        refine (congrArg (Ideal.Quotient.mk I) ?_).trans (map_add _ _ _)
        exact RingOfIntegers.ext (by simp [mul_add]) }
  have w441061 : f.ker ≤ (w599833 F n).addSubgroupOf G := by
    intro a ha
    rw [AddSubgroup.mem_addSubgroupOf]
    intro k
    have hk := congr_fun ((AddMonoidHom.mem_ker).1 ha) k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hk)
    have hc' : ((w840384 _ (hG a.1 a.2 k) : 𝓞 F) : F) = (((N : 𝓞 F) * c : 𝓞 F) : F) :=
      congrArg _ hc
    rw [w740030] at hc'
    push_cast at hc'
    have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_left_cancel₀ hN' hc']
    exact RingOfIntegers.isIntegral_coe c
  have hf : f.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  exact ne_zero_of_dvd_ne_zero hf (AddSubgroup.index_dvd_of_le w441061)

end w342654

open w342654 in
theorem w239292 : w342654 := by
  intro F ι _ _ _ _ n M Φ S T G G' hst hunit hG hG'
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have ha' : ∀ k, IsIntegral ℤ (a k) := ha
    rw [← SetLike.mem_coe, hG']
    refine ⟨fun w _ l => w130576 w _ a (w802486 hunit w) ?_ l,
      fun w _ k => w794822 w (ha' k)⟩
    exact fun k => w794822 w (ha' k)
  · rw [← SetLike.mem_coe, hG'] at ha
    rw [← SetLike.mem_coe, hG]
    intro w l
    by_cases hw : w ∈ T
    · exact ha.1 w hw l
    · exact w130576 w _ a (w802486 hunit w) (ha.2 w hw) l
  · obtain ⟨N, hN, hden⟩ := w009683 F ι n M Φ S hst
    refine v533992 G N hN fun a ha k => hden a ?_ k
    rw [← hG]
    exact ha

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix
open scoped Classical

namespace w665439
open w231041
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem w190041 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ w277190 w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem w130576 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine w393526 w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem w894993 : w942919 := by
  intro hA w274997 F _ _ n B w G hG w557112 hB
  have w418917 : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ w094627 n w = w599833 F n := by
    ext a
    simp only [AddSubgroup.mem_inf, w418917]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine w346067 fun v => ?_
      by_cases w573381 : v = w
      · subst w573381; exact h2 k
      · exact h1 v w573381 k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => w794822 v (ha k)
      exact ⟨⟨w130576 w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ w094627 n w = w277190 w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((w418917 a).mp ha).1
      · exact w130576 w B hB a ha
    · intro x hx
      choose a w350689 w158765 using fun k => hA F w (x k)
      have hxa : x - a ∈ w094627 n w := fun k => w350689 k
      have haG : a ∈ G := by
        refine (w418917 a).mpr ⟨fun r => ?_, fun v w573381 k => w158765 k v w573381⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((w190041 w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact w130576 w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := w274997 F n w B w557112 hB
  rw [← hcard, w180521]
  apply le_of_eq
  change ((w094627 n w).relIndex (w277190 w B) : ℝ) = ((w599833 F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end w665439

theorem w348000 : w665439 :=
  w208643 w770077
    (w134915 w357198 w092091 w727181 (w432375 w777066)
      (w535135 w009683 w695421 w239292
        (w640703 w238473 w234037 w954757 w126348
          w319916 w268591 w665439.w894993 w092091
          w727181 w250811 w054961)
        w463056 w854541) w610841)

end w439130.w078010

end
