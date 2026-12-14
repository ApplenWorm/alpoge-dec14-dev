import P.M32383
import P.M80079
import P.M83568
import P.M49642

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex
open w581521.w441269 (w254209 w892880 w853093 v201174 v424999 w514042 v568754 w145145 w943200 w258227)
open w581521.W (w039537 w093127 w137743)
open w581521.w926680 (w871141)
variable {D : w063846} {J : w295602 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : w509195 → ι → ℤ}
  {𝔪 : Submodule ℂ (w892880 ι)} {ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι} {σ τ : w509195} {x y : w295602 D.n ℂ} {X Y : w892880 ι}

section
variable {n m : ℕ} (t : Matrix (Fin m) (Fin n) ℚ)
theorem w498826 (v : w295602 n ℚ) : v083616 (t *ᵥ v) = w871141 t *ᵥ v083616 v := funext fun i => by simp [v083616, w871141, mulVec, dotProduct]
theorem w452238 (v : w295602 n ℝ) : v337716 (w039537 t v) = w871141 t *ᵥ v337716 v := funext fun i => by simp [v337716, w039537, w871141, mulVec, dotProduct]
theorem w226551 (σ : w509195) (v : w295602 n ℂ) : S σ (w871141 t *ᵥ v) = w871141 t *ᵥ S σ v :=
  (w768181 σ v _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _))
theorem w613819 (v : w295602 n ℚ) : w231743 E (v083616 v) := fun _ => SubfieldClass.ratCast_mem E _
theorem w315510 {V : Type} [AddCommGroup V] [Module ℂ V] {f g : w295602 n ℂ →ₗ[ℂ] V} (a : ∀ v, f (v083616 v) = g (v083616 v)) (v : w295602 n ℂ) :
    f v = g v := LinearMap.congr_fun ((Pi.basisFun ℂ _).ext fun j => by rw [Pi.basisFun_apply, ← w501138, a]) v
theorem w001390 {ω : w427199 D.n ℚ} (a : ω ∈ w137743 D) (x y : w295602 D.n ℂ) : w871141 ω *ᵥ B D.L x y = B D.L x (w871141 ω *ᵥ y) :=
  w315510 (f := (w871141 ω).mulVecLin ∘ₗ (B D.L).flip y) (g := (B D.L).flip (w871141 ω *ᵥ y)) (fun u =>
    w315510 (f := (w871141 ω).mulVecLin ∘ₗ B D.L (v083616 u)) (g := B D.L (v083616 u) ∘ₗ (w871141 ω).mulVecLin) (fun v => by
      simp only [LinearMap.comp_apply, mulVecLin_apply, ← w498826, ← w721392, mulVec_mulVec, a u]) y) x
theorem w612381 (a2 : w810138.F.w410957) (cm : w296332 E) {c : ℂ} (a : ∀ σ : w509195, (∀ y ∈ E, σ y = y) → σ c = c) : c ∈ E :=
  have := cm.1
  w810138.w954241.v144756 a2 (K := E.toSubfield) (Module.finBasis ℚ E).equivFun.injective.countable a
end
theorem w105234 (s : w943200 𝔪) (a : X ∈ 𝔪) (c : w145145 𝔪 X) : X = 0 := by
  refine Submodule.span_singleton_eq_bot.1 ((s.min (ℂ ∙ X) ((Submodule.span_singleton_le_iff_mem _ _).2 a) fun Y b Z d => ?_).resolve_right
    fun e => s.ne.elim fun Y b => b.2 fun Z d => ?_)
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 d
    rw [mul_smul_comm, smul_mul_assoc, c Y b, sub_self]; exact zero_mem _
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 (e.ge b.1)
    rw [mul_smul_comm, smul_mul_assoc, c Z d]
variable (E ρ) in
def w925012 : Submodule ℂ (w295602 D.n ℂ) := ⨅ (σ : w509195) (_ : ¬ v921748 E σ (.refl ℂ)), (LinearMap.ker ρ).comap (S σ)
theorem w249330 : x ∈ w925012 E ρ ↔ ∀ σ, v921748 E σ (.refl ℂ) ∨ ρ (S σ x) = 0 := by
  simp only [w925012, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]
theorem w367187 (p : v921748 E τ (.refl ℂ)) (a : x ∈ w925012 E ρ) : S τ x ∈ w925012 E ρ := w249330.2 fun σ =>
  (w249330.1 a (τ.trans σ)).imp_left fun q u v w => (congrArg σ (p u v w)).symm.trans (q u v w)
theorem w598919 : v921748 E w391106 (.refl ℂ) := fun _ _ => id

variable (R : w254209 D J E h ν 𝔪 ρ)
include R
theorem w904744 (x y : w295602 D.n ℂ) : ρ (B D.L x y) = ρ x * ρ y - ρ y * ρ x := R.lie x y
theorem w729313 (a : ∀ σ, ρ (S σ x) = ρ (S σ y)) : x = y :=
  sub_eq_zero.1 (R.inj _ fun σ => show ρ (S σ (x - y)) = 0 by rw [map_sub, map_sub, a, sub_self])
theorem w751745 (x : w295602 D.n ℂ) : (ρ x)ᴴ * diagonal h + diagonal h * ρ (S w391106 x) = 0 := R.w313531 x
theorem w006881 (a : diagonal h * X = diagonal h * Y) : X = Y := Matrix.ext fun p q =>
  mul_left_cancel₀ (R.mem.2.2.2 p).2.2 (by rw [← diagonal_mul, a, diagonal_mul])
theorem w196634 (a : (ρ x)ᴴ * diagonal h + diagonal h * Y = 0) : ρ (S w391106 x) = Y :=
  w006881 R (add_left_cancel ((w751745 R x).trans a.symm))
theorem w898305 (σ : w509195) (x : w295602 D.n ℂ) : ρ (S σ.symm (B D.L (v337716 J) x)) =
    σ.symm I • (ρ (S σ.symm x) * v201174 (ν σ) - v201174 (ν σ) * ρ (S σ.symm x)) := by rw [w474321]; exact R.w375690 σ _
omit R in
theorem w945440 (x : w295602 D.n ℂ) (p q : ι) : ρ x p q = ∑ k, x k * ρ (Pi.single k 1) p q := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
theorem w389935 (a : w231743 E x) : w853093 E (ρ x) := fun p q => by
  rw [w945440]; exact sum_mem fun k _ => mul_mem (a k) (R.w536605 k p q)
theorem w467129 (a : ∀ y ∈ E, σ y = y) (x : w295602 D.n ℂ) : ρ (S σ x) = (ρ x).map σ := Matrix.ext fun p q => by
  rw [map_apply, w945440, w945440 x, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, a _ (R.w536605 k p q)]; rfl
theorem w131665 (p : v921748 E σ (.refl ℂ)) (a : ρ x = 0) : ρ (S σ x) = 0 := by
  rcases p.symm.v224196 R.mem.2.1 with k | k
  · rw [w467129 R k, a, Matrix.map_zero _ (map_zero σ)]
  · rw [← w566658 (S σ x)]
    refine w196634 R ?_
    rw [w589823, w467129 R (σ := σ.trans w391106) fun y b => (congrArg star (k y b)).trans (star_star y), a, Matrix.map_zero _ (map_zero _)]
    simp
theorem w065197 (a : x ∈ w925012 E ρ) (b : y ∈ w925012 E ρ) (e : ρ x = ρ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ =>
  (w249330.1 (sub_mem a b) σ).elim (fun p => w131665 R p (by rw [map_sub, e, sub_self])) id)
theorem w575322 (x : w295602 D.n ℂ) (a : y ∈ w925012 E ρ) : B D.L x y ∈ w925012 E ρ := w249330.2 fun σ => (w249330.1 a σ).imp_right fun z => by
  rw [w474321, w904744 R, z]; simp
theorem w977379 (a : X ∈ 𝔪) : ∃ x ∈ w925012 E ρ, ρ x = X := (R.lift X a).imp fun _ b => ⟨w249330.2 b.2, b.1⟩
theorem w316633 : ∃ v, ρ (v083616 v) ≠ 0 := not_forall.1 fun z => R.mem.2.2.1.ne.elim fun X a => a.2 fun Y _ => by
  obtain ⟨x, -, rfl⟩ := w977379 R a.1
  rw [w315510 (g := 0) z]; simp
theorem w119646 : ∃ T : Finset w509195, ∀ τ, ∃ σ ∈ T, v921748 E (σ.trans τ) (.refl ℂ) ∧ ∀ u : w509195 → w295602 D.n ℂ, (∀ σ, u σ ∈ w925012 E ρ) →
    ρ (S τ (∑ σ ∈ T, S σ (u σ))) = ρ (S (σ.trans τ) (u σ)) := by
  obtain ⟨θ, w507880, -, w742904, w321930, T, T1, w074002⟩ := w031609 R.mem.2.1
  refine ⟨T, fun τ => (T1 τ.symm).imp fun σ a => ⟨a.1, w321930 _ _ (τ.eq_symm_apply.1 a.2), fun u b => ?_⟩⟩
  simp only [map_sum, w589823]
  exact Finset.sum_eq_single_of_mem σ a.1 fun σ' c d => (w249330.1 (b σ') (σ'.trans τ)).resolve_left fun p =>
    d (w074002 σ' c σ a.1 ((τ.eq_symm_apply.2 (p θ w507880 w742904)).trans a.2.symm))
theorem w811852 {ω : w427199 D.n ℚ} (a : ω ∈ w137743 D) : ∃ f ∈ E, star f = f ∧ ∀ x, ρ (w871141 ω *ᵥ x) = f • ρ x := by
  obtain ⟨v, w573381⟩ := w316633 R
  obtain ⟨f, y, w223984, y2⟩ : ∃ (f : ℂ) (y : _), ρ y ≠ 0 ∧ ρ (w871141 ω *ᵥ y - f • y) = 0 := by
    by_contra! c
    refine w573381 (((Module.End.iSup_maxGenEigenspace_eq_top (w871141 ω).mulVecLin).ge.trans (iSup_le (a := LinearMap.ker ρ) fun f y b => ?_))
      (Submodule.mem_top (x := v083616 v)))
    replace b := (Module.End.mem_maxGenEigenspace _ _ _).1 b
    obtain ⟨k, b⟩ := b
    induction k generalizing y with
    | zero => rw [show y = 0 from b]; exact zero_mem _
    | succ k ih => exact by_contra fun z => c f y z (ih (w871141 ω *ᵥ y - f • y) (by rw [pow_succ] at b; exact b))
  let g := ρ ∘ₗ ((w871141 ω).mulVecLin - f • .id)
  have hg : ∀ x, g x = ρ (w871141 ω *ᵥ x - f • x) := fun _ => rfl
  have w889255 : ∀ x y, g (B D.L x y) = ρ x * g y - g y * ρ x := fun x y => by rw [hg, hg, w001390 a, ← map_smul, ← map_sub, w904744 R]
  have e := (R.mem.2.2.1.min ((LinearMap.ker g).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X b => by
    obtain ⟨x, -, rfl⟩ := w977379 R b
    rintro _ ⟨y, c, rfl⟩
    exact ⟨_, (w889255 x y).trans (by rw [show g y = 0 from c]; simp), w904744 R x y⟩).resolve_left fun z => w223984 (z.le ⟨y, y2, rfl⟩)
  have k : ∀ x, ρ (w871141 ω *ᵥ x) = f • ρ x := fun x => by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, ← hg]
    refine w105234 R.mem.2.2.1 (R.ran _) fun Y b => ?_
    obtain ⟨y, c, rfl⟩ := e.ge b
    rw [eq_comm, ← sub_eq_zero, ← w889255, v365672, map_neg, w889255, show g y = 0 from c]; simp
  obtain ⟨p, q, d⟩ : ∃ p q, ρ (v083616 v) p q ≠ 0 := by_contra fun z => w573381 (Matrix.ext fun p q => by_contra fun d => z ⟨p, q, d⟩)
  refine ⟨f, ?_, smul_left_injective ℂ w573381 ?_, k⟩
  · rw [(eq_div_iff d).2 (congrFun (congrFun (k (v083616 v)) p) q).symm, ← w498826]
    exact div_mem (w389935 R (w613819 _) p q) (w389935 R (w613819 _) p q)
  · have := w131665 R w598919 (x := w871141 ω *ᵥ v083616 v - f • v083616 v) (by rw [map_sub, map_smul, k, sub_self])
    rw [map_sub, w226551, w768669, w111301, map_sub, map_smul, k, sub_eq_zero] at this
    exact this.symm
variable (a2 : w810138.F.w410957)
include a2
theorem w328083 (a : x ∈ w925012 E ρ) (b : w853093 E (ρ x)) : w231743 E x := fun k => w612381 a2 R.mem.2.1 fun σ c => congrFun
  (w065197 R (w367187 (fun u v _ => c u v) a) a ((w467129 R c x).trans (Matrix.ext fun p q => c _ (b p q)))) k
theorem w871898 (a : X ∈ 𝔪) (b : w853093 E X) (c : Xᴴ * diagonal h + diagonal h * X = 0) : ∃ v, ρ (v083616 v) = X := by
  obtain ⟨x, x1, rfl⟩ := w977379 R a
  obtain ⟨T, hT⟩ := w119646 R
  have k : ∀ τ, ρ (S τ (∑ σ ∈ T, S σ x)) = ρ x := fun τ => by
    obtain ⟨σ, -, p, e⟩ := hT τ
    rw [e _ fun _ => x1]
    rcases p.symm.v224196 R.mem.2.1 with k | k
    exacts [congrArg ρ ((w328083 R a2 x1 b).congr k), (congrArg ρ ((w328083 R a2 x1 b).conj k)).trans (w196634 R c)]
  choose q hq using fun i => w223935 a2 (c := (∑ σ ∈ T, S σ x) i) fun τ => congrFun
    (w729313 R (x := S τ _) fun σ => (k (τ.trans σ)).trans (k σ).symm) i
  exact ⟨q, (congrArg ρ (funext hq)).trans (k (.refl ℂ))⟩
theorem w742493 (Φ : w892880 ι →ₗ[ℂ] w892880 ι) (a : ∀ v, Φ (ρ (v083616 v)) ∈ 𝔪 ∧ w853093 E (Φ (ρ (v083616 v))) ∧
    (Φ (ρ (v083616 v)))ᴴ * diagonal h + diagonal h * Φ (ρ (v083616 v)) = 0) : ∃ t : w427199 D.n ℚ, ∀ x, ρ (w871141 t *ᵥ x) = Φ (ρ x) := by
  choose w hw using fun j => w871898 R a2 (a (Pi.single j 1)).1 (a _).2.1 (a _).2.2
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := ρ ∘ₗ (w871141 _).mulVecLin) (g := Φ ∘ₗ ρ) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one, ← w501138, ← hw]; rfl
theorem w267705 {f : ℂ} (a : f ∈ E) (b : star f = f) : ∃ ω ∈ w137743 D, ∀ x, ρ (w871141 ω *ᵥ x) = f • ρ x := by
  obtain ⟨ω, e⟩ := w742493 R a2 (f • .id) fun v => by
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    refine ⟨𝔪.smul_mem _ (R.ran _), fun p q => mul_mem a (w389935 R (w613819 v) p q), ?_⟩
    have := w751745 R (v083616 v)
    rw [w111301] at this
    rw [conjTranspose_smul, b, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_zero]
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at e
  exact ⟨ω, fun z => ext_iff_mulVec.2 fun v => w865829 (w729313 R fun σ => by
    simp only [← mulVec_mulVec, w721392, w498826 ω, w226551, w474321, e, w904744 R, smul_sub, mul_smul_comm, smul_mul_assoc]), e⟩
omit R
theorem w481399 : w258227 := fun _ _ _ _ _ _ _ _ _ _ R => ⟨fun _ a b => ⟨let ⟨x, c, d⟩ := w977379 R a; ⟨x, d, w328083 R a2 c (by rwa [d]),
  w249330.1 c⟩, w871898 R a2 a b⟩, fun _ => w811852 R, fun _ => w267705 R a2⟩

end w581521.LT.A
