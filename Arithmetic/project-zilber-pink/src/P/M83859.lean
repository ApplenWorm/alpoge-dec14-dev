import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex
variable {n m r : ℕ} {L : w148367 n} {L' : w148367 m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

abbrev w509195 := ℂ ≃+* ℂ
def w391106 : w509195 := starRingAut
theorem w527429 (a : ℂ) : w391106 a = star a := rfl
variable (L) in
def B : w295602 n ℂ →ₗ[ℂ] w295602 n ℂ →ₗ[ℂ] w295602 n ℂ := LinearMap.mk₂ ℂ (fun x y => ad L ℂ x *ᵥ y) (fun x y z => by rw [w512220, add_mulVec])
  (fun c x y => by rw [w758509, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
def S (σ : w509195) : w295602 n ℂ →ₛₗ[σ.toRingHom] w295602 n ℂ :=
  ⟨⟨fun x => σ ∘ x, fun _ _ => funext fun _ => map_add σ _ _⟩, fun _ _ => funext fun _ => map_mul σ _ _⟩
def w231743 (E : IntermediateField ℚ ℂ) (x : w295602 n ℂ) : Prop := ∀ k, x k ∈ E
def v921748 (E : IntermediateField ℚ ℂ) (σ ρ : w509195) : Prop := ∀ a ∈ E, star a = a → σ a = ρ a
section
variable (σ ρ : w509195) (x y z : w295602 n ℂ)
theorem w532108 : B L x y = ad L ℂ x *ᵥ y := rfl
theorem v365672 : B L x y = -B L y x := w605519 x y
theorem w346350 : B L x x = 0 := w567354 x
theorem w707046 : B L x (B L y z) = B L (B L x y) z + B L y (B L x z) := v511422 x y z
theorem w768669 (c : ℂ) : S σ (c • x) = σ c • S σ x := funext fun _ => map_mul σ _ _
theorem w474321 : S σ (B L x y) = B L (S σ x) (S σ y) := funext fun i =>
  show σ ((ad L ℂ x *ᵥ y) i) = (ad L ℂ (σ ∘ x) *ᵥ σ ∘ y) i by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem w768181 (M : Matrix (Fin m) (Fin n) ℂ) : S σ (M *ᵥ x) = M.map σ *ᵥ S σ x := funext fun i =>
  show σ ((M *ᵥ x) i) = (M.map σ *ᵥ σ ∘ x) i by simp [mulVec, dotProduct]
theorem w589823 : S σ (S ρ x) = S (ρ.trans σ) x := rfl
theorem w225435 : S σ.symm (S σ x) = x := funext fun _ => σ.symm_apply_apply _
theorem w233855 : S σ (S σ.symm x) = x := funext fun _ => σ.apply_symm_apply _
theorem w566658 : S w391106 (S w391106 x) = x := funext fun _ => star_star _
theorem w434389 (y : w295602 n ℝ) : S w391106 (v337716 y) = v337716 y := funext fun _ => conj_ofReal _
theorem w442634 (u v : w295602 n ℝ) : v337716 (ad L ℝ u *ᵥ v) = B L (v337716 u) (v337716 v) := by rw [w532108, w108612, w801708]
theorem w369817 : Function.Injective (v337716 (n := n)) := fun _ _ e => funext fun i => ofReal_injective (congrFun e i)
variable {σ ρ x y z}
theorem w699584 (h : x ≠ 0) : S σ x ≠ 0 := fun e => h (by rw [← w225435 σ x, e, map_zero])
theorem v029958 (h : S w391106 x = x) : ∃ y, v337716 y = x := ⟨fun i => (x i).re, funext fun i => conj_eq_iff_re.1 (congrFun h i)⟩
theorem w231743.congr (h : w231743 E x) (a : ∀ a ∈ E, ρ a = σ a) : S ρ x = S σ x := funext fun k => a _ (h k)
theorem w231743.conj (h : w231743 E x) (a : ∀ a ∈ E, ρ a = star (σ a)) : S ρ x = S w391106 (S σ x) := funext fun k => a _ (h k)
theorem w231743.w169351 (h : w231743 E x) (cm : w296332 E) (σ : w509195) : S w391106 (S σ x) = S σ (S w391106 x) := funext fun k => (cm.2.2 σ _ (h k)).2.symm
theorem w231743.add (h : w231743 E x) (h' : w231743 E y) : w231743 E (x + y) := fun k => add_mem (h k) (h' k)
theorem w231743.smul {c : ℂ} (a : c ∈ E) (h : w231743 E x) : w231743 E (c • x) := fun k => mul_mem a (h k)
theorem w231743.w059037 (h : w231743 E x) (h' : w231743 E y) : w231743 E (B L x y) := fun i =>
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun k _ => mul_mem (by
    rw [ad, Matrix.sum_apply]
    exact sum_mem fun l _ => mul_mem (h l) (intCast_mem E _)) (h' k)
theorem w787156 {J : w295602 n ℝ} {μ : ℤ} (h : B L (v337716 J) x = (I * μ) • x) : B L (v337716 J) (S w391106 x) = (I * (-μ : ℤ)) • S w391106 x := by
  rw [← w434389 J, ← w474321, h, w768669, w527429]; simp
theorem w333080 {μ ν : ℤ} (h : (I * μ) • x = (I * ν) • x) (d : x ≠ 0) : μ = ν :=
  Int.cast_injective (mul_left_cancel₀ I_ne_zero (smul_left_injective ℂ d h))
theorem w110118 (cm : w296332 E) {a : ℂ} (h : a ∈ E) : star a ∈ E := (cm.2.2 w391106 a h).1
theorem v921748.symm (h : v921748 E σ ρ) : v921748 E ρ σ := fun u v w => (h u v w).symm
theorem v921748.v224196 (cm : w296332 E) (h : v921748 E σ ρ) : (∀ a ∈ E, ρ a = σ a) ∨ ∀ a ∈ E, ρ a = star (σ a) := by
  obtain ⟨b, w747348, w583709⟩ := cm.2.1
  obtain ⟨d, d1, d2, d3⟩ : ∃ d ∈ E, d ≠ 0 ∧ star d = -d := ⟨b - star b, sub_mem w747348 (w110118 cm w747348),
    fun e => w583709 (conj_eq_iff_im.1 (sub_eq_zero.1 e).symm), by simp⟩
  have k := h (d * d) (mul_mem d1 d1) (by simp [d3])
  have u : ∀ a ∈ E, σ a + star (σ a) = ρ a + ρ (star a) ∧ σ d * (σ a - star (σ a)) = ρ d * (ρ a - ρ (star a)) := fun a m => by
    rw [← (cm.2.2 σ a m).2, ← map_add, ← map_add, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
    exact ⟨h _ (add_mem m (w110118 cm m)) (by simp [add_comm]), h _ (mul_mem d1 (sub_mem m (w110118 cm m))) (by
      rw [star_mul', d3, star_sub, star_star]; ring)⟩
  have z : (2 : ℂ) * ρ d ≠ 0 := mul_ne_zero two_ne_zero ((map_ne_zero ρ).2 d2)
  rw [map_mul, map_mul] at k
  refine (mul_self_eq_mul_self_iff.1 k).imp (fun e a m => mul_left_cancel₀ z ?_) fun e a m => mul_left_cancel₀ z ?_
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
end

theorem w031609 (cm : w296332 E) : ∃ θ ∈ E, IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : w509195, σ θ = ρ θ → v921748 E σ ρ) ∧
    ∃ T : Finset w509195, (∀ ρ : w509195, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  have := cm.1
  let K : IntermediateField ℚ ℂ := E ⊓ (w391106.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField
    fun q => map_ratCast w391106 q
  have : FiniteDimensional ℚ K := .of_injective (IntermediateField.inclusion (inf_le_left : K ≤ E)).toLinearMap
    (IntermediateField.inclusion_injective inf_le_left)
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ K
  have al : IsAlgebraic ℤ (t : ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))
  obtain ⟨N, w314287, hN⟩ := al.exists_integral_multiple
  have t2 : star (t : ℂ) = t := t.2.2
  refine ⟨N • t, zsmul_mem t.2.1 N, hN, by rw [star_zsmul, t2], fun σ ρ e a a1 a2 => ?_, ?_⟩
  · rw [map_zsmul, map_zsmul] at e
    have : K ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q =>
        (map_ratCast σ q).trans (map_ratCast ρ q).symm := by
      rw [← IntermediateField.lift_top ℚ K, ← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
      exact smul_right_injective ℂ w314287 e
    exact this ⟨a1, a2⟩
  · obtain ⟨p, p1, p2⟩ := hN
    generalize N • (t : ℂ) = θ at *
    have f : (Set.range fun σ : w509195 => σ θ).Finite := (p.rootSet_finite ℂ).subset (by
      rintro _ ⟨σ, rfl⟩
      exact (Polynomial.mem_rootSet_of_ne p1.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom θ p).trans
        ((congrArg _ p2).trans (map_zero _))))
    obtain ⟨s, hs⟩ := (Set.surjOn_image (fun σ : w509195 => σ θ) Set.univ).exists_bijOn_subset
    have g := (f.subset (Set.image_subset_range _ s)).of_finite_image hs.2.injOn
    exact ⟨g.toFinset, fun ρ => (hs.2.surjOn ⟨ρ, trivial, rfl⟩).imp fun σ a => ⟨g.mem_toFinset.2 a.1, a.2⟩,
      fun σ a ρ b => hs.2.injOn (g.mem_toFinset.1 a) (g.mem_toFinset.1 b)⟩

section
variable {V W : Submodule ℂ (w295602 n ℂ)} {e f : Fin r → w295602 n ℂ} {c : Fin r → ℂ} {x y : w295602 n ℂ} {σ ρ : w509195}
variable (L V W) in
def v159054 : Submodule ℂ (w295602 n ℂ) := ⨅ v ∈ V, W.comap ((B L).flip v)
theorem w413617 : x ∈ v159054 L V W ↔ ∀ v ∈ V, B L x v ∈ W := by simp [v159054, Submodule.mem_iInf]
theorem w322848 (h : W ≤ V) : Lie.Sub L (v159054 L V W) := fun x a y b => w413617.2 fun v m => by
  rw [show B L (w059037 L ℂ x y) v = _ from eq_sub_of_add_eq (w707046 x y v).symm]
  exact sub_mem (w413617.1 a _ (h (w413617.1 b v m))) (w413617.1 b _ (h (w413617.1 a v m)))
theorem w107538 (s : Lie.Sub L V) (h : ∀ v ∈ V, ∀ w ∈ W, B L v w ∈ W) (x : w295602 n ℂ) : Lie.Sub L (V ⊓ W.comap (B L x)) :=
  fun u a v b => ⟨s u a.1 v b.1, show B L x (B L u v) ∈ W by
    rw [w707046, v365672]; exact add_mem (neg_mem (h v b.1 _ a.2)) (h u a.1 _ b.2)⟩
theorem w176082 (s : Lie.Sub L V) (σ : w509195) : Lie.Sub L (V.comap (S σ)) := fun u a v b =>
  show S σ (B L u v) ∈ V by rw [w474321]; exact s _ a _ b
theorem w430322 {g : w295602 m ℂ →ₗ[ℂ] w295602 n ℂ} (h : ∀ u v, g (B L' u v) = B L (g u) (g v)) (s : Lie.Sub L V) :
    Lie.Sub L' (V.comap g) := fun u a v b => show g (B L' u v) ∈ V by rw [h]; exact s _ a _ b
variable (L e f) in
def w492572 : Submodule ℂ (w295602 n ℂ) := sInf {W | Lie.Sub L W ∧ ∀ i, e i ∈ W ∧ f i ∈ W}
theorem w712775 : Lie.Sub L (w492572 L e f) := fun x a y b => Submodule.mem_sInf.2 fun W h =>
  h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h)
theorem w073974 (a : x ∈ w492572 L e f) (b : y ∈ w492572 L e f) : B L x y ∈ w492572 L e f := w712775 x a y b
theorem w706950 (i : Fin r) : e i ∈ w492572 L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).1
theorem w582439 (i : Fin r) : f i ∈ w492572 L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).2
theorem w418082 (s : Lie.Sub L W) (h : ∀ i, e i ∈ W ∧ f i ∈ W) : w492572 L e f ≤ W := sInf_le ⟨s, h⟩
theorem w351015 (h : ∀ v ∈ w492572 L e f, ∀ w ∈ W, B L v w ∈ W) (a : ∀ i, B L x (e i) ∈ W ∧ B L x (f i) ∈ W) : x ∈ v159054 L (w492572 L e f) W :=
  w413617.2 fun _ m => (w418082 (w107538 w712775 h x) (fun i => ⟨⟨w706950 i, (a i).1⟩, w582439 i, (a i).2⟩) m).2
theorem w555336 (s : Lie.Sub L W) (h : ∀ i, S σ (e i) ∈ W ∧ S σ (f i) ∈ W) (a : x ∈ w492572 L e f) : S σ x ∈ W := w418082 (w176082 s σ) h a
theorem w994386 : ∀ v ∈ V, ∀ w ∈ (⊥ : Submodule ℂ (w295602 n ℂ)), B L v w ∈ (⊥ : Submodule ℂ (w295602 n ℂ)) := fun v _ w z => by
  rw [show w = 0 from z, map_zero]; exact zero_mem _

variable (L E A e f c) in
structure w279396 : Prop where
  two : ∀ i, A i i = 2
  e0 : ∀ i, e i ≠ 0
  w470490 : ∀ i, w231743 E (e i)
  w187845 : ∀ i, w231743 E (f i)
  w302158 : ∀ i, S w391106 (e i) = c i • f i
  he : ∀ i j, B L (B L (e j) (f j)) (e i) = (A i j : ℂ) • e i
  w160708 : ∀ i j, i ≠ j → B L (e i) (f j) = 0
variable (L E e f) in
def w890150 : Prop := ∀ σ : w509195, v921748 E σ (.refl ℂ) ∨ ∀ i j, B L (S σ (e i)) (e j) = 0 ∧ B L (S σ (e i)) (f j) = 0
namespace w279396
variable (t : w279396 L E A e f c) (i j : Fin r)
include t
theorem v130047 : c i ≠ 0 := left_ne_zero_of_smul (t.w302158 i ▸ w699584 (t.e0 i))
theorem w085608 : f i ≠ 0 := right_ne_zero_of_smul (t.w302158 i ▸ w699584 (t.e0 i))
theorem v273172 : B L (B L (e i) (f i)) (e i) = (2 : ℂ) • e i := by rw [t.he, t.two]; simp
theorem v750528 : B L (e i) (f i) ≠ 0 := fun z => smul_ne_zero two_ne_zero (t.e0 i) ((t.v273172 i).symm.trans (by rw [z]; simp))
theorem v054026 : star (c i) = c i := by
  have a : star (c i) • S w391106 (f i) = e i := by rw [← w527429, ← w768669, ← t.w302158, w566658]
  have b : star (c i) • S w391106 (B L (e i) (f i)) = -c i • B L (e i) (f i) := by
    rw [w474321, ← map_smul, a, t.w302158, map_smul, LinearMap.smul_apply, v365672, smul_neg, neg_smul]
  have d := congrArg (fun v => star (c i) • B L (e i) (S w391106 v)) (t.v273172 i)
  have k := w707046 (L := L) (B L (e i) (f i)) (e i) (f i)
  rw [w346350, t.v273172, map_smul, LinearMap.smul_apply] at k
  beta_reduce at d
  rw [w474321, ← map_smul, ← LinearMap.smul_apply, ← map_smul, b, w768669, t.w302158, map_ofNat] at d
  simp only [map_smul, LinearMap.smul_apply] at d
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (t.v130047 i)) (smul_left_injective ℂ (t.v750528 i) (by
    beta_reduce; linear_combination (norm := module) (c i * c i) • k - d))
theorem sf : S w391106 (f i) = (c i)⁻¹ • e i := by
  rw [eq_inv_smul_iff₀ (t.v130047 i), ← t.v054026, ← w527429, ← w768669, ← t.w302158, w566658]
theorem v156606 : S w391106 (B L (e i) (f i)) = -B L (e i) (f i) := by
  rw [w474321, t.w302158, t.sf, map_smul, map_smul, LinearMap.smul_apply, inv_smul_smul₀ (t.v130047 i), v365672]
theorem v229546 : B L (B L (e j) (f j)) (f i) = -(A i j : ℂ) • f i := by
  have d := congrArg (S w391106) (t.he i j)
  rw [w474321, t.v156606, w768669, t.w302158, map_intCast, map_smul, map_neg, LinearMap.neg_apply, smul_comm] at d
  rw [neg_smul, ← smul_right_injective _ (t.v130047 i) d, neg_neg]
theorem v674267 : B L (B L (e i) (f i)) (B L (e j) (f j)) = 0 := by rw [w707046, t.he, t.v229546]; simp
theorem w879939 (cm : w296332 E) : c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (t.w085608 i)
  rw [(eq_div_iff a).2 (congrFun (t.w302158 i) k).symm]
  exact div_mem (w110118 cm (t.w470490 i k)) (t.w187845 i k)
theorem v785579 (σ : w509195) : S σ (f i) = (σ (c i))⁻¹ • S (w391106.trans σ) (e i) := by
  rw [← w589823, t.w302158, w768669, inv_smul_smul₀ ((map_ne_zero σ).2 (t.v130047 i))]
theorem w347130 (a : x ∈ w492572 L e f) : S w391106 x ∈ w492572 L e f := w555336 w712775 (fun i =>
  ⟨by rw [t.w302158]; exact Submodule.smul_mem _ _ (w582439 i), by rw [t.sf]; exact Submodule.smul_mem _ _ (w706950 i)⟩) a
theorem w670427 (cm : w296332 E) (p : v921748 E σ (.refl ℂ)) (a : x ∈ w492572 L e f) : S σ x ∈ w492572 L e f := by
  have : ∀ v ∈ w492572 L e f, w231743 E v → S σ v ∈ w492572 L e f := fun v a b => (v921748.v224196 cm p.symm).elim
    (fun k => by rw [b.congr k]; exact a) fun k => by rw [b.conj k]; exact t.w347130 a
  exact w555336 w712775 (fun i => ⟨this _ (w706950 i) (t.w470490 i), this _ (w582439 i) (t.w187845 i)⟩) a
theorem w067924 (F : w890150 L E e f) (p : ¬ v921748 E σ ρ) (a : x ∈ w492572 L e f) (b : y ∈ w492572 L e f) : B L (S σ x) (S ρ y) = 0 := by
  have k : ∀ τ : w509195, v921748 E τ (σ.trans ρ.symm) → ∀ i, S τ (e i) ∈ v159054 L (w492572 L e f) ⊥ := fun τ q i =>
    w351015 w994386 ((F τ).resolve_left (fun s => p fun u v w =>
      ρ.symm_apply_eq.1 ((q u v w).symm.trans (s u v w))) i)
  have := w413617.1 (w555336 (σ := σ.trans ρ.symm) (w322848 bot_le) (fun i => ⟨k _ (fun _ _ _ => rfl) i, by
    rw [t.v785579]; exact Submodule.smul_mem _ _ (k _ (fun u _ w => (congrArg (σ.trans ρ.symm) w :)) i)⟩) a) y b
  rw [← w233855 ρ (S σ x), ← w474321, w589823, show B L _ y = 0 from this, map_zero]
theorem mk' (cm : w296332 E) (w133764 : w661643 A ∧ 0 < r) (F : w890150 L E e f) {J : w295602 n ℝ} {μ : w509195 → Fin r → ℤ}
    (h : ∀ σ i, B L (v337716 J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ w492572 L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : w290982 L J E A ⊤, P.v359527 ∧ P.μ = μ := by
  have w504903 : ∀ x, x ∈ v015092 (⊤ : w508236 n) := fun x => w101330.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, w133764, fun i => ⟨t.e0 i, fun k => ⟨t.w470490 i k, t.w187845 i k⟩, t.w302158 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.w160708 i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => w504903 _, fun _ _ => w504903 _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => w555336 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.v785579]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W w247127 w187560 σ i j => (F σ).elim
    (fun p => w418082 w247127 w187560 (w073974 (t.w670427 cm p (w706950 i)) (w706950 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : v921748 E σ (.refl ℂ)
  · rcases v921748.v224196 cm p.symm with k | k
    · rw [((t.w470490 i).w059037 (t.w187845 i)).congr k]; exact t.v674267 i j
    · rw [((t.w470490 i).w059037 (t.w187845 i)).conj k, show S w391106 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.v156606 i, map_neg, LinearMap.neg_apply, t.v674267, neg_zero]
  · exact t.w067924 F p (w073974 (w706950 i) (w582439 i)) (w073974 (w706950 j) (w582439 j))
end w279396
end

variable {J : w295602 n ℝ} {U : w508236 n} (P : w290982 L J E A U) {σ ρ : w509195}
theorem w881442 : w279396 L E A P.e P.f P.c := ⟨P.w133764.1.two, fun i => (P.mem i).1, fun i k => ((P.mem i).2.1 k).1,
  fun i k => ((P.mem i).2.1 k).2, fun i => (P.mem i).2.2, fun i j => (P.rel i j).1.trans (Int.cast_smul_eq_zsmul ℂ _ _).symm,
  fun i j => (P.rel i j).2⟩
theorem w375690 (σ : w509195) (i : Fin r) : B L (v337716 J) (S σ (P.e i)) = (I * P.μ σ i) • S σ (P.e i) := P.w375690 σ i
theorem w390467 (h : ∀ a ∈ E, ρ a = σ a) : P.μ ρ = P.μ σ := funext fun i => w333080
  (by rw [← w375690, ((w881442 P).w470490 i).congr h, w375690]) (w699584 (σ := ρ) ((w881442 P).e0 i))
theorem w826265 (h : ∀ a ∈ E, ρ a = star (σ a)) : P.μ ρ = -P.μ σ := funext fun i => w333080
  (by rw [← w375690, ((w881442 P).w470490 i).conj h, w787156 (w375690 P σ i)]; rfl) (w699584 (σ := ρ) ((w881442 P).e0 i))
theorem w641150 (cm : w296332 E) (σ : w509195) (i : Fin r) : B L (v337716 J) (S σ (P.f i)) = -(I * P.μ σ i) • S σ (P.f i) := by
  rw [(w881442 P).v785579, map_smul, w375690, w826265 P (σ := σ) fun a m => (cm.2.2 σ a m).2, smul_comm]; simp
theorem gen {W : Submodule ℂ (w295602 n ℂ)} (s : Lie.Sub L W) (h : ∀ σ i, S σ (P.e i) ∈ W) : v015092 U ≤ W := P.gen.2 ⟨s, h⟩
theorem w329597 : w492572 L P.e P.f ≤ v015092 U := w418082 P.gen.1.1 fun i => ⟨P.gen.1.2 (.refl ℂ) i,
  show S (.refl ℂ) _ ∈ _ from (w881442 P).v785579 i _ ▸ Submodule.smul_mem _ _ (P.gen.1.2 _ i)⟩
theorem w001567 {x y : w295602 n ℂ} (a : x ∈ v015092 U) (b : y ∈ w492572 L P.e P.f) : B L x y ∈ w492572 L P.e P.f := by
  have k : ∀ σ i j, B L (S σ (P.e i)) (P.e j) ∈ w492572 L P.e P.f := P.w001567 _ w712775 fun i => ⟨w706950 i, w582439 i⟩
  refine w413617.1 (gen P (w322848 le_rfl) (fun σ i => w351015 w712775 fun j => ⟨k σ i j, ?_⟩) a) y b
  have := (w881442 P).w347130 (k (σ.trans w391106) i j)
  rwa [w474321, ← w589823 w391106 σ, w566658, (w881442 P).w302158, map_smul, Submodule.smul_mem_iff _ ((w881442 P).v130047 j)] at this

end w581521.LT.A
