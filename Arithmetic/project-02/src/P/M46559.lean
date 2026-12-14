import P.M40721
import P.M16529

section

open w403962.w732699
namespace w595962

open Matrix

variable {g c : ℕ}

structure w780547 (Ω : Matrix (Fin g) (Fin g) ℂ) (e : w340506 (Fin g) →ₗ[ℝ] w340506
    (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, w635763 Ω (e a) = N *ᵥ w635763 Ω a
  adjoint : ∀ a b, w040172 (e a) b = w040172 a (e b)
  idempotent : ∀ a, e (e a) = e a

structure w825309 (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ)
    (T : w340506 (Fin c) →ₗ[ℝ] w340506 (Fin g)) :
    Prop where
  w499241 : w021954 Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, w635763 Ω (T a) = A *ᵥ w635763 Ω' a
  form : ∀ a b, w040172 (T a) (T b) = w040172 a b
  integral : ∀ a l, T a = w099752 l → ∃ l', a = w099752 l'

def w213331 (g : ℕ) : AddSubgroup (w340506 (Fin g)) :=
  (AddMonoidHom.mk' w099752 w340534).range

def w489908 (Λ : AddSubgroup (w340506 (Fin g))) : AddSubgroup (w340506 (Fin g)) where
  carrier := {b | w101243 Λ b}
  add_mem' := w101243.add
  zero_mem' _ _ := ⟨0, by simp [w040172]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [w684154, e, Int.cast_neg]⟩

def w900959 : Prop :=
  ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (w340506 (Fin g)))
  (S : Set (w340506 (Fin g) → ℂ)), w021954 Ω → Even N → N ≠ 0 →
    (∀ F ∈ S, w884518 N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, w780547 Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (w100696 g N ^ 2).factorial • (x - e x) = (N : ℝ) • w099752 l

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Filter Topology

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)} {T : w340506 (Fin c) →ₗ[ℝ] w340506
    (Fin g)} {Λ : AddSubgroup (w340506 (Fin g))}

theorem w750543.w023778 {k : ℝ} {F : w340506 (Fin g) → ℂ} (hF : w547856 Ω k F)
    {v w : w340506 (Fin g)}
    (hw : w635763 Ω w = Complex.I • w635763 Ω v) (zero : ∀ t : ℝ, F (t • v) = 0) (t : ℝ) :
      F (t • w) = 0 := by
  obtain ⟨f, hf, h⟩ := hF
  have w464246 : AnalyticOnNhd ℂ (fun z : ℂ => f (z • w635763 Ω v)) Set.univ := fun z _ =>
    (hf.comp (differentiable_id.smul_const _)).analyticAt z
  have real : ∀ s : ℝ, f ((s : ℂ) • w635763 Ω v) = 0 := fun s => by
    have := zero s
    rw [h, w731808] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
  have lim : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (f := fun s : ℝ => (s : ℂ))
      fun s hs => by simpa using hs
  have all := w464246.eq_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const
    (lim.frequently (Frequently.of_forall real))
  rw [h, w731808, hw, smul_smul, congrFun all (t * Complex.I), mul_zero]

private theorem w297792 (a : w340506 (Fin g)) (i : Fin g) :
    (w635763 Ω a i).re = (Ω.map Complex.re *ᵥ a.1 + a.2) i := by
  simp [w635763, w903786, mulVec, dotProduct]

private theorem w164997 (a : w340506 (Fin g)) (i : Fin g) :
    (w635763 Ω a i).im = (Ω.map Complex.im *ᵥ a.1) i := by
  simp [w635763, w903786, mulVec, dotProduct]

private theorem w812158 {a b : w340506 (Fin g)}
    (h : w635763 Ω b = Complex.I • w635763 Ω a) :
    Ω.map Complex.re *ᵥ b.1 + b.2 = -(Ω.map Complex.im *ᵥ a.1) ∧
      Ω.map Complex.im *ᵥ b.1 = Ω.map Complex.re *ᵥ a.1 + a.2 :=
  ⟨funext fun i => by rw [← w297792, h, Pi.neg_apply, ← w164997]; simp,
    funext fun i => by rw [← w164997, h, ← w297792]; simp⟩

private theorem w323130 (h : w021954 Ω) {a b x y : w340506
    (Fin g)} (hb : w635763 Ω b = Complex.I • w635763 Ω a)
    (hy : w635763 Ω y = Complex.I • w635763 Ω x) :
    w040172 b x = b.1 ⬝ᵥ Ω.map Complex.im *ᵥ y.1 + x.1 ⬝ᵥ Ω.map Complex.im *ᵥ a.1 := by
  have s : (Ω.map Complex.re *ᵥ b.1) ⬝ᵥ x.1 = b.1 ⬝ᵥ Ω.map Complex.re *ᵥ x.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq]
  rw [w040172, (w812158 hy).2, eq_sub_of_add_eq' (w812158 hb).1,
    sub_dotProduct, neg_dotProduct, s,
    dotProduct_add, dotProduct_comm x.1]
  ring

private theorem w907807 (h : w021954 Ω) {a b x y : w340506
    (Fin g)} (hb : w635763 Ω b = Complex.I • w635763 Ω a)
    (hy : w635763 Ω y = Complex.I • w635763 Ω x) :
      w040172 b x = w040172 y a := by
  have s : ∀ u v : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ v = v ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq, dotProduct_comm]
  rw [w323130 h hb hy, w323130 h hy hb, s b.1,
    s x.1]

private theorem w246541 (h : w021954 Ω) {a b : w340506 (Fin g)}
    (hb : w635763 Ω b = Complex.I • w635763 Ω a)
    (zero : w040172 b a = 0) : a = 0 := by
  have nonneg : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u => h.2.posSemidef.dotProduct_mulVec_nonneg u
  have eq : ∀ u : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ u ≤ 0 → u = 0 := fun u hu =>
    by_contra fun w713276 => (h.2.dotProduct_mulVec_pos w713276).not_ge hu
  rw [w323130 h hb hb] at zero
  have h₁ := eq a.1 (by linarith [nonneg b.1])
  have h₂ := eq b.1 (by linarith [nonneg a.1])
  have h₃ := (w812158 hb).2
  rw [h₁, h₂, mulVec_zero, mulVec_zero, zero_add] at h₃
  exact Prod.ext h₁ h₃.symm

private def w755264 (g : ℕ) : LinearMap.BilinForm ℝ (w340506 (Fin g)) :=
  LinearMap.mk₂ ℝ w040172 w857453 w549011
    w799320 w369214

private theorem w431304 (a b : w340506 (Fin g)) : w755264 g a b = w040172 a b := rfl

theorem w432881 (h : w021954 Ω) (W : Submodule ℝ (w340506 (Fin g)))
    (hW : ∀ v ∈ W, ∀ w, w635763 Ω w = Complex.I • w635763 Ω v → w ∈ W) :
      ∃ e, w780547 Ω e ∧ ∀ x, e x = x ↔ x ∈ W := by
  obtain ⟨P, hP⟩ := h.w643088
  have w513829 : ∀ a, w635763 Ω (P.symm (Complex.I • P a)) = Complex.I • w635763 Ω a :=
    fun a => by
    rw [← hP, P.apply_symm_apply]
  have refl : (w755264 g).IsRefl := fun a b hab => by
    rw [w431304] at hab ⊢
    rw [w196356, hab, neg_zero]
  have hc : IsCompl W ((w755264 g).orthogonal W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx =>
        Subtype.ext (w246541 h (w513829 x) (hx ⟨_, hW x x.2 _ (w513829 x)⟩)))
  have w050415 :
    ∀ y ∈ (w755264 g).orthogonal W, P.symm (Complex.I • P y) ∈ (w755264 g).orthogonal W :=
    fun y hy w hw => by
      rw [w431304, w196356, w907807 h (w513829 y) (w513829 w),
        neg_eq_zero]
      exact hy _ (hW w hw _ (w513829 w))
  obtain ⟨e, left, right⟩ : ∃ e : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g), (∀ x ∈ W, e x = x) ∧
      ∀ x ∈ (w755264 g).orthogonal W, e x = 0 :=
    ⟨W.projection _ hc, fun x => Submodule.projection_apply_of_mem_left hc,
      fun x => Submodule.projection_apply_of_mem_right hc⟩
  have split : ∀ x, ∃ u ∈ W, ∃ v ∈ (w755264 g).orthogonal W, u + v = x := fun x =>
    Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top)
  have mem : ∀ x, e x ∈ W := fun x => by
    obtain ⟨u, hu, v, w573381, rfl⟩ := split x
    rwa [map_add, left u hu, right v w573381, add_zero]
  have comm : ∀ z, P (e (P.symm (Complex.I • z))) = Complex.I • P (e (P.symm z)) := fun z => by
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨u, hu, v, w573381, rfl⟩ := split x
    rw [P.symm_apply_apply, map_add, smul_add, map_add, map_add, map_add e, left u hu, right v w573381,
      left _ (hW u hu _ (w513829 u)), right _ (w050415 v w573381), add_zero, add_zero, P.apply_symm_apply]
  let L : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ :=
    { toFun := fun z => P (e (P.symm z))
      map_add' := fun _ _ => by simp
      map_smul' := fun c z => by
        have parts : ∀ z : Fin g → ℂ, c • z = c.re • z + c.im • Complex.I • z := fun z => by
          conv_lhs => rw [← c.re_add_im, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [RingHom.id_apply, parts, parts, ← comm]
        simp }
  refine ⟨e, ⟨⟨LinearMap.toMatrix' L, fun a => ?_⟩, fun a b => ?_, fun a => left _ (mem a)⟩,
    fun x => ⟨fun hx => hx ▸ mem x, left x⟩⟩
  · rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [L]
  · obtain ⟨u, hu, v, w573381, rfl⟩ := split a
    obtain ⟨u', hu', v', hv', rfl⟩ := split b
    rw [map_add, map_add, left u hu, right v w573381, left u' hu', right v' hv', add_zero, add_zero,
      w857453,
      w799320, w196356 u' v,
        show w040172 u v' = 0 from hv' u hu, show w040172 u' v = 0 from w573381 u' hu',
      neg_zero]

theorem w780547.v777765 (h : w780547 Ω e) : w780547 Ω (LinearMap.id - e) := by
  obtain ⟨A, hA⟩ := h.linear
  refine ⟨⟨1 - A, fun a => ?_⟩, fun a b => ?_, fun a => by simp [h.idempotent]⟩
  · rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_add_neg, w489543, w130166, hA,
      sub_mulVec,
      one_mulVec, sub_eq_add_neg]
  · have := h.adjoint a b
    rw [← w431304, ← w431304] at this ⊢
    simp [this]

private theorem w881944 (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    w099752 (l - l') = w099752 l - w099752 l' := by
  ext <;> simp [w099752]

private theorem w226040 (w : w340506 (Fin g)) {U : Set (w340506 (Fin g))}
    (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ l, n • w - w099752 l ∈ U := by
  let F : ℕ → (Fin g → ℤ) × (Fin g → ℤ) := fun n => (fun i => ⌊(n • w).1 i⌋, fun i => ⌊(n • w).2 i⌋)
  have w236842 : ∀ n, n • w - w099752 (F n) ∈ Metric.closedBall (0 : w340506 (Fin g)) 1 :=
    fun n => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
      pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le,
      fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le⟩
  obtain ⟨x, -, φ, hφ, lim⟩ := (isCompact_closedBall (0 : w340506 (Fin g)) 1).tendsto_subseq w236842
  have := (lim.comp (tendsto_add_atTop_nat 1)).sub lim
  rw [sub_self] at this
  obtain ⟨k, hk⟩ := (this.eventually_mem hU).exists
  have lt : φ k < φ (k + 1) := hφ k.lt_succ_self
  refine ⟨φ (k + 1) - φ k, Nat.sub_ne_zero_of_lt lt, F (φ (k + 1)) - F (φ k), ?_⟩
  convert hk using 1
  rw [w881944, sub_nsmul _ lt.le]
  simp only [Function.comp_apply]
  abel

theorem w780547.w625975 (h : w780547 Ω e)
    (discrete : ∀ K, IsCompact K →
      {y ∈ K | ∃ l, y = w099752 l - e (w099752 l)}.Finite) :
    ∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (w099752 l) = w099752 l' := by
  classical
  obtain ⟨U, hU, fixed⟩ : ∃ U ∈ 𝓝 (0 : w340506 (Fin g)), ∀ w, e w = w → ∀ l,
    w - w099752 l ∈ U → e (w099752 l) = w099752 l := by
    have fin := (discrete _ (isCompact_closedBall (0 : w340506 (Fin g)) 1)).subset
      (Set.sdiff_subset (t := {0}))
    have cont : Continuous fun x => e x - x := e.continuous_of_finiteDimensional.sub continuous_id
    refine ⟨_, cont.continuousAt.preimage_mem_nhds (by
      simpa only [map_zero, sub_zero] using inter_mem (Metric.closedBall_mem_nhds
        (0 : w340506 (Fin g)) one_pos)
        (fin.isClosed.isOpen_compl.mem_nhds fun k => k.2 rfl)), fun w hw l hl => ?_⟩
    rw [Set.mem_preimage, map_sub, hw, sub_sub_sub_cancel_left] at hl
    by_contra w713276
    exact hl.2 ⟨⟨hl.1, l, rfl⟩, fun k => w713276 (sub_eq_zero.1 k).symm⟩
  have span : ∀ y, e y ∈ Submodule.span ℝ {x | e x = x ∧ ∃ l, x = w099752 l} := fun y => by
    refine (Submodule.closed_of_finiteDimensional _).closure_subset
      (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨n, hn, l, hl, hl'⟩ :=
      w226040 (e y) (inter_mem hU (Metric.ball_mem_nhds 0 hε))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ⟨(n : ℝ)⁻¹ • w099752 l, Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fixed _ (by rw [map_nsmul, h.idempotent]) l hl, l, rfl⟩), ?_⟩
    rw [mem_ball_zero_iff] at hl'
    rw [dist_eq_norm, ← inv_smul_smul₀ (zero_lt_one.trans_le hn').ne' (e y), ← smul_sub, norm_smul,
      Nat.cast_smul_eq_nsmul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by
      simpa using inv_le_one_of_one_le₀ hn')).trans_lt hl'
  obtain ⟨b, hb, hs, li⟩ := exists_linearIndependent ℝ {x | e x = x ∧ ∃ l, x = w099752 l}
  have small : ∀ᶠ x in 𝓝 (0 : w340506 (Fin g)), ∀ w ∈ b, |w755264 g w x| < 1 :=
    (eventually_all_finite li.setFinite).2 fun w _ =>
      (w755264 g w).continuous_of_finiteDimensional.abs.continuousAt.eventually_lt
        continuousAt_const (by simp)
  have w038678 : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (w099752 l) = w099752 l' := fun l => by
    obtain ⟨n, hn, l', hl, hl'⟩ := w226040 (e (w099752 l)) (inter_mem hU small)
    refine ⟨n, hn, l', sub_eq_zero.1 ?_⟩
    have fix : e (n • e (w099752 l)) = n • e (w099752 l) := by
      rw [map_nsmul, h.idempotent]
    have fix' : e (n • e (w099752 l) - w099752 l') = n • e
      (w099752 l) - w099752 l' := by rw [map_sub, fix, fixed _ fix l' hl]
    have zero : ∀ w ∈ Submodule.span ℝ b,
      w755264 g w (n • e (w099752 l) - w099752 l') = 0 := fun w hw => by
      refine Submodule.span_le
        (p := LinearMap.ker ((w755264 g).flip (n • e (w099752 l) - w099752 l'))).2
        (fun w hw => ?_) hw
      obtain ⟨hw₁, k, rfl⟩ := hb hw
      have lt := hl' _ hw
      change w755264 g (w099752 k) (n • e (w099752 l) - w099752 l') = 0
      rw [map_sub, map_nsmul, w431304, w431304, ← h.adjoint, hw₁,
        w699023, w699023,
        nsmul_eq_mul] at lt ⊢
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast lt)
    generalize n • e (w099752 l) - w099752 l' = x at fix' zero
    have key := zero _ (hs ▸ span (x.2, -x.1))
    rw [w431304, h.adjoint, fix', w040172, neg_dotProduct, sub_neg_eq_add] at key
    have p : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ u := fun u => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
      (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
  choose n hn m hm using w038678
  obtain ⟨s, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ s, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (s : Set _))
    using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by
      rw [hk, mul_nsmul, hm, w896139, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [w677266]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [w340534, w340534, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [w896139, w896139, map_smul, smul_comm, hk]⟩

end w595962

end
