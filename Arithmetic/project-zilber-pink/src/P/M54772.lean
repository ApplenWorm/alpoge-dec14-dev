import P.M77990
import P.M82393

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w761373
open Matrix Finset w581521.w851932 w581521.L w581521.w260135.A Complex
open w234091 (w287700 w283160 v780494)
section
variable {n m : ℕ} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {L : w148367 n} {L' : w148367 m}
theorem w577332 {a b : w295602 n R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b :=
  sub_eq_zero.1 (w585816 fun φ => _root_.funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem w139163 (φ : R →ₗ[ℚ] ℚ) : φ ∘ (0 : w295602 n R) = 0 := _root_.funext fun _ => map_zero φ
theorem v472061 (τ : R →+* R') {α : Matrix (Fin m) (Fin n) ℚ} {t t'} (h : ad L' R t' * w693447 R α = w693447 R α * ad L R t) :
    ad L' R' (τ ∘ t') * w693447 R' α = w693447 R' α * ad L R' (τ ∘ t) := by
  rw [← v620471, ← v620471, ← show (w693447 R α).map τ = w693447 R' α from Matrix.ext fun _ _ => map_ratCast τ _, ← Matrix.map_mul, h, Matrix.map_mul]
end
def w510712 : Prop := ∀ (D D' : w063846) (C : D.v410370) (C' : D'.v410370) σ U α y y' (l : ℕ) [Fact l.Prime] (g : w427199 D.n ℚ_[l]) (g' : w427199 D'.n ℚ_[l]),
  w287700 D D' U α y y' → w646213 C y σ g → w646213 C' y' σ g' → ∀ a ∈ v657442 l U, g *ᵥ a ∈ v657442 l U ∧ g' *ᵥ w693447 _ α *ᵥ a = w693447 _ α *ᵥ g *ᵥ a
theorem w783540 (w207706 : w234091.w931733) (w924829 : F.w311857) (m0 : w234091.v132643) (k : w234091.K) (w130284 : w234091.w825489) (w159225 : w234091.w628073) (pc : w234091.w516496) : w510712 := by
  rintro D D' C C' σ U α y y' l _ g g' w072722 ⟨u, m, t⟩ ⟨u', m', t'⟩ a h
  obtain ⟨E, e, P, w855738, w530770, co⟩ := pc D D' C C'
  obtain ⟨G, w779923⟩ := (w159225 D D' E e w855738).1 U α
  have c := w234091.w566471.w299835 w207706 w924829 m0 k w130284 co ((w530770 σ _ _ fun N => w283160 e (u N) (u' N)).2 ⟨_, _, _, _, _, _, m, m', rfl, rfl,
    fun _ _ _ _ => by simp⟩) ((((w159225 D D' E e w855738).2.2 _ _ G w779923).2.2 _ _).2 w072722)
  have T : w842519 (fun N => w283160 e (u N) (u' N)) (w283160 e g g') := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
    · simpa [w283160] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j
    · simp [w283160]
    · simp [w283160]
    · simpa [w283160] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t' i) j
  have pp : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) a a', φ ∘ v780494 e a a' = v780494 e (φ ∘ a) (φ ∘ a') := fun φ a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [v780494]
  have bp : ∀ a a', w283160 e g g' *ᵥ v780494 e a a' = v780494 e (g *ᵥ a) (g' *ᵥ a') := fun a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [w283160, v780494, mulVec, dotProduct, ← e.sum_comp]
  have q : ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ (g *ᵥ a) ∈ U ∧ φ ∘ (g' *ᵥ w693447 _ α *ᵥ a) = α *ᵥ (φ ∘ (g *ᵥ a)) := fun φ => by
    obtain ⟨x, hx, z⟩ := (w779923 _).1 (w395428.1 (T.w133764 c (v780494 e a (w693447 _ α *ᵥ a)) (w395428.2 fun φ =>
      (w779923 _).2 ⟨_, w395428.1 h φ, by rw [pp, w783970]⟩)) φ)
    rw [bp, pp] at z
    obtain ⟨rfl, z⟩ := Sum.elim_eq_iff.1 (e.symm.surjective.injective_comp_right z)
    exact ⟨hx, z⟩
  exact ⟨w395428.2 fun φ => (q φ).1, w577332 fun φ => (q φ).2.trans (w783970 φ α _).symm⟩
def w924645 (S : w911996) : Prop := w225957 S fun D x k _ _ P => D.w296332 x → v017302 x (v750528 (S.C D) k x P)
theorem w248306 (w553964 : w938007) (t1 : w700457) (w748634 : w234091.w276988) (fin : w383877) (w113447 : w851932.w101002) (w883369 : w234091.w792789) (en : Top.w009005) (ln : w510712) {S : w911996}
    (rc : w065527 S) : w924645 S := by
  intro D x k l _ P h c
  classical
  obtain ⟨D', α, z, U₀, w384715, ⟨-, E, p, pa, -⟩, -⟩ := en D
  obtain ⟨⟨U, w912599, w144888, hU⟩, s1⟩ := w883369 D
  have X := c.1
  have X' := w384715.mem x X
  have e0 : ad D'.L ℝ (w343542 α *ᵥ x + z) * w693447 ℝ α = w693447 ℝ α * ad D.L ℝ x := by
    rw [w512220, Matrix.add_mul, show ad D'.L ℝ z * w693447 ℝ α = 0 from w384715.w481399.1, add_zero, w502135 w384715.lie]; rfl
  have lie : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by
    rw [mulVec_mulVec, w384715.lie, ← mulVec_mulVec]
  obtain ⟨𝔱, mt, -⟩ := w973730 X (w958473 X).2.2 (w864067 c.2)
  obtain ⟨w123008, mt', -⟩ := w973730 X' (U := D'.v804134 z ⊔ (D.v804134 x).map α.mulVecLin) (by
    rw [w384980, w211200, add_comm]
    exact Submodule.add_mem_sup (w791294.2 fun _ h => h.2) ⟨x, (w958473 X).2.2, rfl⟩) (w699883 (w864067 w384715.w481399.2) (by
      rintro _ ⟨a, p, rfl⟩
      refine w860166.2 ?_
      rintro _ ⟨b, q, rfl⟩
      exact (lie b a).symm.trans (by rw [w860166.1 (w864067 c.2 p) b q, mulVec_zero])) (sInf_le ⟨w727087, w990276.2 fun φ => w860166.2 (by
        rintro _ ⟨a, -, rfl⟩
        rw [w605519, ← w194913, mulVecLin_apply, ← w506176, mulVec_mulVec, w384715.w481399.1, zero_mulVec, w139163, neg_zero])⟩))
  generalize w343542 α *ᵥ x + z = x' at X' e0 mt'
  have e1 : ∀ a, ad D'.L ℝ x' *ᵥ w729349 (α *ᵥ a) = w343542 α *ᵥ ad D.L ℝ x *ᵥ w729349 a := fun a => by
    rw [← w506176, mulVec_mulVec, mulVec_mulVec]; exact congrArg (· *ᵥ _) e0
  obtain ⟨k', h', -⟩ := (w113447 D' (S.C D')).2 _ (w337623 mt')
  obtain ⟨H1, H2⟩ := w357615 (w337623 mt') (rc D' _ k' l P h' ⟨E, p, pa⟩ (w337623 mt'))
  have cm : D.w481399 U ≤ D.w481399 (D.v804134 x) := fun a p => ((s1 x X).1 a).2 ((w144888 a).1 p x X)
  have w685942 : ∀ a, ∃ u ∈ U, ∃ c ∈ D.w481399 U, u + c = a := fun a => Submodule.mem_sup.1 (w912599.sup_eq_top.ge trivial)
  have w575353 : ∀ σ : w509195, ad D'.L ℂ (σ ∘ (I • v337716 x')) * w693447 ℂ α = w693447 ℂ α * ad D.L ℂ (σ ∘ (I • v337716 x)) := fun σ => v472061 (σ : ℂ →+* ℂ) (by
    rw [w758509, w758509, Matrix.smul_mul, Matrix.mul_smul]; exact congrArg _ (v472061 ofRealHom e0))
  have up : ∀ t' ∈ v015092 (D'.v804134 x'), ∃ t ∈ v015092 (D.v804134 x), ad D'.L ℂ t' * w693447 ℂ α = w693447 ℂ α * ad D.L ℂ t := fun t' q => by
    rw [w125672 mt'] at q
    induction q using Submodule.span_induction with
    | mem _ h => obtain ⟨σ, rfl⟩ := h; exact ⟨_, w125672 mt ▸ Submodule.subset_span ⟨σ, rfl⟩, w575353 σ⟩
    | zero => exact ⟨0, zero_mem _, by simp [w611040]⟩
    | add _ _ _ _ p q =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, w747348, w583709⟩ := q
      exact ⟨a + b, add_mem a1 w747348, by rw [w512220, w512220, Matrix.add_mul, Matrix.mul_add, a2, w583709]⟩
    | smul r _ _ p =>
      obtain ⟨a, a1, a2⟩ := p
      exact ⟨r • a, Submodule.smul_mem _ r a1, by rw [w758509, w758509, Matrix.smul_mul, Matrix.mul_smul, a2]⟩
  have w595371 : ∀ w, w693447 ℂ α *ᵥ w = 0 → w ∈ v015092 (D.w481399 U) := fun w q => w101330.2 fun φ => (w144888 _).2 (w384715.ker _ (by rw [← w783970, q, w139163]))
  have r1 : ∀ {σ g Y g' Y'}, w892023 (S.C D) x σ g Y → w892023 (S.C D') x' σ g' Y' → ad D'.L ℂ (P.j ∘ Y') * w693447 ℂ α = w693447 ℂ α * ad D.L ℂ (P.j ∘ Y) ∧
      P.j ∘ Y ∈ v015092 (D.w481399 (D.w481399 U)) := fun {σ g Y g' Y'} r r' => by
    have w456038 : ∀ a ∈ D.w481399 U, ad D.L _ Y *ᵥ w161593 _ a = 0 := fun a p => (v201174 w553964 P r.2).v407508 (r.1.v062926 t1 a (cm p))
    refine ⟨v472061 P.j (w075074 fun a => ?_), w346008 _ (w395428.2 fun φ => w860166.2 fun a p => by
      rw [w605519, ← w849442, w456038 a p, w139163, neg_zero])⟩
    obtain ⟨u, p, c, q, rfl⟩ := w685942 a
    rw [← mulVec_mulVec, ← mulVec_mulVec, w696430, mulVec_add, mulVec_add, mulVec_add, w456038 c q, add_zero, w016347 α c,
      (v201174 w553964 P r'.2).v407508 (r'.1.v062926 t1 _ ((((w883369 D').2 x' X').1 _).2 ((e1 c).trans (by rw [(w144888 c).1 q x X, mulVec_zero])))), add_zero]
    exact ((v201174 w553964 P r.2).int (v201174 w553964 P r'.2) (ln D D' _ _ σ U α x x' l g g' ⟨(hU x X).1, X', fun a _ => ⟨fun b _ => lie a b, e1 a⟩⟩ r.1 r'.1)
      (Submodule.subset_span ⟨u, p, rfl⟩)).2
  have w979360 : v750528 (S.C D) k x P ≤ v015092 (D.v804134 x) := both w553964 P w748634 fin h h' fun σ g Y g' Y' r r' q => by
    obtain ⟨t, a, b⟩ := up _ (H1 q)
    obtain ⟨b', d⟩ := r1 r r'
    refine sub_eq_zero.1 (w585816 (v := P.j ∘ Y - t) fun φ => w128633 (L := D.L) D.mem (Matrix.ext_iff_mulVec.2 fun w => ?_)) ▸ a
    obtain ⟨u, p, c, q, rfl⟩ := w685942 w
    have n := w101330.1 (w595371 (ad D.L ℂ (P.j ∘ Y - t) *ᵥ w161593 ℂ u) (by
      rw [mulVec_mulVec, w550753, Matrix.mul_sub, ← b, b', sub_self, zero_mulVec])) φ
    rw [w849442] at n
    rw [mulVec_add, w605519 _ c, w860166.1 (w101330.1 (sub_mem d (w819045 (w848276 cm) a)) φ) c q, neg_zero, add_zero, zero_mulVec]
    refine Submodule.disjoint_def.1 w912599.disjoint _ ?_ n
    obtain ⟨u', p', c', q', e⟩ := w685942 (φ ∘ (P.j ∘ Y - t))
    rw [← e, w512220, add_mulVec, w605519 c', w860166.1 q' u p, neg_zero, add_zero]
    exact (hU x X).1.1.2.1 _ p' _ p
  refine ⟨w979360, fun ι _ m w ω a b => ?_⟩
  choose ω' hω using fun i => w382719 (L := D'.L) (w693447 ℂ α *ᵥ w i)
  have v1 : ∀ i, m i ≠ 0 → ∀ t ∈ v015092 (D.v804134 x), ∀ t', ad D'.L ℂ t' * w693447 ℂ α = w693447 ℂ α * ad D.L ℂ t →
      ad D'.L ℂ t' *ᵥ w693447 ℂ α *ᵥ w i = ω i t • w693447 ℂ α *ᵥ w i := fun i n t p t' e => by
    rw [mulVec_mulVec, e, ← mulVec_mulVec, (a i n).2 t p, mulVec_smul]
  have key : ∀ t ∈ v015092 (D.v804134 x), ∀ t', ad D'.L ℂ t' * w693447 ℂ α = w693447 ℂ α * ad D.L ℂ t →
      (∑ i, ((if w693447 ℂ α *ᵥ w i = 0 then 0 else m i : ℚ) : ℂ) • ω' i) t' = (∑ i, (m i : ℂ) • ω i) t := fun t p t' e => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases n : m i = 0
    · simp [n]
    split_ifs with s
    · simp [(smul_eq_zero.1 (((a i n).2 t p).symm.trans (w384097 cm p (w595371 _ s)))).resolve_right (a i n).1]
    · simp [hω i s t' _ (v1 i n t p t' e)]
  have := H2 ι _ _ ω' (fun i n => by
    have n := ite_ne_left_iff.1 n
    refine ⟨n.1, fun t' q => ?_⟩
    obtain ⟨t, p, e⟩ := up t' q
    rw [hω i n.1 t' _ (v1 i n.2.symm t p t' e), v1 i n.2.symm t p t' e])
    (both w553964 P w748634 fin h' h fun σ g' Y' g Y r' r q => (key _ (w979360 q) _ (r1 r r').1).trans (b q))
  refine (w125672 mt).trans_le (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => ?_))
  exact (key _ (w125672 mt ▸ Submodule.subset_span ⟨σ, rfl⟩) _ (w575353 σ)).symm.trans (this (w125672 mt' ▸ Submodule.subset_span ⟨σ, rfl⟩))

end w581521.w260135.w761373
