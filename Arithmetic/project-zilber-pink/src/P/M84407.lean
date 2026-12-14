import P.M34373

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E w581521.E.w344946 w581521.Top.U Module NumberField
open w581521.w234091 (w892880 w001289)
open w581521.LT.A.K (w997872 w399985 w346857 w315486 w033576 w547646)
open W (w748115 w039537 v699051)
open Algebra (adjoin)
section
variable {F : Type} [Field F] [NumberField F] {D₀ D : w063846} {l : ℕ} [Fact l.Prime] {ι : w271790 D₀ D} {ω : F →+* w427199 D.n ℚ} {e : w427199 D₀.n F}
  {P : w892880 D₀.n D.n F} {i : F →+* w564480 l} {ε T : w427199 D.n ℚ_[l]} {T₀ : w427199 D₀.n (w564480 l)} {𝔩 : w579530 D₀.n ℚ_[l]} (h : w682678 ι ω e P) (t : w588642 P i ε)
include h t
theorem w682678.w511153 (u : IsUnit T) (u' : T ∈ v642264 D.L ℚ_[l]) (q : ∀ b, w794211 P i (T *ᵥ b) = T₀ *ᵥ w794211 P i b)
    (k : ∀ v ∈ v324100 (e.map i) 𝔩, T₀ *ᵥ v ∈ v324100 (e.map i) 𝔩) (n : ¬ ∀ v, (T₀ - 1) *ᵥ e.map i *ᵥ v ∈ w831843 D₀.L (v324100 (e.map i) 𝔩)) {𝔥}
    (d : 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ W.w137743 D, ∃ a ∈ 𝔩, b = ε *ᵥ v734540 ω *ᵥ w693447 ι *ᵥ a}) :
    𝔥.map T.mulVecLin = 𝔥 ∧ ∃ a, T *ᵥ a - a ∉ w831843 D.L 𝔥 := by
  have ind : ∀ V : w579530 D.n ℚ_[l], (∀ f, ∀ a ∈ 𝔩, ε *ᵥ w246276 _ (ω f) *ᵥ w246276 _ ι *ᵥ a ∈ V) → 𝔥 ≤ V := fun V p => d.trans_le
    (Submodule.span_le.2 fun _ ⟨X, c, a, m, r⟩ => (h.w481399.ge c).elim fun f s => by rw [r, ← s]; exact p f a m)
  have mem : ∀ f, ∀ a ∈ 𝔩, ε *ᵥ w246276 _ (ω f) *ᵥ w246276 _ ι *ᵥ a ∈ 𝔥 := fun f a m =>
    d.ge (Submodule.subset_span ⟨_, w327887.1 (h.w138154 f), a, m, rfl⟩)
  have sp : Submodule.span (w564480 l) (w794211 P i '' (𝔥 : Set _)) = v324100 (e.map i) 𝔩 := le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2
    (ind (((v324100 (e.map i) 𝔩).restrictScalars ℚ_[l]).comap (w794211 P i)) fun f a m => by
      rw [Submodule.mem_comap, t.v062926, h.w613781, h.v361912]
      exact (v324100 (e.map i) 𝔩).smul_mem _ (w776610 m)))) (w585913 fun a m => Submodule.subset_span ⟨_, mem 1 a m, by
        rw [t.v062926, h.w613781, h.v361912, map_one, one_smul]⟩)
  refine ⟨Submodule.eq_of_le_of_finrank_eq ?_ (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 u) 𝔥).finrank_eq.symm,
    not_forall.1 fun z => n (h.top (N := (w831843 D₀.L (v324100 (e.map i) 𝔩)).comap (T₀ - 1).mulVecLin) fun b => ?_)⟩
  · rintro _ ⟨b, m, rfl⟩
    have := h.v233583 (V := 𝔥) (b := T *ᵥ b) t (fun f => ind (𝔥.comap (w246276 _ (ω f)).mulVecLin) fun f' a m => by
      rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, w155052 D.mem (w413334 (h.w138154 f)) t.c, ← mulVec_mulVec,
        mulVec_mulVec _ (w246276 _ (ω f)), ← w675402, ← map_mul]
      exact mem _ a m) (by rw [q, sp]; exact k _ (sp.le (Submodule.subset_span ⟨b, m, rfl⟩)))
    rwa [mulVec_mulVec, ← w160964.1 u' ε t.c, ← mulVec_mulVec, (w202096 t.id).1 (ind _ (fun _ _ _ => LinearMap.mem_range_self ε.mulVecLin _) m)] at this
  · have := h.w962180 (i := i) (z b)
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, one_mulVec]
    rwa [sp, map_sub, q] at this
theorem w682678.v989340 {a b : w295602 D.n ℚ_[l]} {w643958 w704876} (u : ε *ᵥ b = b) (m : w794211 P i b ∈ w643958 ⊔ ⨆ j > 0, wt D₀.L (w794211 P i a) j)
    (p : w643958 ≤ wt D₀.L (w794211 P i a) 0) (q : w643958 ≤ w831843 D₀.L w704876) : b ∈ wt D.L a 0 ⊓ w831843 D.L (LinearMap.range ε.mulVecLin ⊓
      (w704876.restrictScalars ℚ_[l]).comap (w794211 P i)) ⊔ ⨆ j > 0, wt D.L a j := by
  obtain ⟨c, c1, n, n1, r⟩ := Submodule.mem_sup.1 m
  obtain ⟨c', c2, n', w570428, r'⟩ := Submodule.mem_sup.1 (w346857 (wt D.L a 0 ⊔ w997872 D.L a (· > 0)) (fun j w271445 v z => w271445.eq_or_lt.elim
    (fun s => Submodule.mem_sup_left (End.mem_eigenspace_iff.2 (s ▸ z))) fun s => Submodule.mem_sup_right (w399985 s z))
    (h.w762974 (p := (0 ≤ ·)) t u (r ▸ add_mem (LT.A.K.w624824 le_rfl (w369883.1 (p c1))) (w315486 (p := (· > 0)) (fun _ => le_of_lt) n1))))
  have z : w794211 P i c' - c = 0 := w292339 (sub_mem (w369883.2 (by rw [← h.w059037, w369883.1 c2, map_zero])) (p c1)) (by
    rw [show w794211 P i c' - c = n - w794211 P i n' by rw [sub_eq_sub_iff_add_eq_add, ← map_add, r', ← r, add_comm]]
    exact sub_mem n1 (h.w113260 w570428))
  refine Submodule.mem_sup.2 ⟨c', ⟨c2, w842896.2 fun v w => ⟨(w202096 t.id).2 (by rw [w845727 t.c, (w202096 t.id).1 w.1]), ?_⟩⟩, n', w570428, r'⟩
  show w794211 P i _ ∈ w704876
  rw [h.w059037, sub_eq_zero.1 z]
  exact w842896.1 (q c1) _ w.2
end

set_option maxHeartbeats 1000000 in
theorem v807956 (ul : w835103) (w487574 : w638533) (w813404 : w077090) (w131952 : w128163) (w632206 : w868753) (re : w310641) (w397363 : w663842) (w317680 : w001289) (S : w911996) : w025473 S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st ε₀ w206272 a h₀ w643958 pr w203660 I ⟨a0, a1⟩ nz ne w702372 n0 hl ⟨x₀, ⟨w042197, xa⟩, w733626, w704876, s1, s2, Z₀, w617143, w020316, w209388⟩
  classical
  have c := w327887.2 pr.2.1
  have kw := w219975 st
  have lw := w255639.1 (w245424 w317680 st)
  have w661122 := w882432 (w075445 l) kw.1
  obtain ⟨w674330, w399631, w302720⟩ := v449048 w661122
  obtain ⟨w761905, -, w273546, w130284⟩ := st.pt
  obtain ⟨T, T1, w074002, w561525, w276988, T5⟩ := w131952 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 _ x₀ w042197 hl.tor.1 xa w733626
  obtain ⟨h₁, g1, g2, s, w731638, w969539⟩ := w813404 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2
  have a2 := w596572 (w649859 c w130284 kw.1 a1)
  have w265582 := w544383 (w075445 l) lw
  generalize hW : W.map (w075445 l) = w371044 at w661122 w674330 w399631 w302720 a2 w265582
  generalize w371044⁻¹ = w236689 at w674330 w399631 w302720 a2
  have w391106 : ∀ M ∈ adjoin (w564480 l) {ad D₀.L _ a}, w236689 * M * w371044 ∈ w563421 (w564480 l) 𝔱 := fun M m =>
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (w954675.w819044 w302720.2 w399631 a ▸ a2)) (w331815 w399631 m)
  have w085608 : ∀ v, ad D₀.L _ x₀ *ᵥ v = 0 → T *ᵥ v = v := fun v z => w276988 v (w033576.2 (LT.A.K.w624824 trivial z))
  obtain ⟨N, w314287, w054051⟩ := isOfFinOrder_iff_pow_eq_one.1 w561525
  have w975862 : (w236689 * T * w371044) ^ N = 1 := by rw [w590302.w833109 w399631 w674330, w054051, mul_one, w399631]
  have ta : Lie.v298013 D₀.L (w236689 * T * w371044) := (w265755 D₀.L).mul_mem ((w265755 D₀.L).mul_mem w302720 w074002) w661122
  have w344057 : w236689 * T * w371044 ∈ v642264 D₀.L (w564480 l) :=
    mul_mem (mul_mem (w360859 w265582 w674330) (Algebra.adjoin_le (Set.singleton_subset_iff.2 (w235855 x₀)) T1)) w265582
  have w589363 : ∀ b ∈ 𝔱, (w236689 * T * w371044) *ᵥ w972854 _ b = w972854 _ b := fun b m => by
    have z : ad D₀.L _ (w236689 *ᵥ x₀) *ᵥ w972854 _ b = 0 := w128633 D₀.mem (by
      rw [w343292, w954675.w819044 w302720.2 w399631, (w780073 w130284 (w391106 _ xa) (w596572 (Submodule.subset_span ⟨b, m, rfl⟩))).eq, sub_self])
    rw [← mulVec_mulVec, ← mulVec_mulVec, w085608, mulVec_mulVec, w399631, one_mulVec]
    rw [← one_mulVec x₀, ← w674330, ← mulVec_mulVec, ← w954675.w059037 w661122.2, z, mulVec_zero]
  obtain ⟨L, _, _, _, j, hj⟩ := w632206 l (Finset.image₂ (fun M (q : _ × _) => M q.1 q.2) ({w236689 * T * w371044, ε₀} : Finset (w427199 _ _)) Finset.univ)
    fun τ _ m => by
      obtain ⟨M, u, q, -, rfl⟩ := Finset.mem_image₂.1 m
      rcases Finset.mem_insert.1 u with rfl | m
      · exact w470495 re w273546 w130284 (w391106 _ (w547646 xa T1)) ta (isOfFinOrder_iff_pow_eq_one.2 ⟨N, w314287, w975862⟩) τ _ _
      · exact Finset.mem_singleton.1 m ▸ w901646 re c pr.1 τ _ _
  obtain ⟨F, _, w384715, j', j'', tr, w403562, sp, w807418, sub⟩ := w397363 l L j
    (Finset.image₂ (fun w k => w k) (insert h₀ (insert Z₀ (insert h₁ s))) Finset.univ)
  have w080424 : ∀ M ∈ ({w236689 * T * w371044, ε₀} : Finset (w427199 _ _)), ∃ M' : w427199 D₀.n F, M'.map j' = M ∧ M'.map j'' = M := fun M m => by
    choose f q using fun a b => hj (Finset.mem_image₂_of_mem m (Finset.mem_univ (a, b)))
    exact ⟨Matrix.of fun a b => IntermediateField.inclusion w384715 (f a b), Matrix.ext fun a b => (w403562 _).1.trans (q a b),
      Matrix.ext fun a b => (w403562 _).2.trans (q a b)⟩
  obtain ⟨w001921, t1, t2⟩ := w080424 _ (Finset.mem_insert_self _ _)
  obtain ⟨e, rfl, e2⟩ := w080424 ε₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have inj : ∀ {A B : w427199 D₀.n F}, A.map j' = B.map j' → A = B := fun q => Matrix.map_injective j'.injective q
  have e0 : e ≠ 0 := fun z => pr.2.2.1.1 (by simp [z])
  obtain ⟨D, ι, ω, P, h⟩ : ∃ D ι ω P, w682678 (D := D) ι ω e P := w063158 (w876037 st.w996675.2.1) (w327887.2 fun z => inj (by
      rw [Matrix.map_mul, Matrix.map_mul, w600122, pr.2.1])) (inj (Matrix.map_mul.trans pr.1)) e0 fun X q => by
    obtain ⟨z, r⟩ := w828330 D₀.mem c pr.1 pr.2.2 (w931455 j' q)
    rw [w155052 D₀.mem c (w931455 j' q), ← Matrix.map_mul] at r
    obtain ⟨a, u⟩ := Function.ne_iff.1 e0
    obtain ⟨b, u : e a b ≠ 0⟩ := Function.ne_iff.1 u
    refine ⟨(X * e) a b / e a b, inj (r.trans (Matrix.ext fun a' b' => Eq.trans ?_ (map_mul j' _ _).symm))⟩
    rw [map_div₀, show j' ((X * e) a b) = z * j' (e a b) from congrFun₂ r a b, mul_div_cancel_right₀ _ ((map_ne_zero j').2 u)]
    rfl
  obtain ⟨ε, w394478⟩ := h.w922289 j'
  obtain ⟨ε', w465364⟩ := h.w922289 j''
  have pl := h.v132842 w487574 w394478 pr.2.2
  obtain ⟨X, w910061⟩ := h.w910061
  obtain ⟨w541791⟩ := w099150 w910061 h.w395834
  obtain ⟨t, q, w087246, w105579, w358612, w862949⟩ : ∃ t, P * w246276 F t = w001921 * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ v642264 D.L ℚ ∧ ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b :=
    h.w560527 (inj (by rw [Matrix.map_mul, Matrix.map_mul, t1, w160964.1 w344057 _ c])) (w234091.w634216.w883293 j' (t1 ▸ ta.2))
      (isOfFinOrder_iff_pow_eq_one.2 ⟨N, w314287, inj (((map_pow j'.mapMatrix w001921 N).trans ((congrArg (· ^ N) t1).trans w975862)).trans
        (map_one j'.mapMatrix).symm)⟩) w273546 fun b m => j'.injective.comp_left (show j' ∘ _ = j' ∘ _ by rw [w101144, t1, w055028, w589363 b m])
  have w022667 := w541791.w719358 lw kw
  obtain ⟨w514551, -, w947233⟩ := v449048 w022667.1
  have w864910 : w541791.ex _ W * v734540 t * (w541791.ex _ W)⁻¹ ∈ v642264 D.L ℚ_[l] := mul_mem (mul_mem (w541791.w733122 lw) (w661603 w358612)) (w360859 (w541791.w733122 lw) w514551)
  have w485854 : ∀ i : F →+* w564480 l, w001921.map i = w236689 * T * w371044 → ∀ b, w794211 P i ((w541791.ex _ W * v734540 t * (w541791.ex _ W)⁻¹) *ᵥ b) = T *ᵥ w794211 P i b :=
    fun i r b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h.w288997 w541791 lw, show v734540 t = w246276 _ t from rfl, h.pm, q, Matrix.map_mul, ← mulVec_mulVec, ← w232414, r,
        ← mulVec_mulVec, ← hW, ← h.w288997 w541791 lw, hW, mulVec_mulVec b, w514551, one_mulVec, mulVec_mulVec, ← mul_assoc, w674330, one_mul]
  have w384715 : ∀ w ∈ insert h₀ (insert Z₀ (insert h₁ s)), w ∈ I → ∃ b, ε *ᵥ b = b ∧ w794211 P j' b = w := fun w m u =>
    h.lift w394478 (fun k => sp _ (Finset.mem_image₂_of_mem m (Finset.mem_univ k))) ((w202096 pr.1).1 u)
  obtain ⟨h', h1, rfl⟩ := w384715 h₀ (by simp) hl.w779923.1
  obtain ⟨Z, w970999, rfl⟩ := w384715 Z₀ (by simp) (s1 w617143).1
  refine ⟨D, ι, ε, t, w541791.ex _ W, _, LinearMap.range ε.mulVecLin ⊓ (w704876.restrictScalars ℚ_[l]).comap (w794211 P j'), h', Z,
    ⟨⟨h.w942729, h.w910061, pl, h.w395834⟩, ⟨w087246, w105579, w255639.2 (w661603 w358612), w862949, w022667, w255639.2 (w541791.w733122 lw), w541791.w999026 lw⟩, ⟨⟨ε', h.v132842 w487574 w465364
      (e2 ▸ pr.2.2), ?_, rfl⟩, ?_⟩, h.w916966 w394478 h1 hl.w779923.2.1, ?_, ⟨⟨Z, w970999⟩, w617143⟩, fun z => w020316 (by rw [z, map_zero]), h.v509967 w394478 w970999 w209388,
      fun b m => ?_⟩, ?_, fun M m m' α u => ?_⟩
  · rw [w155052 D.mem w394478.c w465364.c]
    exact ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans (((w465364.ker _).1 (h.w775305 w394478 w807418 b)).trans (zero_mulVec b).symm)
  · refine h.w511153 w465364 ((w022667.1.1.mul (w105579.isUnit.map (w590302.v083616 ℚ_[l]))).mul w947233.1) w864910 (w485854 _ t2) ?_ ?_ rfl <;> rw [e2]
    · exact LT.A.K.w006465 (w547646 xa T1) (w842896.1 (n0 a0))
    · refine fun z => ne (w770325 c pr.1 pr.2.2 nz (w585913 fun _ _ => ⟨_, rfl⟩) fun v => T5 _ w575394 (fun v => ?_) ⟨v, rfl⟩)
      have := w085608 (v - e.map j' *ᵥ v) (by rw [mulVec_sub, ← w741582 c, (w202096 pr.1).1 w042197, sub_self])
      rw [mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
      simpa only [this, sub_mulVec, one_mulVec] using z v
  · have f : ∀ b, ε *ᵥ b = b → T *ᵥ w794211 P j' b = w794211 P j' b → (w541791.ex _ W * v734540 t * (w541791.ex _ W)⁻¹) *ᵥ b = b := fun b u r =>
      w394478.inj (by rw [mulVec_mulVec, ← w160964.1 w864910 _ w394478.c, ← mulVec_mulVec, u]) u ((w485854 _ t1 b).trans r)
    rintro b (rfl | m)
    · exact ⟨h1, f _ h1 (w085608 _ (LT.A.K.w820623 (w369883.1 (hl.w779923.2.2.1 ((hl.tor.2.1 x₀).1 ⟨w042197, xa⟩).1).2)))⟩
    · exact ⟨(w202096 w394478.id).1 m.1, f _ ((w202096 w394478.id).1 m.1) (w276988 _ (s1 m.2).2)⟩
  · refine h.v989340 w394478 (by rw [mulVec_mulVec, w394478.id]) ?_ (hl.w779923.2.2.1.trans inf_le_right) s2
    rw [w394478.v062926, show w693447 ι = w246276 _ ι from rfl, h.v361912]
    exact hl.le.1 (w702372 (w776610 m))
  · exact h.w883369 w394478 g2 (fun w m => w384715 w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.2 m)))
      (m.elim (· ▸ g1) fun m => (w731638 w m).1)) (fun a m => (w731638 a m).2) w969539
  · obtain ⟨g, rfl⟩ := w695490.mk ⟨m', pl, ul D l M Fact.out m m'⟩ u
    rw [w528135]
    exact w695490.w123760 g (h.gen ul w394478 pl sub w761905.1 (st.w996675.2.2.1 ▸ st.w996675.1.1) m m')
end w581521.E7
