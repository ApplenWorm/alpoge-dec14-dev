import P.M85035
import P.M14735
import P.M00384

set_option autoImplicit false
noncomputable section
namespace w810138.w527224.I
open Filter Topology Matrix MvPolynomial
open w810138.w468798 w810138.w250134
variable {g M : ℕ}

def w172155 (g M : ℕ) : Subgroup (w467740 g) := w006465 g M ⊓ (((Int.castRingHom (ZMod 4)).mapMatrix :
  v460876 g ℤ →+* v460876 g (ZMod 4)).toMonoidHom.comp (symplecticGroup (Fin g) ℤ).subtype).ker

theorem w382662 {γ : w467740 g} : γ ∈ w172155 g M ↔ γ ∈ w006465 g M ∧ w217070 4 γ.1 1 := and_congr_right' (by
  change (Int.castRingHom (ZMod 4)).mapMatrix γ.1 = 1 ↔ _
  rw [← map_one (Int.castRingHom (ZMod 4)).mapMatrix, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => ZMod.intCast_zmod_eq_zero_iff_dvd _ 4)

theorem w854133 (w079641 : v972529) (a2 : w810138.v011509) (w367541 : w468798.w153466) {𝒯} (lv : w816164 g M 𝒯) {c₀ : w529675 g M} {T v v'} (h : v ∈ w131897 M c₀ T)
    (h' : v' ∈ w131897 M c₀ T) (e : w598970 M c₀ T v = w598970 M c₀ T v') : ∃ γ ∈ w172155 g M, v' = w177209 γ v := by
  have st := (a2 g M 𝒯 lv).1
  obtain ⟨-, h4, _, _, _, -, -, -, -, -, b⟩ := lv
  obtain ⟨γ, hγ, e⟩ := b.sep _ h.1 _ h'.1 ⟨_, div_ne_zero h'.2.1 h.2.1, funext fun c => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← div_eq_iff h'.2.1]
    exact (congrFun e (some c)).symm⟩
  have d : ((4 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h4.mul_left 2)
  have k : ∀ τ ∈ w499241 g, v089970 (-γ.1) τ = v089970 γ.1 τ := fun τ hτ => by
    obtain ⟨a, b, c, d⟩ := w079641 g
    rw [a, a, show v886128 (-γ.1) = -1 * v886128 γ.1 by ext; simp [v886128], ((d _ (b γ).1).2 τ hτ).2.2 _
      (SymplecticGroup.neg_mem (one_mem _)), (c _).2]
  replace e := (((w367541 g).2.1 v').1.symm.trans (congrArg w074208 e))
  obtain c | c := b.w602365 γ hγ
  · exact ⟨γ, w382662.2 ⟨hγ, fun i j => d.trans (c i j)⟩, e⟩
  · refine ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, w382662.2 ⟨(st _).2 fun τ hτ => (k τ hτ).symm ▸
      (st γ).1 hγ τ hτ, fun i j => ?_⟩, e.trans (congrArg w074208 (k _ h.1).symm)⟩
    have := (d.trans (c i j)).neg_right
    rwa [← Matrix.neg_apply, sub_neg_eq_add, neg_add'] at this

theorem w795720 (w367541 : w468798.w153466) {c₀ : w529675 g M} {T : Finset (w529675 g M)} (hT : T.card = 4 ^ g) {τ} (h : τ ∈ w499241 g)
    (h0 : w814753 M τ c₀ ≠ 0) {x} (e : v455516 M c₀ τ = x) (hx : ∀ c ∈ T, x c ≠ 0) :
    w074208 τ ∈ w131897 M c₀ T ∧ w598970 M c₀ T (w074208 τ) = fun o => o.elim (∏ c ∈ T, x c)⁻¹ x := by
  have s := (w367541 g).1 τ h
  subst e
  refine ⟨⟨show sym (w074208 τ) ∈ w499241 g from s.symm ▸ h, s.symm ▸ h0, s.symm ▸ Finset.prod_ne_zero_iff.2 fun c hc =>
    (div_ne_zero_iff.1 (hx c hc)).1⟩, funext fun o => ?_⟩
  simp only [w598970, s, v455516, w344779, Finset.prod_div_distrib, Finset.prod_const, hT, inv_div]

theorem w953189 {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ Y : ℕ in atTop, w418758 f Y (2 ^ Y) := by
  obtain ⟨D, B, h⟩ : ∃ D B, w418758 f D B := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨_, _, w418758.C a⟩
    | add p q hp hq =>
      obtain ⟨D, B, h⟩ := hp
      obtain ⟨D', B', h'⟩ := hq
      exact ⟨_, _, (h.mono (le_max_left D D') le_rfl).add (h'.mono (le_max_right D D') le_rfl)⟩
    | mul_X p i hp => obtain ⟨D, B, h⟩ := hp; exact ⟨_, _, h.mul (w418758.X i)⟩
  filter_upwards [eventually_ge_atTop D, (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ))).eventually_ge_atTop B] with Y h1 h2 using h.mono h1 h2

theorem w100780 {σ τ : Type} {f : MvPolynomial σ ℤ} {D B} (h : w418758 f D B) (k : σ → τ) :
    w418758 (rename k f) D B := fun t ρ h1 h2 => aeval_rename k t f ▸ h _ ρ h1 fun i => h2 _

theorem size (p1 : w250134.w047994) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {D Y : ℕ} (h : w418758 f D (2 ^ D))
    (hY : (Fintype.card σ + 1) * D ≤ Y) : v074912 Y f := by
  classical
  obtain ⟨a, b⟩ := p1 σ f D _ h
  refine ⟨Nat.cast_le.2 (a.trans (le_trans (by nlinarith) hY)),
    (Finset.sum_le_card_nsmul _ _ _ fun μ _ => b μ).trans (le_trans ?_ (Real.exp_le_exp.2 (Nat.cast_le.2 hY)))⟩
  have := Finset.card_le_card_of_injOn (s := f.support) (fun μ : σ →₀ ℕ => (μ : σ → ℕ))
    (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ hμ => Fintype.mem_piFinset.2 fun i =>
      Finset.mem_range_succ_iff.2 ((monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree f i).trans a)))
    DFunLike.coe_injective.injOn
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at this
  rw [nsmul_eq_mul, Nat.cast_mul, Real.exp_nat_mul, pow_succ]
  refine mul_le_mul ((Nat.cast_le.2 this).trans ?_) ?_ (by positivity) (by positivity)
  · push_cast
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  · rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (one_add_one_eq_two (R := ℝ) ▸ Real.add_one_le_exp 1) _

section
variable {L : Type} [Field L] [CharZero L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L} {ev : w377109 T →+* ℂ}

def w703009 (T : Fin (n + 1) → L) (ξ : Fin m → L) : Set ((Option (Fin n) → ℂ) × (Fin m → ℂ)) :=
  {x | ∃ φ : w377109 T →+* ℂ, x.1 = w364621 (fun i => val φ (T i)) ∧ ∀ i, x.2 i = val φ (ξ i)}

theorem w530787 (w541791 : w250134.w745613) (h : v827334 S X Z T ξ ev N) : IsClosed (w703009 T ξ) := by
  choose G _ hG using h.poly
  have a1 := w018520 h
  let j : MvPolynomial (Fin m) ℚ →+* w377109 T := (aeval ξ : _ →ₐ[ℚ] L).toRingHom.codRestrict (w377109 T) fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using w058158 T a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using a1 i)
  have w573381 : ∀ (φ : w377109 T →+* ℂ) i, φ (j (MvPolynomial.X i)) = val φ (ξ i) := fun φ i =>
    (v013988 φ _).symm.trans (congrArg _ (aeval_X ξ i))
  have hT : ∀ (φ : w377109 T →+* ℂ) (s : Fin m → ℂ), (∀ i, s i = val φ (ξ i)) →
      (fun i => val φ (T i)) = fun i => aeval s (G i) := fun φ s h => funext fun i => by
    rw [← hG, w921950 φ a1, funext h]
  have w130284 : ∀ {R : Type} [CommRing R] [Algebra R ℂ] (f : MvPolynomial (Fin m) R),
      Continuous fun x : (Option (Fin n) → ℂ) × (Fin m → ℂ) => aeval x.2 f := fun f => by
    simp only [aeval_def, eval₂_eq_eval_map]
    exact (continuous_eval _).comp continuous_snd
  convert (isClosed_eq continuous_fst (continuous_pi fun o => w130284 (G ((finSuccEquiv n).symm o)))).inter
    (isClosed_biInter fun f (_ : f ∈ {f | j f = 0}) => isClosed_eq (w130284 f) (continuous_const (y := 0)))
    using 1
  refine Set.ext fun x => ⟨fun ⟨φ, h1, h2⟩ => ⟨h1.trans (congrArg w364621 (hT φ _ h2)), Set.mem_iInter₂.2
    fun f hf => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact (RingHom.congr_fun (ringHom_ext' (f := (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom) (g := φ.comp j)
      (Subsingleton.elim _ _) fun i => (aeval_X x.2 i).trans ((h2 i).trans (w573381 φ i).symm)) f).trans
      ((congrArg φ hf).trans (map_zero φ))
  · obtain ⟨φ, hφ⟩ := w541791 _ _ ℂ j (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom (fun a => by
      obtain ⟨p, p1, p2⟩ := (w912447 ((w377109 T).subtype.comp j)).2 fun O hO => w160371.1 a.2 O
        (fun i => hG i ▸ w713358 O (fun k => by simpa [j] using hO (MvPolynomial.X k)) _)
        fun q => by simpa [j] using hO (C q)
      exact ⟨p, p1, Subtype.ext ((Polynomial.hom_eval₂ p j (w377109 T).subtype a).trans p2)⟩)
      fun f hf => by have := Set.mem_iInter₂.1 h2 f hf; exact this
    have := fun i => ((aeval_X (R := ℚ) x.2 i).symm.trans (RingHom.congr_fun hφ _).symm).trans (w573381 φ i)
    exact ⟨φ, h1.trans (congrArg w364621 (hT φ _ this).symm), this⟩

theorem v072991 [IsAlgClosed L] (w541791 : w250134.w745613) (op : w971083) (h : v827334 S X Z T ξ ev N) {Q : w273579 (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : w377109 T →+* ℂ) k, w634623 (Q.P k) (w364621 fun i => val φ (T i)) (val φ (ξ k)) = 0) {i K} (hK : 0 < K)
    (hi : ξ i ^ K = 1) : w328365 Q ({x | x.2 i = S i} ∩ w703009 T ξ) := by
  classical
  have a1 := w018520 h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (w530787 w541791 h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [w364621])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds (((Polynomial.nthRootsFinset K (1 : ℂ)).erase
          (S i)).finite_toSet.isClosed.isOpen_compl.mem_nhds fun h => (Finset.mem_erase.1 h).1 h0))))]
      with w ⟨ψ, p1, p2, w042049⟩
    exact ⟨_, p2, by_contra fun h => w042049 (Finset.mem_erase.2 ⟨h, (Polynomial.mem_nthRootsFinset hK _).2 (by
      rw [← v855644 ψ (a1 i), hi, v511997])⟩), ψ, funext fun o => by simp [w364621, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (w995734 h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, w364621] using norm_le_pi_norm w (finSuccEquiv n l)

omit [CharZero L] in
theorem nz {I : v167553 g M m} {t} (h : Is I X ξ t) (a1 : ∀ i, ξ i ∈ w377109 T) : ∃ R, w590911 R ∧ ∀ φ : w377109 T →+* ℂ,
    val φ (ξ I.z) ≠ 0 → ∀ j, ∀ c ∈ R, val φ (ξ (cond j I.u' I.u c)) ≠ 0 := by
  obtain ⟨R, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · have : ∀ (φ : w377109 T →+* ℂ) i (u : w529675 g M → Fin m), ξ i * ∏ c ∈ R, ξ (u c) = 1 →
        ∀ c ∈ R, val φ (ξ (u c)) ≠ 0 := fun φ i u e => by
      replace e := congrArg (val φ) e
      rw [v939105 φ (a1 _) (prod_mem fun _ _ => a1 _), w427006 φ _ fun _ _ => a1 _, v511997] at e
      exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    exact ⟨R, h.1, fun φ _ j => j.rec (this φ _ _ h.2.1) (this φ _ _ h.2.2.1)⟩
  · obtain ⟨-, h1, -, -, h2, -, h3, ⟨R, h4, h5⟩, -⟩ := h
    refine ⟨R, h4, fun φ h0 j c hc => ?_⟩
    obtain ⟨e1, e2⟩ := (h3 c (Finset.disjoint_left.1 h5 hc)).imp (congrArg (val φ)) (congrArg (val φ))
    rw [v939105 φ (a1 _) (a1 _), v511997] at e2
    rw [v939105 φ (pow_mem (a1 _) _) (a1 _), v855644 φ (a1 _), v855644 φ (a1 _)] at e1
    rw [show ξ (cond j I.u' I.u c) = ξ (I.u c) from j.rec rfl (h2 c)]
    exact ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ h0) (left_ne_zero_of_mul_eq_one e2))

theorem w473073 (t : Fin (n + 1) → ℂ) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    eval (w364621 t) (w965520 (v132272 J)) = aeval t (MvPolynomial.X 0 * J) := by
  rw [w965520, eval_map, v132272, eval₂_rename, show w364621 t ∘ finSuccEquiv n = t from funext fun i => by simp [w364621]]
  rfl

end

def w744042 {d e : Type} (h : MvPolynomial d ℂ) (𝒞 : Set ((d → ℂ) × (e → ℂ))) (c₀ : w529675 g M) (R : Finset (w529675 g M))
    (u : w529675 g M → e) : Set (w052118 g d e) :=
  {p | eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ w131897 M c₀ R ∧
    w598970 M c₀ R p.2.1 = fun o => o.elim (∏ c ∈ R, p.2.2 (u c))⁻¹ fun c => p.2.2 (u c)}

theorem v569708 (w079641 : v972529) (a2 : w810138.v011509) (w367541 : w468798.w153466) (w266215 : w468798.w490032) (c0 : w468798.v458626) (c2 : w468798.w817818) (d1 : w864931) (d2 : w166321)
    (pr : w188776) {𝒯} (lv : w816164 g M 𝒯) {L : Type} [Field L] [CharZero L] {m n X Y a : ℕ} {I : v167553 g M m} {c₀ R}
    {T : Fin (n + 1) → L} {ξ : Fin m → L} {J} {Q : w273579 (Option (Fin n)) (Fin m)} {𝒟}
    (w087246 : ¬MvPolynomial.X 0 ∣ J) (sz : v074912 Y (v132272 J)) (dg : J.totalDegree ≤ Y)
    (w358612 : Q.h = w965520 (v132272 J) ^ (a + 1)) (w862949 : ∀ k, (Q.P k).natDegree ≤ X) (hY : X ^ Fintype.card (Fin m) ≤ Y)
    (w330112 : ∀ (σ : L ≃ₐ[v436134 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ w377109 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * w059768 T J) ^ k)
    (b : w328365 Q 𝒟) (hD : ∀ p ∈ 𝒟, p.2 I.ζ = ex (1 / (8 * M ^ 2)) ∧ p ∈ w703009 T ξ)
    (w321856 : ∀ j, w925139 (w965520 (v132272 J)) (w744042 (w965520 (v132272 J)) 𝒟 c₀ R (cond j I.u' I.u)) (w172155 g M)) {w₀ s₀}
    {v₀ : Bool → w541248 g} (h0 : ∀ j, (w₀, v₀ j, s₀) ∈ w744042 (w965520 (v132272 J)) 𝒟 c₀ R (cond j I.u' I.u)) :
    ∃ 𝒮 Γ ρ, w310941 I c₀ T ξ Y J 𝒮 Γ ρ ∧ (w₀, w325479 v₀, s₀) ∈ 𝒮 := by
  classical
  have h1 : ∀ {w}, eval w (w965520 (v132272 J)) ≠ 0 → eval w Q.h ≠ 0 := fun h0 => by
    rw [w358612, map_pow]; exact pow_ne_zero _ h0
  obtain ⟨Γ', ρ, r1, r2, w080042, w773159⟩ := pr g _ _ _ _ _ (fun j => ⟨w321856 j, fun p hp => hp.2.2.1.1⟩) fun x hx =>
    (b.inj c0 x (h1 hx)).imp fun W h => ⟨h.1, h.2.mono (by
      rintro y ⟨h, _, _, h'⟩; exact ⟨h, h'.2.1⟩)⟩
  obtain ⟨𝒮, hS, w693689⟩ := (exists_eq_right (p := fun S => w925139 (w965520 (v132272 J)) S Γ')).2 r1
  have p2 : (w₀, w325479 v₀, s₀) ∈ 𝒮 := w693689.superset ⟨_, rfl, h0⟩
  obtain ⟨Γ, g1, g2, w731638⟩ := v034729 c2 w266215 hS p2
  have sub := fun p (hp : p ∈ _) => w693689.subset (connectedComponentIn_subset 𝒮 (w₀, w325479 v₀, s₀) hp)
  obtain ⟨-, -, -, w271599⟩ := d2 g
  refine ⟨_, Γ, fun j => (ρ j).comp (Subgroup.inclusion g1), ⟨w087246, sz, dg, g2, fun p hp => ?_,
    fun γ p hp => ?_, isConnected_connectedComponentIn_iff.2 p2, ⟨fun p hp => (sub p hp).imp fun _ h => h.1,
      fun γ => r2 (Subgroup.inclusion g1 γ)⟩, fun γ hγ x y => ?_, fun j γ => w382662.1 (w080042 j _), fun w => ?_,
    fun p hp => ?_, w330112⟩, mem_connectedComponentIn p2⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    exact e ▸ ((w271599 v).2 fun j => (h j).2.2.1.1).1
  · obtain ⟨v, e, h⟩ := sub p hp
    have := fun j => ((w266215 g (v j)).2 _ (((w321856 j).mem _ (h j)).2 _ (w080042 j (Subgroup.inclusion g1 γ)))).2.1
    simp only [v379739, v405800, w468274, e, ((w271599 v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 (Subgroup.inclusion g1 γ)),
      (w271599 _).1]
    exact ⟨this false, this true⟩
  · obtain ⟨f1, f2, -⟩ := d1 g
    obtain ⟨φ, w207706, -, -, w816711⟩ := f1 ℤ
    obtain ⟨i, p, rfl⟩ := f2 x
    obtain ⟨j, q, rfl⟩ := f2 y
    rw [r2 ⟨γ, g1 hγ⟩, ← w207706, ← map_one φ, ← map_sub, w207706, w816711]
    split_ifs
    exacts [(w382662.1 (w080042 j _)).2 p q, dvd_zero _]
  · obtain ⟨F, f1, f2⟩ := w312980 Q w862949 w
    generalize connectedComponentIn 𝒮 _ = 𝒞 at sub w731638
    have f670928 := fun s => Classical.epsilon_spec (p := fun v => (w, v, s) ∈ 𝒞)
    refine ⟨(F.filter fun s => ∃ v, (w, v, s) ∈ 𝒞).image fun s => (Classical.epsilon fun v => (w, v, s) ∈ 𝒞, s),
      Nat.cast_le.2 (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (f1.trans hY))),
      Finset.forall_mem_image.2 fun s hs => f670928 s (Finset.mem_filter.1 hs).2,
      fun q hq => ?_⟩
    have hq' := f670928 q.2 ⟨q.1, hq⟩
    obtain ⟨v, e, h⟩ := sub _ hq
    obtain ⟨v', e', h'⟩ := sub _ hq'
    choose δ s1 s2 using fun j => w854133 w079641 a2 w367541 lv (h j).2.2.1 (h' j).2.2.1 ((h j).2.2.2.trans (h' j).2.2.2.symm)
    obtain ⟨γ, hγ⟩ := w773159 δ s1
    have : (Classical.epsilon fun v => (w, v, q.2) ∈ 𝒞, q.2) = w468274 γ.1 q := Prod.ext (e'.trans (by
      rw [w468274, show q.1 = _ from e, ((w271599 v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 γ)]
      exact congrArg w325479 (funext fun j => hγ j ▸ s2 j))) rfl
    exact ⟨γ.1, w731638 _ γ.2 _ hq (this ▸ hq'), Finset.mem_image.2 ⟨q.2, Finset.mem_filter.2
      ⟨f2 (h1 (h true).1) _ (b.root _ (h true).2.1), q.1, hq⟩, this⟩⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    refine ⟨?_, (hD _ (h true).2.1).2⟩
    simp only [v379739, v405800, e, (w271599 _).1]
    exact ⟨(h _).2.2.1.1, (h _).2.2.1.1, (h _).2.2.1.2.1, (h _).2.2.1.2.1, (hD _ (h true).2.1).1, fun c =>
      ⟨(congrFun (h false).2.2.2 (some c)).symm, (congrFun (h true).2.2.2 (some c)).symm⟩⟩

theorem w511153 (w079641 : v972529) (a2 : w810138.v011509) (w367541 : w468798.w153466) (w266215 : w468798.w490032) (c0 : w468798.v458626) (w032096 : w468798.w950737) (c2 : w468798.w817818) (w066881 : w468798.v773960) (p1 : w250134.w047994)
    (w541791 : w250134.w745613) (d1 : w864931) (d2 : w166321) (pr : w188776) (eqn : w666396) (re : w243048) (w228561 : w588512) (op : w971083) : w696546 :=
    fun g M m n lv => by
  classical
  choose 𝓔 w926895 E2 using eqn g M lv
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨w229224, R⟩ := re m
  obtain ⟨c, Eq⟩ := w228561 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((w953189 (MvPolynomial.X (none : Option (w529675 g M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => w953189 f))
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * w229224), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D w512847 => ?_⟩
  have w838305 := D.two
  have w097175 : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * w229224) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := w018520 D.mod
  have w561542 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have w156992 : ∀ j, cond j τ' τ ∈ w499241 g ∧ w814753 M (cond j τ' τ) c₀ ≠ 0 ∧
      v455516 M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have w395471 := D.loc.2.2.2.2.1
  obtain ⟨w223984, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self w838305).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : w529675 g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (w838305.trans xl) xl
    (pow_mul X _ w229224 ▸ (w097175 (by omega)).trans w512847) _ (w100780 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, w087246, w105579, w358612, w862949, w343697, w330112⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le w838305 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      w242273 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have w972207 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have w622047 := fun Y (h : X ^ (c + 1) ≤ Y) => ((w418758.X 0).mul w105579).mono (w972207.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := v072991 w541791 op D.mod (Q := Q) (fun φ i => w343697 φ i _ (by
    simp [v939105 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) w561542 (sub_eq_zero.1 (by
      simpa using R I.u _ w223984 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, w395471, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, w368369, w740169⟩ := nz D.ty a1
  obtain ⟨U, u1, w780697, w991243⟩ := w066881 g M 𝒯 lv c₀ T₀ ((hT _).2 w368369)
  have n0 : ∀ p ∈ w703009 T ξ, eval p.1 (w965520 (v132272 J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, w473073, map_mul, aeval_X, e, v939105 φ (a1 _) (w713358 _ a1 G)] at h
    exact h2 _ ▸ w740169 φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have w321856 := fun j => b.v738330 c0 w032096 w266215 U (Γ := w172155 g M) (u1 ▸ inf_le_left) (by
    rw [w780697, w991243]; exact fun _ h _ h' => w854133 w079641 a2 w367541 lv h h') w358612
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have w464246 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => w464246 _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => w464246 _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← w926895 c₀ _ (w156992 j).1 (w156992 j).2.1 f hf, (w156992 j).2.2, ← w395471]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [w921950 φ a1, ← funext h2, v767216, aeval_rename] at this
        rw [← this, ← w395471, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, w368369, n0 p hp.2 h j⟩
      rw [w780697, w991243]
      exact ⟨_, w795720 w367541 w368369.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [w780697, w991243] at w321856
  have p0 : (w364621 fun i => val ev (T i), S) ∈ w703009 T ξ := ⟨ev, rfl, fun i => (D.mod.w362701 i).symm⟩
  have p1' : eval (w364621 fun i => val ev (T i)) (w965520 (v132272 J)) ≠ 0 := fun h => w087246 (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (w622047 Z ((w097175 (by omega)).trans w512847)) ((w473073 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := v569708 w079641 a2 w367541 w266215 c0 c2 d1 d2 pr lv w087246 (size p1 (w100780 (w622047 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self w838305).le) (w097175 (Nat.le_add_right _ _))))
    ((p1 _ J _ _ w105579).1.trans (w097175 (by omega))) w358612 w862949 (w097175 (by rw [Fintype.card_fin]; omega)) w330112 b
    (fun p hp => ⟨hp.1.trans w395471, hp.2⟩) w321856 (v₀ := fun j => w074208 (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, w795720 w367541 w368369.1 (w156992 j).1 (w156992 j).2.1 (w156992 j).2.2 (n0 _ p0 p1' j)⟩
  have w271599 := ((d2 g).2.2.2 fun j => w074208 (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (w271599 false)).trans ((w367541 g).1 τ D.loc.1),
    (congrArg sym (w271599 true)).trans ((w367541 g).1 τ' D.loc.2.1), rfl⟩

end w810138.w527224.I
