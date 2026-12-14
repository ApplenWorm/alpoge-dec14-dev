import P.M52096
import P.M40291

section

open w403962.w393261 w403962.v227629
namespace w403962.w732699.v935882

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : w982096}
  {e : w456366 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (w340506 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × w340506 (Fin g))}

theorem w432803 {j : w340506 (Fin g) →+ A}
    {φ : w581640 (e '' M) →* Module.End ℤ A} (h : w433223 Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset w456366, ∀ σ : w581640 (e '' M),
      (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : w882018 (Fin g), n • a ∈ w429632 _ →
        φ σ (j (w940000 a)) = j (w940000 a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A :=
    AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • w099752 l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [w099752]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (w467943.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := w467943.1 (w273587.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (w940000 a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem w433223.w564606 [NumberField M] {j : w340506 (Fin g) →+ A}
    {φ : w581640 (e '' M) →* Module.End ℤ A}
    (h : w433223 Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : w982096) (_ : NumberField M')
      (Φ : w558530 M' →* AddMonoid.End (w882018 (Fin g) ⧸ w429632 (Fin g))), M ≤ M' ∧
        c ≠ 0 ∧ w246677 e Ω c E θ ∧
      w767805 E θ Φ ∧ ∀ (γ : w558530 M') (σ : w581640 (e '' M)),
        (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : w882018 (Fin g), φ σ (j (w940000 a)) = j (w940000 a') →
          Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.w891020
  have k₁ := h.ker.1
  let π : w882018 (Fin g) →+ A := j.comp (v387152 g)
  have hπ : ∀ a, π a = j (w940000 a) := fun _ => rfl
  have w081994 : ∀ a b : w882018 (Fin g), (w040172 (w940000 a) (w940000 b) : ℂ) =
    (w126535 a b : ℚ) := fun a b => by
    simp [w040172, w126535, w940000, dotProduct]
  have key : ∀ σ : w581640 (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ w429632 _ → φ σ (π b) = π b) →
      ∃ (U : w882018 (Fin g) →ₗ[ℚ] w882018 (Fin g)) (d : ℂ), (∀ l ∈ w429632 _,
        U l ∈ w429632 _) ∧
        (∀ a, K • a ∈ w429632 _ → σ.1 (w498431 Ω (w940000 a)) = d * w498431 Ω
          (w940000 a)) ∧ ∀ a, n • a ∈ w429632 _ →
          φ σ (π a) = π (U a) ∧ σ.1 (w498431 Ω (w940000 a)) = d * w498431 Ω
            (w940000 (U a)) ∧
            ∀ b, n • b ∈ w429632 _ →
              σ.1 (w244397 (w126535 a b)) = w244397 (w126535 (U a) (U b)) :=
              fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, w188269⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := w252033 u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ w429632 _ → φ σ (π a) = π (U' a) :=
      fun a ha => by
      rw [hπ, hπ, v₁, (w188269 _ (w273587.2 ha)).1]
    have up : ∀ {c : ℕ} {a : w882018 (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ w429632 _ →
        (n * (2 * K ^ 2)) • a ∈ w429632 _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (w188269 _ (w273587.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(w188269 _ (w273587.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        w640583 h.sg K0 (fun b hb => ?_) ha]
      refine w377045.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← w081994, ← w081994, v₁, v₁]
      exact (w188269 _ (w273587.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (w273587.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : w581640 (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := w123647 a
      obtain ⟨S, hS⟩ := w432803 h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, w838305⟩ :=
    w573691.exists_mem_open
    (isOpen_ne_fun h.sg.w515119.v887515
    continuous_const) (Function.ne_iff.1 h.sg.w071314)
  obtain ⟨a₀, rfl⟩ := w877994 x1
  replace w838305 : w498431 Ω (w940000 a₀) ≠ 0 := w838305
  obtain ⟨n₀, n0, hn⟩ := w123647 a₀
  choose θ hθ using fun a : w882018 (Fin g) =>
    w562312 e (x := w498431 Ω (w940000 a) / w498431 Ω
      (w940000 a₀)) fun σ hσ => by
    obtain ⟨k, w450000, hk⟩ := w123647 a
    let σ' : w581640 (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero w450000 n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have w456038 : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have w475049 : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 w838305 (by rw [w475049, c, zero_mul])
    rw [map_div₀, w456038, w475049, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => w019208 e (x := w244397 t)
    (let _ := e.toAlgebra; (w490886 t).tower_top w456366)
  obtain ⟨S, hS⟩ := w432803 h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ
    ((S₀ ∪ S : Finset w456366) : Set w456366)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : w982096) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S,
    z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset w456366) : Set w456366), ⟨⟩,
      le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : w558530 M' => show ∃ σ : w581640 (e '' M), ∀ z,
    σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := w475140 e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : w581640 (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : w558530 M') (N : ℕ), N ≠ 0 → ∃ U, w765458 E θ γ.1 N U ∧
      ∀ a : w882018 (Fin g), N • a ∈ w429632 _ → φ (s γ) (π a) = π (U a) :=
        fun γ N w314287 => by
    obtain ⟨U, d, u₁, w188269, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 w314287
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 w838305 (by rw [w188269 a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, w188269 a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : w558530 M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ w429632 _ →
    a' ∈ w429632 _) := fun γ a => by
    obtain ⟨N, w314287, hN⟩ := w123647 a
    obtain ⟨U, u1, w780697⟩ := lw γ N w314287
    exact ⟨U a, w780697 a hN, u1.1 a⟩
  let α : w558530 M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := w374694 (L := w429632 (Fin g)) π.rangeRestrict
    (fun a ha => w377045.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : w882018 (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, w838305, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ w838305]⟩, ⟨fun γ N w314287 => (lw γ N w314287).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N w314287 => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, w512847⟩ := w432803 h w314287
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (w512847 _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end w403962.w732699.v935882

end

section

section
open w403962.v050459 w403962.v310521
open Module Matrix
noncomputable section
namespace w403962.w732699.w418408.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w354139 {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ}
    {y : v892385 (Fin g) r → k} (h : w118311 ζ D ⊤ y) :
    w118311 (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → v892385 (Fin g) r) M,
    v179119 m (e ζ) M = e (v179119 m ζ M) := fun m M => by
    simp only [v179119, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → v892385 (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem w458603 (z : r ≠ 0) {D : ℕ} {y : v892385 (Fin g) r →
    ℂ} (h : w118311 (w244397 (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (v892385 (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ w845944 g r,
      eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ :=
    (w914580 id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (w913182 z x).1 (fun Ω s =>
      (hx (w271768 r Ω)).symm.trans (w071390 (fun c =>
        ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ =>
    eval (c • w271768 r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem w174437 (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (v384566 g) + 1) → v892385 (Fin g) r → ℂ,
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ w845944 g r,
        eval (fun j => L j ⬝ᵥ v) Q = 0) {y : v892385 (Fin g) r → ℂ}
    (p : w351299 (y · ≠ 0)) (h : w118311 (w244397 (1 / r ^ 2)) D ⊤ y) :
      y ∈ w845944 g r := by
  obtain ⟨o, c, u₀, s₀⟩ := w209297 (g := g)
  have im := fun u (s : u ∈ {u : v384566 g | w021954 (w681049 u)}) =>
    w580758 ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : v384566 g | w021954 (w681049 u)},
    w650741 r u ∈ w845944 g r := fun u s => w495572 ▸ ⟨u, s, rfl⟩
  obtain ⟨I, w584435, hI⟩ :=
    w139693 o c ⟨u₀, s₀⟩ (w844319 (r := r))
  obtain ⟨w, hw⟩ :=
    w181414 (w844319 u₀ s₀) (im u₀ s₀)
  have a := w118980 w584435 D₁ (X ∘ w) (fun Q q =>
    hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [w962937]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k =>
        w458603 z h k (by
        rw [← w495572]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using w656527 ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine w719198 d z ?_ p
  rw [← w495572]
  refine w314054 o c w844319 im (fun t => ?_) (x := ∏ i,
    X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, w650741] using b₂
  · rw [w495572] at k ⊢
    refine w719198 d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem w663579 {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (s : w021954 Ω) :
    w351299 fun b : v892385 (Fin g) r =>
      w498431 Ω (w940000 (w560311 b)) ≠ 0 :=
        w656527 ((by norm_num : 2 ∣ 8).trans d) z s

theorem w329559 :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = w244397 (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : v892385 (Fin g) r → k,
      w351299 (y · ≠ 0) →
      w118311 ζ (D (g + r)) ⊤ y → w501740 e y := by
  obtain ⟨A, w929975, hA⟩ := w374282
  obtain ⟨B, w010438, hB⟩ := v475981.w762437 w929975
  have q := v475981.w459202.mul v475981.w459202
  refine ⟨_, ((q.add (v475981.w356407 2)).mul
    (((w010438.w713668.mul (q.add (v475981.w356407 3))).pow
    (q.add (v475981.w356407 1))).add
    (v475981.w356407 1))).1, fun g r k _ e ζ w112077 d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ :=
    w174437 d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ :=
      w719635 (fun u : w845944 g r => u.1) (hA g r ((by
        norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (v384566 g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod,
        Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (w112077 ▸ w354139 e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, w271768]

end w403962.w732699.w418408.Cone

end

end

section
open Module Matrix
noncomputable section
namespace w403962.w732699.w418408

variable {k k' : Type} [Field k] [Field k'] {g r D : ℕ} {N : ℕ∞} {ζ : k}
section

theorem w068900 {κ I : Type} [Fintype κ] (φ : k →+* k') (P : I → Prop) (R : κ → I →
    k) (w : κ → k') :
    (∀ x : κ → k', (∀ i, P i → ∑ m, x m * φ (R m i) = 0) → ∑ m, x m * w m = 0) ↔
      ∀ x : κ → k, (∀ i, P i → ∑ m, x m * R m i = 0) → ∑ m, φ (x m) * w m = 0 := by
  classical
  refine ⟨fun h x a => h _ fun i p => ?_, fun h x a => ?_⟩
  · simpa only [map_sum, map_mul, map_zero] using congrArg φ (a i p)
  let _ := φ.toAlgebra
  let b := Basis.ofVectorSpace k k'
  let s := Finset.univ.biUnion fun m => (b.repr (x m)).support
  have e (m) : x m = ∑ j ∈ s, φ (b.repr (x m) j) * b j := by
    conv_lhs => rw [← b.linearCombination_repr (x m), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (s := s)
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (x m)).support) (Finset.mem_univ m))
        (fun i a => a • b i)
        (fun _ _ => zero_smul _ _)]
    rfl
  have z (j) : ∑ m, φ (b.repr (x m) j) * w m = 0 := h _ fun i p => by
    have := congrArg (fun u => b.repr u j) (a i p)
    simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm (x m), show φ (R m i) * x m = R m i • x m from rfl, map_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun m _ => by rw [e m, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_zero (b j), ← z j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

end

theorem w762239 :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = w244397 (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : v892385 (Fin g) r → k,
      w351299 (y · ≠ 0) →
      w118311 ζ (D (g + r)) ⊤ y → w501740 e y :=
        Cone.w329559

end w403962.w732699.w418408

end

end

end
