import P.M36505

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E w581521.E.w344946 w581521.Top.U Module w581521.w234091 IsUltrametricDist Filter Topology
open w581521.E.w590302 hiding w600122 w101144
open scoped w581521.E.w590302
open W (w748115 w039537 v699051)
open w692049 (w962158)
variable {n N : ℕ} {D₀ D : w063846} {ι α : w271790 D₀ D} {β : w427199 n ℚ}
theorem w941978 {K : Type} [Field K] [CharZero K] {a b : Type} (c : ℚ) (A : Matrix a b ℚ) : w246276 K (c • A) = (c : K) • w246276 K A :=
  Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem w785958 (h : w962158 N β) : w962158 N β⁻¹ :=
  let ⟨a, b, A, B, c, d⟩ := h
  ⟨a, (isUnit_nonsing_inv_det β b.isUnit).ne_zero, B, A, d, by rwa [nonsing_inv_nonsing_inv β b.isUnit]⟩
theorem w680760 {M : ℕ} (h : w962158 N β) (d : N ∣ M) (p : 0 < M) : w962158 M β := by
  obtain ⟨k, rfl⟩ := d
  have e : w692049.w277309 ((k : ℤ) • 1) = (k : ℚ) • (1 : w427199 n ℚ) := (w669053 _ _).trans (by rw [map_one, Int.cast_natCast])
  exact mul_one β ▸ w478365 h ⟨Nat.pos_of_mul_pos_left p, by simp, _, _, e, by rwa [inv_one]⟩
theorem w543100 (x : w060009 ι) {Y : ℕ} (b : w748115 D₀ D ι 1 Y)
    (s : ∀ a, w684624 a ∈ Submodule.span ℤ {v | ∃ z x, E.w137743 D ⊤ z ∧ v = w692049.w277309 z *ᵥ ι *ᵥ w684624 x}) {β : w427199 D.n ℚ} (a : D.Hom D β)
    (l : β ∈ v642264 D.L ℚ) (d : w962158 N β) : w748115 D₀ D (β * ι) N Y ∧ (∀ i j, ((β * ι) i j).den ∣ N) ∧
      (∀ ω ∈ W.w137743 D₀, ∃ ω' ∈ W.w137743 D, β * ι * ω = ω' * (β * ι) ∧ ι * ω = ω' * ι) ∧
      ∀ a, (N : ℚ) • w684624 a ∈ Submodule.span ℤ {v | ∃ z x, E.w137743 D ⊤ z ∧ v = w692049.w277309 z *ᵥ (β * ι) *ᵥ w684624 x} := by
  obtain ⟨p, z, A, B, e, e'⟩ := d
  have i := mul_nonsing_inv β z.isUnit
  have c : ∀ X ∈ v325187 D.L ℚ, ∀ v, β *ᵥ X *ᵥ ι *ᵥ v = X *ᵥ (β * ι) *ᵥ v := fun X q v => by
    rw [mulVec_mulVec _ β, w160964.1 l X q, ← mulVec_mulVec, mulVec_mulVec v]
  have w807418 : ∀ i j, ((β * ι) i j).den ∣ N := fun i j => by
    have : w234091.w277309 (A * x.J) = (N : ℚ) • (β * ι) := (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) e x.j).trans (Matrix.smul_mul _ _ _))
    rw [eq_div_of_mul_eq (Nat.cast_ne_zero.2 p.ne') ((mul_comm _ _).trans (congrFun₂ this i j).symm), ← Int.natCast_dvd_natCast]
    exact (show Rat.divInt ((A * x.J) i j) N = _ from Rat.divInt_eq_div _ _) ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨N, p, le_rfl, w807418⟩, (rank_mul_eq_right_of_isUnit_det _ _ z.isUnit).trans b.2.1, x.w168457.mul a.1, fun y u =>
    w528135 β ι y ▸ a.2 _ (b.2.2.2.1 y u), b.2.2.2.2.1, fun v _ => ?_⟩, w807418, fun ω w => (x.w481399 w).imp fun ω' q => ⟨q.1, by
      rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, w723328.1 l _ q.1, Matrix.mul_assoc], q.2⟩, fun v => ?_⟩
  · rw [← one_mulVec v, ← i, ← mulVec_mulVec, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine x.top (fun X q v => ?_) _
    exact Submodule.subset_span ⟨X, v, w327887.1 q, c X q v⟩
  · rw [show (N : ℚ) • w684624 v = β.mulVecLin.restrictScalars ℤ (w684624 (B *ᵥ v)) from show _ = β *ᵥ _ by
      rw [w680328, show w234091.w277309 B = _ from e', mulVec_mulVec, mul_smul_comm, i, smul_mulVec, one_mulVec], ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ (s _)
    rintro _ ⟨z, v, q, rfl⟩
    exact Submodule.subset_span ⟨z, v, q, c _ (w907377 q) _⟩
theorem v952775 {l : ℕ} (h : 1 < l) (K Q c : ℕ) : ∃ m, 0 < m ∧ K * (Q * m) ^ c < l ^ m := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt c (Nat.one_lt_cast (α := ℝ).2 h)).const_mul (K * Q ^ c : ℝ)
  obtain ⟨m, a, b⟩ := ((eventually_gt_atTop 0).and (this.eventually_lt_const (u := 1) (by simp))).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), mul_assoc, ← mul_pow] at b
  exact ⟨m, a, by exact_mod_cast b⟩
variable {l : ℕ} [Fact l.Prime] {C₀ : D₀.v410370} {C : D.v410370} {k : w870640} {m : ℕ} {𝔥 : w579530 D.n ℚ_[l]} {ε : w427199 D.n ℚ_[l]}
theorem w986624 {d j c : ℕ} (h : w962158 (d * l ^ j) β) (a : ‖v083616 ℚ_[l] β‖ ≤ l ^ c) (b : ‖v083616 ℚ_[l] β⁻¹‖ ≤ l ^ c) : w962158 (d * l ^ c) β := by
  have q : ∀ (β : w427199 n ℚ) A, w692049.w277309 A = ((d * l ^ j : ℕ) : ℚ) • β → ‖v083616 ℚ_[l] β‖ ≤ l ^ c → ∃ A, w692049.w277309 A = ((d * l ^ c : ℕ) : ℚ) • β :=
    fun β A e a => w695490.int (l := l) (w927746 w695490.v023688 (j := j) (A := (l ^ c : ℤ) • A) ((w669053 _ _).trans (by
      rw [show v930430 ℚ A = _ from e, smul_smul, smul_smul]; congr 1; push_cast; ring))) (by
        rw [w315169, norm_smul, Rat.cast_natCast, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, mul_assoc]
        exact mul_le_one₀ (norm_natCast_le_one _ d) (by positivity) (inv_mul_le_one_of_le₀ a (by positivity)))
  obtain ⟨p, z, A, B, e, e'⟩ := h
  obtain ⟨A', f⟩ := q _ A e a
  obtain ⟨B', f'⟩ := q _ B e' b
  exact ⟨Nat.mul_pos (Nat.pos_of_mul_pos_right p) (v023688 c), z, A', B', f, f'⟩
theorem w053974 (w338389 : w365847) (a : D₀.Hom D α) {σ y u u'} {g : w427199 D₀.n ℚ_[l]} {g' : w427199 D.n ℚ_[l]} (p : C₀.w180751 σ y y u) (q : C.w180751 σ (w039537 α y) (w039537 α y) u')
    (t : w977758 u g) (t' : w977758 u' g') : ∃ β : w271790 D₀ D, D₀.Hom D β ∧ w039537 α y = w039537 β y ∧ g' * w246276 ℚ_[l] α = w246276 ℚ_[l] β * g := by
  obtain ⟨β, b, ⟨d, A, B, d0, e, e', c⟩, r⟩ := w338389 D₀ D C₀ C σ α y y _ u u' a p q
  have := (w642718.mul t' (.const A)).eq ((w642718.const B).mul t) fun j => c _ (v023688 j)
  rw [← w112189, ← w112189, e, e', w941978, w941978, Matrix.smul_mul, Matrix.mul_smul] at this
  exact ⟨β, b, r, smul_right_injective _ (by simpa using d0.ne') this⟩
theorem w492736 (w338389 : w365847) (w317680 : w001289) (w748634 : w276988) (x : w060009 ι) (a : D₀.Hom D ι) {y} (w357546 : Top.w042895 D₀ (D₀.v804134 y)) (h : C₀.w231743 k y) {g' : w427199 D.n ℚ_[l]}
    (m : g' ∈ w611110 l C k (w039537 ι y)) : ∃ g ∈ w611110 l C₀ k y, x.ex _ g = g' := by
  obtain ⟨u', ⟨σ, f, q⟩, t'⟩ := id m
  obtain ⟨u, p⟩ := (w748634 D₀ C₀ k y h).2.1 σ f
  obtain ⟨g, t⟩ := w412079 (l := l) p
  have m' : g ∈ w611110 l C₀ k y := ⟨u, ⟨σ, f, p⟩, t⟩
  obtain ⟨β, b, r, e⟩ := w053974 w338389 a p q t t'
  obtain rfl := w326862 w357546 (w390879 a.1 b.1 r) fun ω w => (x.w481399 w).imp fun ω' s => ⟨s.2, Matrix.map_injective Rat.cast_injective
    (show w246276 ℚ_[l] _ = w246276 ℚ_[l] _ by
      have : w246276 ℚ_[l] (β * ω) * g = w246276 ℚ_[l] (ω' * β) * g :=
        calc w246276 ℚ_[l] (β * ω) * g = w246276 ℚ_[l] β * (g * w246276 ℚ_[l] ω) := by
              rw [w675402, Matrix.mul_assoc, show g * w246276 _ ω = w246276 _ ω * g from w329786 w317680 m' ω w]
          _ = g' * w246276 ℚ_[l] (ι * ω) := by rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, w675402]
          _ = _ := by rw [s.2, w675402, ← Matrix.mul_assoc, show g' * w246276 _ ω' = w246276 _ ω' * g' from w329786 w317680 m ω' s.1, Matrix.mul_assoc, e,
              ← Matrix.mul_assoc, ← w675402]
      simpa only [Matrix.mul_assoc, (v449048 (w098861 m').1).1, Matrix.mul_one] using congrArg (fun A : w892880 D.n D₀.n ℚ_[l] => A * g⁻¹) this)⟩
  exact ⟨g, m', x.w623490 (w255639.1 (w329786 w317680 m')) (w255639.1 (w329786 w317680 m)) e⟩
theorem w225675 (m0 : v132643) {y} (h : ∀ g ∈ w611110 l C k y, ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) (p : 0 < N) (d : 3 ∣ N) (d' : l ^ m ∣ N) (u) (q : v419327 C k y u) :
    ∀ γ ∈ w915440 m 𝔥, ∃ γ' ∈ w915440 m 𝔥, w217210 N (u N * γ.1) (γ'.1 * u N) := fun γ w => by
  obtain ⟨σ, f, r⟩ := id q
  obtain ⟨g, t⟩ := w412079 (l := l) r
  obtain ⟨x', v, r', c⟩ := (w964141 C).tot N σ y y u p d r _ (w893910 w.1 (C.wf _ _ _ _ r).1)
  obtain ⟨β, b, -, c'⟩ := (m0 D (w964141 C) σ y y u r).2.1 γ w.1 x' v r'
  have e := w917721 (w587449 (w125699 c) w608540) (c' N p)
  obtain ⟨g, k, rfl⟩ := w422817 (w098861 ⟨u, q, t⟩)
  have gp : g ∈ v747052 m D.L 𝔥 := ⟨k, w526161 (h _ ⟨u, q, t⟩)⟩
  have s := (w968726 (by positivity)).2 (w266240 r t p d' w608540)
  have o : (w511522 l β * g)⁻¹ * (g * w511522 l γ) ∈ v747052 m D.L 𝔥 := w750914 (mul_mem (w324636 b) k) (mul_mem k (w324636 w.1)) (by
    rw [Units.val_mul, Units.val_mul, w991834, w991834]
    refine w881442 (w881442 ?_ ((w968726 (by positivity)).2 (w577697.1 (w825642 d' e)))) ?_
    · rw [w392289, ← sub_mul]; exact (w962180 (nz γ.1) _).trans s
    · rw [w392289, ← mul_sub]; exact (w110838 (nz β.1) _).trans ((norm_sub_rev _ _).trans_le s))
  have := mul_mem (mul_mem (mul_mem gp (show w511522 l γ ∈ _ from w.2)) (inv_mem o)) (inv_mem gp)
  rw [show g * w511522 l γ * ((w511522 l β * g)⁻¹ * (g * w511522 l γ))⁻¹ * g⁻¹ = w511522 l β by group] at this
  exact ⟨β, ⟨b, this⟩, e⟩
theorem w618898 {γ : w473129 D.n} (w : γ ∈ D.w499190 3) {x} (h : x ∈ D.X) {g} (m : g ∈ w611110 l C k (v089970 γ x)) :
    w954871 l γ⁻¹.1 * (g * w954871 l γ.1) ∈ w611110 l C k x :=
  let ⟨_, ⟨_, f, r⟩, t⟩ := m
  ⟨_, ⟨_, f, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ ((C.one x h _ fun _ => γ.1).2 ⟨γ, w, rfl, fun _ _ => w608540⟩) r)
    ((C.one _ (w893910 w h) x fun _ => γ⁻¹.1).2 ⟨γ⁻¹, inv_mem w, by rw [← v286093.w963817, inv_mul_cancel, v286093.v834731], fun _ _ => w608540⟩)⟩,
    (w642718.const _).mul (w642718.mul t (.const _))⟩
variable (l) in
theorem w709383 (ul : w835103) (x : w060009 ι) (a : D₀.Hom D ι) {γ : w473129 D₀.n} (w : γ ∈ D₀.w499190 3) : ∃ γ' : w473129 D.n, w608183.w858857 γ' ∈ w608183.Q D ∧
    (w608183.w858857 γ').1 * ι = ι * w692049.w277309 γ.1 ∧ (w511522 l γ').1 = x.ex _ (w954871 l γ.1) := by
  have q := w396008 ul w
  have i := x.w426225 q (w619373 γ).1
  have e := fun A => x.w477719 (Int.castRingHom ℚ) A
  have i' : x.ex ℤ γ.1 * x.ex ℤ γ⁻¹.1 = 1 := Matrix.map_injective (Int.castRingHom ℚ).injective_int
    (show Matrix.map _ _ = Matrix.map _ _ by rw [Matrix.map_mul, e, e, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  have w253539 : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have r : x.ex ℚ (w692049.w277309 γ.1) * ι = ι * w692049.w277309 γ.1 := x.w999026 q
  have e' : (w608183.w858857 ⟨_, _, i', mul_eq_one_comm.1 i'⟩).1 = x.ex ℚ (w692049.w277309 γ.1) := e _
  refine ⟨_, w451526 (e' ▸ w468310 (x.w233688 q (w573008 two_pos w).1.1) i (a.2 _ w253539) ?_) (e' ▸ x.w733122 q), e' ▸ r,
    (w991834 _).trans (x.w477719 (Int.castRingHom ℚ_[l]) γ.1)⟩
  rw [show ι.map _ *ᵥ _ = w039537 ι D₀.y₀ from rfl, ← w528135, r, w528135, w009614]
  exact a.2 _ (w893910 w w253539)
theorem w321623 {c : ε ∈ v325187 D.L ℚ_[l]} {i : ε * ε = ε} (z : 0 < m) {u : w276613 l D.L} (d : ‖ε * (u.1.1 - 1)‖ ≤ ‖(l : ℚ_[l])‖ ^ m) :
    w612598 c i u ∈ v747052 m D.L 𝔥 := by
  rw [show ε * (u.1.1 - 1) = (w612598 c i u).1 - 1 from show _ = f670928 ε _ - 1 by rw [f670928]; noncomm_ring] at d
  obtain ⟨g', j, a, b⟩ := w244725 (d.trans_lt (pow_lt_one₀ w575353.le v385814 z.ne'))
  exact ⟨⟨w133990 c i u.2.1, a, Units.inv_eq_of_mul_eq_one_right j ▸ b⟩, w597205 (v747052 m D.L 𝔥).one_mem.2 d⟩
set_option maxHeartbeats 800000 in
theorem w046201 (c : ε ∈ v325187 D.L ℚ_[l]) (i : ε * ε = ε) (e1 : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) {b t : w608183.w476069 D.n} {γ : w473129 D.n}
    {ν g W v : v508713 D.n l} {κ G : w427199 D.n ℚ_[l]} {j d s : ℕ} (w477336 : b ∈ w608183.Q D) (w020806 : t ∈ w608183.Q D) (w015134 : w608183.w858857 γ ∈ w608183.Q D) (t1 : t ≠ 1)
    (w271599 : w962158 (l ^ j) b.1) (nb : ‖v083616 ℚ_[l] b.1‖ ≤ l ^ j ∧ ‖v083616 ℚ_[l] b.1⁻¹‖ ≤ l ^ j) (dt : w962158 d t.1) (z : 0 < m) (w353001 : m ≤ j)
    (w456038 : ‖κ - 1‖ < ‖(l : ℚ_[l])‖ ^ m) (w475049 : v083616 _ b.1 = κ * G) (w303567 : v083616 _ b.1 * ε = κ * ε) (e : w511522 l γ = ν * g * W * v)
    (hν : ν ∈ w276613 l D.L) (n : ‖ν.1 - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (3 * j)) (hg : g ∈ w276613 l D.L) (w605533 : g ∈ v747052 m D.L 𝔥) (w321856 : Commute v (w608183.w733344 l t))
    (w236842 : ∀ T ∈ ({W * w608183.w733344 l t * W⁻¹, (W * w608183.w733344 l t * W⁻¹)⁻¹} : Set _), ‖G * g.1 * T.1 * (G * g.1)⁻¹‖ ≤ l ^ s) :
    b * w608183.w858857 γ * t * (b * w608183.w858857 γ)⁻¹ ∈ w026565 m 𝔥 (W * w608183.w733344 l t * W⁻¹).1 c i (d * l ^ s) := by
  obtain ⟨κ', w674330, -⟩ := w244725 (w456038.trans_le w951036)
  obtain ⟨κ, rfl⟩ := IsUnit.of_mul_eq_one _ w674330
  obtain rfl : G = (κ⁻¹ * w608183.w733344 l b).1 := ((Units.inv_mul_eq_iff_eq_mul κ).2 w475049).symm
  have q : w608183.w733344 l (b * w608183.w858857 γ * t * (b * w608183.w858857 γ)⁻¹) = w608183.w733344 l b * ν * g * (W * w608183.w733344 l t * W⁻¹) * (w608183.w733344 l b * ν * g)⁻¹ := by
    rw [map_mul, map_mul, map_inv, map_mul, show w608183.w733344 l (w608183.w858857 γ) = _ from e, mul_assoc _ _ (w608183.w733344 l t), mul_assoc _ v, w321856.eq]
    group
  have n1 : ‖(w608183.w733344 l b * ν * (w608183.w733344 l b)⁻¹).1 - 1‖ < 1 := by
    rw [show (w608183.w733344 l b * ν * (w608183.w733344 l b)⁻¹).1 - 1 = v083616 _ b.1 * (ν.1 - 1) * v083616 _ b.1⁻¹ by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← coe_units_inv, b.mul_inv, map_one]; rfl]
    refine ((norm_mul₃_le).trans (mul_le_mul (mul_le_mul nb.1 n (norm_nonneg _) (by positivity)) nb.2 (norm_nonneg _)
      (by positivity))).trans_lt (lt_of_eq_of_lt ?_ (pow_lt_one₀ (w575353 (l := l)).le v385814 (z.trans_le w353001).ne'))
    have := (w695490.v596482 (l := l)).trans' one_pos
    rw [Padic.norm_p, inv_pow, inv_pow, pow_mul']
    field_simp
  obtain ⟨κ₁, w399631, a1, a2⟩ := w244725 (w346673 le_rfl n1 (w456038.trans_le w951036))
  rw [← Units.val_mul] at w399631 a1
  rw [← Units.inv_eq_of_mul_eq_one_right w399631] at a2
  have w612395 : ∀ T ∈ ({W * w608183.w733344 l t * W⁻¹, (W * w608183.w733344 l t * W⁻¹)⁻¹} : Set _),
      ‖(w608183.w733344 l b * ν * g * T * (w608183.w733344 l b * ν * g)⁻¹).1‖ ≤ l ^ s := fun T u => by
    have := w236842 T u
    rw [← Units.val_mul, ← coe_units_inv, ← Units.val_mul, ← Units.val_mul] at this
    rw [show w608183.w733344 l b * ν * g * T * (w608183.w733344 l b * ν * g)⁻¹ = w608183.w733344 l b * ν * (w608183.w733344 l b)⁻¹ * κ * (κ⁻¹ * w608183.w733344 l b * g * T *
      (κ⁻¹ * w608183.w733344 l b * g)⁻¹) * (w608183.w733344 l b * ν * (w608183.w733344 l b)⁻¹ * κ)⁻¹ by group]
    exact (w962180 a2 _).trans ((w110838 a1 _).trans this)
  have d1 := w478365 w271599 (w842341 γ)
  refine ⟨mul_mem (mul_mem (mul_mem w477336 w015134) w020806) (inv_mem (mul_mem w477336 w015134)), fun z => t1 (conj_eq_one_iff.1 z),
    w986624 (j := j + j) ?_ ((congrArg (‖·.1‖) q).trans_le (w612395 _ (.inl rfl))) ?_, ⟨_, w085313 w477336⟩ * ⟨ν, hν⟩ * ⟨g, hg⟩,
    congrArg Units.val ((congrArg (· * _) q).trans (inv_mul_cancel_right _ _)), ?_⟩
  · have := w478365 (w478365 d1 dt) (w785958 d1)
    rwa [mul_one, mul_comm _ d, mul_assoc d, ← pow_add, ← Units.val_mul, ← coe_units_inv] at this
  · have := w612395 _ (.inr rfl)
    rw [← conj_inv, ← q, ← map_inv] at this
    rwa [← coe_units_inv]
  · rw [map_mul, map_mul]
    refine mul_mem (mul_mem (w321623 z ?_) (w321623 z ((w110838 e1 _).trans (n.trans (pow_le_pow_of_le_one w575353.le v385814.le (by omega))))))
      ⟨w522165 e1 (w217714 e1 w605533.1.2.1) (w217714 e1 w605533.1.2.2), (w729035 h).2 w605533.2⟩
    rw [mul_sub, ← w160964.1 (w085313 w477336).2 ε c, show (w608183.w733344 l b).1 * ε = _ from w303567, mul_one, ← sub_one_mul]
    exact (w962180 e1 _).trans w456038.le
end w581521.E7
