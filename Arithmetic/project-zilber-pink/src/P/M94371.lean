import P.M86378
import P.M11612
import P.M07660

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w786757
open Matrix w581521.L w581521.w476069 w581521.LT.A w380013 w380013.K w380013.A Complex
open w692049 (w555103)
open v011509 (v157470 w150603)
open w933418 (v083616 v159054 w940399 w846758)
variable {p : ℕ}

def w665339 (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem w316243 (e : Loc p) : Function.Injective (w665339 e) := Subtype.val_injective.comp (w671525 e)
theorem w411702 (e : Loc p) (w) : w665339 e (e.w836620 w) = e.v.σ (w665339 e w) := e.hK.1 w.1
theorem w309189 (e : Loc p) (w) : w665339 e w ∈ e.w.V := (e.ι w).2
theorem w145165 (k : w586316) {ι a b : Type} [Finite ι] [Finite a] [Finite b] (R : ι → Matrix a b ℂ → Prop) (u : ∀ i M M', R i M → R i M' → M = M')
    (s : ∀ i M (σ : w509195), R i M → R i (M.map σ)) : ∃ c, ∀ p (e : Loc p), c < p → ∀ i M, R i M → ∃ M₀ : Matrix a b e.W, M₀.map (w665339 e) = M := by
  have : ∀ t : ι × a × b, ∃ c, ∀ M, R t.1 M → ∀ p (e : Loc p), c < p → ∃ w, w665339 e w = M t.2.1 t.2.2 := fun t => by
    by_cases! h : ∃ M, R t.1 M
    · obtain ⟨M, h⟩ := h
      obtain ⟨q, f⟩ := w733864 fun σ => congrFun₂ (u _ _ _ (s _ _ σ h) h) t.2.1 t.2.2
      exact (k.1 _ (f ▸ isAlgebraic_algebraMap q)).imp fun c g M' h' => u _ _ _ h h' ▸ g
    · exact ⟨0, fun M g => (h M g).elim⟩
  choose c h using this
  obtain ⟨c', g⟩ := Finite.exists_le c
  refine ⟨c', fun p e l i M r => ?_⟩
  choose w f using fun x y => h (i, x, y) M r p e ((g _).trans_lt l)
  exact ⟨of w, Matrix.ext f⟩
theorem w224853 {R R' : Type} [CommRing R] [CommRing R'] {l : ℕ} (φ : R →+* R') (u : Fin l → Rˣ) (w) :
    φ (v157470 u w) = (v157470 (fun k => Units.map (φ : R →* R') (u k)) w).1 := by
  change (Units.map (φ : R →* R') _).1 = _
  simp only [v157470, map_prod, map_zpow]
theorem w184731 {R : Type} [CommRing R] {l : ℕ} {φ : R →+* R} {u : Fin l → Rˣ} (h : ∀ k, φ (u k) = u k) (w) : φ (v157470 u w) = v157470 u w := by
  rw [w224853, show (fun k => Units.map (φ : R →* R) (u k)) = u from funext fun k => Units.ext (h k)]
theorem w532284 {R R' : Type} [CommRing R] [CommRing R'] {n l : ℕ} (H : w555103 n l) (φ : R →+* R') (u : Fin l → Rˣ) :
    (w150603 H u).map φ = w150603 H fun k => Units.map φ (u k) := by simp only [w150603, diagonal_map (map_zero φ), w224853]
theorem v918797 (e : Loc p) : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
theorem v236714 (w : w460388) (e : Loc p) {c : ℂ} (m : c ∈ e.K) (z : c ≠ 0) (s : e.v.σ c = c) :
    ∃ (k : ℤ) (u : e.Wˣ), e.w836620 u = u ∧ c = w665339 e u * p ^ (-k) := by
  have := (w.2 p e).1.1
  obtain ⟨-, pa, w382937, -⟩ := w788783 w e
  have k : ∀ a : e.W, w665339 e a ≠ 0 → ∃ (j : ℕ) (u : e.Wˣ), w665339 e a = w665339 e u * p ^ j := fun a h => by
    obtain ⟨j, b, f, rfl⟩ := WfDvdMonoid.max_power_factor' (a₀ := a) (x := p) (fun o => h (o ▸ map_zero _))
      fun o => w382937.ne_top (Ideal.span_singleton_eq_top.2 o)
    exact ⟨j, (w113031 pa w382937 f).unit, by simp [mul_comm]⟩
  obtain ⟨j, u, f⟩ : ∃ (k : ℤ) (u : e.Wˣ), c = w665339 e u * p ^ (-k) := (e.W.mem_or_inv_mem ⟨c, m⟩).elim
    (fun h => let ⟨j, u, f⟩ := k ⟨_, h⟩ z; ⟨-j, u, f.trans (by simp)⟩) fun h => by
      obtain ⟨j, u, f⟩ := k ⟨_, h⟩ (inv_ne_zero z)
      exact ⟨j, u⁻¹, inv_injective (f.trans (by simp [mul_comm]))⟩
  refine ⟨j, u, w316243 e (mul_right_cancel₀ (zpow_ne_zero (-j) (v918797 e)) ?_), f⟩
  rw [w411702, ← f, ← s, f, map_mul, map_zpow₀, map_natCast]
theorem w161593 (e : Loc p) (u : e.Wˣ) (k : ℤ) : e.w.V.valuation (w665339 e u * p ^ k) = e.w.V.valuation p ^ k ∧ (w665339 e u * p ^ k ∈ e.w.V ↔ 0 ≤ k) := by
  have a : e.w.V.valuation (w665339 e u * p ^ k) = e.w.V.valuation p ^ k := by
    rw [map_mul, map_zpow₀, show e.w.V.valuation (w665339 e u) = 1 from (e.w.V.valuation_eq_one_iff _).1 (u.isUnit.map e.ι), one_mul]
  exact ⟨a, by rw [← e.w.V.valuation_le_one_iff, a, zpow_le_one_iff_right_of_lt_one₀ ((e.w.V.valuation.pos_iff).2 (v918797 e)) e.w.lt]⟩
theorem w309456 (e : Loc p) {q : ℚ} {j : ℕ} (N : ℕ) (h : (((p ^ j : ℕ) : ℚ) * q).den = 1) (m : (p : ℂ) ^ N * q ∈ e.w.V) :
    (((p ^ N : ℕ) : ℚ) * q).den = 1 := by
  generalize f : ((p ^ N : ℕ) : ℚ) * q = r
  replace m : (r : ℂ) ∈ e.w.V := by simpa [← f] using m
  have p1 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)
  have d : r.den ∣ p ^ j := Int.natCast_dvd_natCast.1 (by
    convert Rat.den_dvd (p ^ N * (((p ^ j : ℕ) : ℚ) * q).num) (p ^ j : ℕ)
    rw [Rat.divInt_eq_div, Int.cast_mul, Rat.coe_int_num_of_den_eq_one h, ← f]
    push_cast
    field_simp)
  refine Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right _ (e.v.hp.1.coprime_iff_not_dvd.2 fun ⟨c, g⟩ => ?_).symm) d
  obtain ⟨a, b, t⟩ := r.isCoprime_num_den
  refine absurd ((w161593 e 1 (-1)).2.1 ?_) (by norm_num)
  have t1 : (a * r.num + b * (p * c) : ℂ) = 1 := by rw [g] at t; exact_mod_cast t
  have t2 : (r * (p * c) : ℂ) = r.num := by have := r.mul_den_eq_num; rw [g] at this; exact_mod_cast this
  rw [Units.val_one, map_one, one_mul, _root_.zpow_neg_one, inv_eq_of_mul_eq_one_right (show (p : ℂ) * ((a * r + b) * c) = 1 by linear_combination t1 + a * t2)]
  exact mul_mem (add_mem (mul_mem (intCast_mem _ _) m) (intCast_mem _ _)) (natCast_mem _ _)

variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p} {τ : w427199 D.n ℚ} {ν : Fin e.l₀ → ℤ} {u : Fin e.l₀ → e.Wˣ} {h : w295602 D.n ℂ}
theorem w138027 {T a b c : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {M' : Matrix b c ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i j, M' i j ∈ A) (i j) : (M * M') i j ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem w873338 {T a b : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {x : b → ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i, x i ∈ A) (i) : (M *ᵥ x) i ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _)
theorem w018430 {d} (k : w940399 D D d τ) : w779333 D.L D.L (v083616 τ) := w842970.2 (B.w883293 (Rat.castHom ℂ) k.2.1.1)
variable (e) in
structure v568754 : Prop where
  w : w460388
  d : w558391 D e.𝔱 e.H₀ e.P₀
  P : ∃ P P' : w427199 D.n e.W, w364621 e P = e.P₀ ∧ w364621 e P' = e.P₀⁻¹
variable (e τ ν u) in
def v593690 : Prop := (∀ k, e.w836620 (u k) = u k) ∧
  v083616 τ * e.P₀ = e.P₀ * diagonal fun j => w665339 e.toLoc (v157470 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))
theorem w317680 {u : Fin e.l → e.Wˣ} (h : ∀ k, e.w836620 (u k) = u k) : w150603 e.H u ∈ w931492 e :=
  ⟨v011509.w954821 u, (w532284 _ _ _).trans (congrArg _ (funext fun k => Units.ext (h k)))⟩
theorem v593690.fin {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {V ν' u' N} (w : w847231 e.H e.H₀ (w364621 e F * e.P₀) V) (i : IsUnit e.P₀) (g : v593690 e τ ν u) (g' : v593690 e e.δ ν' u') (m : V *ᵥ ν' = e.μ)
    (b : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ (N : ℕ)) :
    ∃ t ∈ w931492 e, (p : ℂ) ^ (2 * N) • (w364621 e F * v083616 (τ * e.δ ^ N)) = w364621 e (t * w225860 p e.H e.μ N (V *ᵥ ν) e.W * F) := by
  refine ⟨_, w317680 (u := fun k => v157470 (u * u' ^ N) (V k)) fun k => w184731 (fun k => by simp [g.1, g'.1]) _, ?_⟩
  have k : v083616 (e.δ ^ N) * e.P₀ = _ := (congrArg (· * _) (map_pow (Rat.castHom ℂ).mapMatrix _ _)).trans (SemiconjBy.pow_right g'.2.symm N).eq.symm
  rw [← Matrix.mul_one (_ • _), ← Matrix.mul_one (w364621 e (_ * F)), ← mul_nonsing_inv _ (w141970 i), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  rw [w728465, Matrix.smul_mul, Matrix.mul_assoc, mul_assoc, k, ← mul_assoc, g.2, mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_smul, w014189,
    Matrix.mul_assoc (w364621 e _) (w364621 e F), diagonal_pow, diagonal_mul_diagonal, ← diagonal_smul, w150603, w225860, diagonal_mul_diagonal,
    show ∀ d, w364621 e (diagonal d) = diagonal fun i => w665339 e.toLoc (d i) from fun d => diagonal_map (map_zero (w665339 e.toLoc))]
  refine w748279.2 fun i j a => ?_
  have w747348 := abs_le.1 (b i)
  have w583709 := abs_le.1 (w725154 e.tow681938 i)
  have cp : ∀ v, v157470 (u' ^ N) v = v157470 u' v ^ N := fun v => (Finset.prod_congr rfl fun k _ => by
    rw [Pi.pow_apply, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]).trans (Finset.prod_pow _ _ _)
  rw [w886156, ← w i j a, v011509.w256484, cp, map_mul, map_pow, map_natCast, ← zpow_natCast (p : ℂ) (Int.toNat _), Int.toNat_of_nonneg (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith [Int.natCast_nonneg N])]
  simp only [Pi.smul_apply, Pi.pow_apply, w.v580090 a, m, smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow,
    dotProduct_add, dotProduct_smul, sub_eq_add_neg, neg_add, zpow_add₀ (v918797 e.toLoc), ← zpow_natCast (p : ℂ), ← zpow_natCast ((p : ℂ) ^ (_ : ℤ)),
    ← _root_.zpow_mul]
  push_cast
  rw [neg_mul, mul_comm _ (N : ℤ)]
  ring_nf
namespace v568754
variable (s : v568754 e)
include s
theorem w536605 {T : Type} [SetLike T ℂ] {A : T} (a : ∀ w, w665339 e.toLoc w ∈ A) : (∀ i j, e.P₀ i j ∈ A) ∧ ∀ i j, e.P₀⁻¹ i j ∈ A :=
  let ⟨_, _, b, c⟩ := s.P; ⟨fun _ _ => b ▸ a _, fun _ _ => c ▸ a _⟩
theorem v458770 : e.P₀.map e.v.σ = e.P₀ ∧ e.P₀⁻¹.map e.v.σ = e.P₀⁻¹ := by
  have a : e.P₀.map e.v.σ = e.P₀ := Matrix.ext e.fix.2.2
  exact ⟨a, (inv_eq_right_inv (by
    conv_lhs => lhs; rw [← a]
    rw [← Matrix.map_mul, s.d.r, Matrix.map_one _ (map_zero _) (map_one _)])).symm⟩
theorem v201174 {d} (k : w940399 D D d τ) (f : ∀ a ∈ e.𝔱, τ *ᵥ a = a) : ∃ ν u, v593690 e τ ν u := by
  obtain ⟨v, a⟩ := s.d.tor (w018430 k) (w233892 k) fun x m => M.w121806 (W := LinearMap.eqLocus (v083616 τ).mulVecLin LinearMap.id) (fun t b =>
    funext fun i => ((Rat.castHom ℂ).map_mulVec τ t i).symm.trans (congrArg _ (congrFun (f t b) i))) m
  have b : w150603 e.H₀ v = e.P₀⁻¹ * (v083616 τ * e.P₀) := by rw [a, ← mul_assoc, s.d.w384715, one_mul]
  have c := s.w536605 (A := e.K) fun w => w.1.2
  choose ν u f g using fun k => (s.d.σ.base.1 k).elim fun i o => by
    have t : (v k : ℂ) = w150603 e.H₀ v i i := by rw [w150603, diagonal_apply_eq, o, v011509.w408466]
    exact v236714 s.w e.toLoc (c := v k) (t ▸ b ▸ w138027 c.2 (w138027 (fun i j => SubfieldClass.ratCast_mem _ _) c.1) i i) (v k).ne_zero (by
      rw [t, ← map_apply (f := e.v.σ), b, Matrix.map_mul, Matrix.map_mul, s.v458770.1, s.v458770.2,
        show (v083616 τ).map e.v.σ = v083616 τ from Matrix.ext fun i j => map_ratCast e.v.σ (τ i j)])
  refine ⟨ν, u, f, a.trans (congrArg _ (congrArg diagonal (funext fun j => ?_)))⟩
  rw [show v = (fun k => Units.map (w665339 e.toLoc) (u k)) * fun k => Units.mk0 _ (v918797 e.toLoc) ^ (-ν) k from
    funext fun k => Units.ext (by simpa using g k), v011509.w256484, v011509.w232163, w224853]
  simp
variable (g : v593690 e τ ν u)
include g
theorem int (N : ℕ) : (∀ i j, (p : ℂ) ^ N * τ i j ∈ e.w.V) ↔ ∀ j, e.H₀.wt j ⬝ᵥ ν ≤ N := by
  have c := s.w536605 (w309189 e.toLoc)
  have k := congrArg ((p : ℂ) ^ N • ·) g.2
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul] at k
  have v : ∀ j, ((p : ℂ) ^ N • fun j => w665339 e.toLoc (v157470 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) j ∈ e.w.V ↔ e.H₀.wt j ⬝ᵥ ν ≤ N :=
    fun j => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← zpow_natCast, ← zpow_add₀ (v918797 e.toLoc), (w161593 _ _ _).2, ← sub_eq_add_neg, sub_nonneg]
  simp only [← v]
  generalize ((p : ℂ) ^ N • fun j => w665339 e.toLoc (v157470 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) = d at k
  refine ⟨fun a j => ?_, fun a => show ∀ i j, ((p : ℂ) ^ N • v083616 τ) i j ∈ e.w.V from ?_⟩
  · rw [← diagonal_apply_eq d, ← one_mul (diagonal d), ← s.d.w384715, mul_assoc, ← k]
    exact w138027 c.2 (w138027 (M := (p : ℂ) ^ N • v083616 τ) a c.1) j j
  · rw [← mul_one (_ • _), ← s.d.r, ← mul_assoc, k]
    exact w138027 (w138027 c.1 fun i j => by rw [diagonal_apply]; split_ifs; exacts [a i, zero_mem _]) c.2
theorem v308409 {d} (k : w940399 D D d τ) : v593690 e τ⁻¹ (-ν) u⁻¹ := by
  refine ⟨fun j => congrArg (fun x : e.Wˣ => x⁻¹.1) (Units.ext (g.1 j) : Units.map (e.w836620 : e.W →* e.W) (u j) = u j), ?_⟩
  rw [← one_mul (_ * diagonal _), ← w625542 k, mul_assoc, ← mul_assoc (v083616 τ), g.2, mul_assoc, diagonal_mul_diagonal]
  refine congrArg _ ((mul_one _).symm.trans (congrArg _ (diagonal_one.symm.trans (congrArg _ (funext fun j => ?_)))))
  rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, ← v011509.w256484, mul_inv_cancel, ← zpow_add₀ (v918797 e.toLoc)]
  simp [v157470]
theorem w236842 {N : ℕ} (k : w940399 D D (p ^ N) τ) (j) : |e.H₀.wt j ⬝ᵥ ν| ≤ N := by
  have a := (s.int g N).1 fun i j => by
    obtain ⟨A, f⟩ := (w991203.1 k).2.2.2.2.1
    rw [show (p : ℂ) ^ N * τ i j = A i j by exact_mod_cast (congrFun₂ f i j).symm]
    exact intCast_mem _ _
  obtain ⟨i, f⟩ := v011509.w224517 s.d.σ j
  exact abs_le'.2 ⟨a j, v011509.w964868 f ν ▸ a i⟩
theorem v475459 {N j : ℕ} (k : w940399 D D (p ^ j) τ) (b : ∀ j, |e.H₀.wt j ⬝ᵥ ν| ≤ N) : w940399 D D (p ^ N) τ :=
  let ⟨_, a1, a2, a3, w560602, w531508⟩ := w991203.1 k
  w991203.2 ⟨pow_pos e.v.hp.1.pos _, a1, a2, a3, w912447.1 fun i j => w309456 e.toLoc N (w912447.2 w560602 i j) ((s.int g N).2 (fun j => (abs_le'.1 (b j)).1) i j),
    w912447.1 fun i j => w309456 e.toLoc N (w912447.2 w531508 i j) ((s.int (s.v308409 g k) N).2 (fun j => dotProduct_neg _ ν ▸ (abs_le'.1 (b j)).2) i j)⟩
variable (t : w933418.v261831 e.w e.𝔱 3 h τ) (m : h ∈ v015092 e.𝔱)
include t m
theorem val {j} {k : ℤ} (a : v599770 e.H₀ j (e.P₀⁻¹ *ᵥ h) = k) : e.H₀.wt j ⬝ᵥ ν = -k := by
  have := t.2.2.2 (e.P₀ *ᵥ w779527 j) k _ (fun z => w243598 (by rw [← s.d.v836415 (w779527 _), z, mulVec_zero]))
    (by rw [← s.d.w830936 h, ← w532108, ← s.d.v858588, w440546 (s.d.w032096 m), mulVec_smul, a]) (by rw [mulVec_mulVec, g.2, ← mulVec_mulVec, v011509.w665387, mulVec_smul])
  rw [(w161593 _ _ _).1] at this
  exact neg_eq_iff_eq_neg.1 (zpow_right_injective₀ ((e.w.V.valuation.pos_iff).2 (v918797 e.toLoc)) e.w.lt.ne this)
theorem v187697 (z : ∀ x, (∀ y ∈ D.X, D.w046811 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) : w846758 e.w D τ := fun x a => by
  have c := s.w536605 (w309189 e.toLoc)
  have k : ∀ x, (∀ i, (e.P₀ *ᵥ x) i ∈ e.w.V) ↔ ∀ i, x i ∈ e.w.V := fun x => ⟨fun b => s.d.v836415 x ▸ w873338 c.2 b, w873338 c.1⟩
  have o := congrArg (e.P₀⁻¹ *ᵥ ·) (z x a)
  simp only [← w532108, s.d.v858588.v308409 s.d.r _ _, mulVec_zero] at o
  rw [← s.d.w830936 x, mulVec_mulVec _ (v083616 τ), g.2, ← mulVec_mulVec _ e.P₀, k, k]
  refine forall_congr' fun j => ?_
  rw [mulVec_diagonal]
  rcases mul_eq_zero.1 ((w002704 (s.d.w032096 m) _ j).symm.trans (congrFun o j)) with b | b
  · rw [s.val g t m (k := 0) (b.trans Int.cast_zero.symm), neg_neg, zpow_zero, mul_one]
    exact ⟨mul_mem (w309189 _ _), fun f => by
      have := mul_mem (w309189 _ (v157470 u (e.H₀.wt j))⁻¹.1) f
      rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at this⟩
  · rw [b, mul_zero]
end v568754
theorem w519957 {n N} {L : w148367 n} (k : (w825663 L ℂ).det ≠ 0) {Q : Matrix (Fin N) (Fin n) ℂ} {S S' : Matrix (Fin n) (Fin N) ℂ} (a : Q * S = 1)
    (a' : Q * S' = 1) (c : w688233 L (S * Q)) (c' : w688233 L (S' * Q)) : S = S' := by
  have := w688233.v665726 k (fun y => (c y).sub_left (c' y)) (by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, a, a', Matrix.one_mul, sub_self])
  rw [← Matrix.mul_one S, ← a', ← Matrix.mul_assoc, sub_eq_zero.1 this, Matrix.mul_assoc, a', Matrix.mul_one]
theorem w663732 {a b : Type} : Function.Injective (w364621 e (a := a) (b := b)) := Matrix.map_injective (w316243 e.toLoc)
theorem v568754.v665522 (s : v568754 e) {E V} (f : w196953 e.tow681938 D.y₀ E) (q : w125289 e.H e.H₀ (E * e.P₀)) (w : w847231 e.H e.H₀ (E * e.P₀) V) :
    (w940399 D D p e.δ ∧ w846758 e.w D e.δ) ∧ ∃ ν u, v593690 e e.δ ν u ∧ V *ᵥ ν = e.μ := by
  have t := e.w883369.w698839
  obtain ⟨j, k⟩ := t.1
  obtain ⟨ν, u, g⟩ := s.v201174 k t.2.1
  have m := s.d.w253539 I
  refine ⟨⟨(congrArg (w940399 D D · e.δ) (pow_one p)).mp (s.v475459 g k fun j => ?_), s.v187697 g t m fun x a => ?_⟩, ν, u, g, w719078 e.hH.1 fun i => ?_⟩
  · obtain ⟨z, a, b⟩ := LT.w648953 D.mem (x := e.P₀ *ᵥ w779527 j) (fun z => w243598 (by rw [← s.d.v836415 (w779527 _), z, mulVec_zero])) (by
      rw [← s.d.w830936 (v337716 _), ← w532108, ← s.d.v858588, w440546 (s.d.w032096 (M.w318149 e.w641148.1.2.2)), mulVec_smul])
    rwa [s.val g t m (k := -z) (by rw [mulVec_smul, map_smul, b, smul_eq_mul, ← mul_assoc]; simp), neg_neg]
  · rw [w758509, smul_mulVec]
    exact (congrArg _ (a _ e.w641148.1.1)).trans (smul_zero _)
  · obtain ⟨j, a⟩ := q.row i
    rw [← w.v580090 a, s.val g t m (k := -(e.H.wt i ⬝ᵥ e.μ)) (by
      rw [q.w536605 (s.d.w032096 m) a, ← mulVec_mulVec, s.d.w830936, Int.cast_neg, ← (f.co (s.d.w092300 q (s.d.w253539 _))).2, neg_smul, mulVec_neg, map_neg, neg_neg]), neg_neg]

theorem w368920 (w : w460388) (k : w586316) (ap : w394847) : w252930 := fun D C g w996693 => by
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (w125289 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (w125289 g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.v584265 a'.1 hb a.2 a'.2
  have w780697 : ∀ (t : Fin g.l → _) Q (σ : w509195), (w125289 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → w125289 g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, h₁⟩ := w145165 k _ u1 w780697
  obtain ⟨c₂, h₂⟩ := w145165 k (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (w125289 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ w688233 g.H₀.L (S * Q))
    (fun t S S' ⟨Q, a, c, d⟩ ⟨Q', a', c', d'⟩ => by obtain rfl := u1 t Q Q' a a'; exact w519957 (w451517 a.1.σ₀) c c' d d')
    fun t S σ ⟨Q, a, c, d⟩ => ⟨_, w780697 t Q σ a, by rw [← Matrix.map_mul, c, Matrix.map_one _ (map_zero _) (map_one _)],
      by rw [← Matrix.map_mul]; exact d.map σ⟩
  obtain ⟨c₃, -, h₃⟩ := ap D C g w996693
  refine ⟨c₁ + c₂ + c₃ + 1, by omega, fun p _ e u l => ?_⟩
  have s : v568754 e := ⟨w, w551679 D C e.tow837581, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.w883369.w602365
  obtain ⟨a, ha, x, E, on⟩ := e.w369873.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.w086941 w336384 ((w826993 (s := e.tow681938)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.v762676
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : w364621 e (Q * P') = g * E := by rw [w014189, p2, show w364621 e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (w780697 t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := v011509.w086024 (w507285 e.hH.1).1.tow161820 g1
  have hE : E = g' * w364621 e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 w780697
  generalize Q * P' = F at *
  obtain ⟨V, w454046⟩ := q.w454046
  obtain ⟨dl, ν', u', w102650, mu⟩ := s.v665522 f q w454046
  refine ⟨⟨w826993.2 f, w663732 ?_, fun a m => s.d.w092300 q (M.w318149 (w663332 m))⟩, ⟨P * S, w663732 ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν w236842 => ?_⟩
  · rw [Matrix.map_mul, s.v458770.1] at sF
    rw [← Matrix.mul_one (w364621 e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => w411702 _ _
  · rw [w014189, w014189, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (w665339 e.toLoc)) (map_one (w665339 e.toLoc))).symm
  · have c := cd.w391106 s.d.v858588 s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [w014189, w014189, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (w665339 e.toLoc) * w364621 e F)
    generalize e.P₀ * S.map (w665339 e.toLoc) = T at *
    have k : ∀ d β, w940399 D D d β → T * w364621 e F * v083616 β * (T * w364621 e F) = T * w364621 e F * v083616 β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (w416793 hk ((f.ker ((T * w364621 e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have w456038 := k _ _ (w089934 one_pos)
    have w475049 := k _ _ hk
    have w303567 := k _ _ (w991288 hk)
    rw [w501138, mul_one] at w456038
    generalize T * w364621 e F = π at *
    have := w688233.v665726 (w084195 D.mem) (fun y => (c.w391106 (w018430 hk) (w233892 hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) v083616 α * π * w625542 hk * π * v083616 α⁻¹ + v083616 α * w456038 * v083616 α⁻¹ - v083616 α * w303567 - w475049 * v083616 α⁻¹ - π * w233892 hk + w456038)
    change v083616 α * π = π * v083616 α
    linear_combination (norm := noncomm_ring) this * v083616 α - v083616 α * π * w625542 hk
  · obtain ⟨g₂, w066881, rfl⟩ := e.w369873.w857745 _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem w066881 g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.v201174 hk t.2.1
    have w236842 : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; w454046.v580090 a ν ▸ s.w236842 dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin w454046 s.d.un w102650 mu w236842
    exact ⟨s.v187697 dg t (M.w156161 ▸ m) z, _, t', t1, w236842, t2⟩
  · obtain ⟨w366876, rfl, z, y, co, z'⟩ := q.lift w454046 ν
    have m := (s.d.w133764 _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.w883369.w617739 _ (M.w156161 ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.w830936 x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← w532108, s.d.v858588.v308409 s.d.r _ _, s.d.v836415, w002704 (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.v201174 hk t.2.1
    obtain rfl : ν = w366876 := w719078 s.d.σ fun j => (s.val dg t m (by rw [s.d.v836415, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin w454046 s.d.un w102650 mu w236842
    refine ⟨τ, t', t1, ⟨_, t, s.v475459 dg hk fun j => ?_, M.w156161 ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (w364621 e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => w454046.v580090 a ν ▸ w236842 i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.w830936 x, ← w532108, ← s.d.v858588, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.w830936, (f.ker x).2 a]), neg_zero, mulVec_zero]

end w581521.w556393.w786757
