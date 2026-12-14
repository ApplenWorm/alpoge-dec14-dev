import P.M79175

set_option autoImplicit false
noncomputable section
namespace w581521.w323815.N
open Matrix w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.w380013.A w581521.w380013.w990750
open w933418 (v921748 w289150 w940399 v159054 v083616 w277309 Over w694117 v209447)
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : v568754 C p} {d : ℕ} {a b : w289150 e.v C e.s 3} {α β : w427199 D.n ℚ}
  {x ψ : a.R →+* e.v.V} {k : w427199 e.s.N e.v.V} {y y' : w295602 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)}
  {f : Fin (C.r 3) → a.R} {B : Type} [CommRing B] {ι : a.R →+* B} {w662836 : (B →+* e.v.V) → w295602 D.n ℝ → w427199 D.n ℚ → Prop}
  {g : Fin (C.r 3) → B} {κ ε : ℕ} {x' : B →+* e.v.V}

variable (e) in
def w624951 : Set (w427199 D.n ℚ) := {β | ∃ γ ∈ D.w499190 3, ∃ γ' ∈ D.w499190 3, β = w277309 γ'.1 * (e.δ * w277309 γ.1)}
variable (a x y k β) in
def w915899 : Prop := β ∈ w572068.v549765 D p 3 e.δ ∧ ∃ E E', a.w662836 x y E ∧ a.w662836 (e.σ'.comp x) (v159054 β y) E' ∧
  (p : ℂ) • (E' * v083616 β) = w321856 e (k.map e.σ' * e.G₀ * k⁻¹) * E
variable (e y) in
def w383021 : Prop := ∃ γ ∈ D.w499190 3, ∀ β ∈ w572068.v549765 D p 3 e.δ, w572068.w612089 e.v C y (v159054 β y) → ∃ γ' ∈ D.w499190 3, β = w277309 γ'.1 * (e.δ * w277309 γ.1)
variable (e) in
structure w704127 : Prop where
  ext : ∃ h : w568236.w745613, w236842 h e.tow681938 < p
  sec : w568236.w283504
  w509494 : w691218
  w978243 : w804930
  w059429 : ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → w940399 D D d α → w930534 a x α k → ∃ α' β, w940399 D D d α' ∧ β * α = α' * e.δ ∧ w934137 D β ∧
    w915899 a β x k (v159054 α e.c)
  w502884 : IsRegular e.G₀.det ∧ ∃ g, e.G₀ = w237790 p e.H e.μ _ * g
  one : ∀ a ∈ e.𝒜 3, ∀ i f, v209447 a i f → ∃ r, ¬ (p : a.R) ∣ r ∧ ∀ x y E, a.w662836 x y E → IsUnit (x r) → w383021 e y
  hh : w624951 e ⊆ w572068.v549765 D p 3 e.δ
theorem w010263 (h : y ∈ D.X) : ∃ l, C.θ 3 y l ≠ 0 := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.1 y h)
theorem v477196 (w255345 : w933418.w129986 a ι w662836 g κ ε i (w624951 e)) (o : w662836 x' y β) : ∃ s : ℂ, ∀ l, C.θ 3 (v159054 β y) l = s * x' (g l) :=
  ⟨_ / p ^ ε, fun l => by
    rw [div_mul_eq_mul_div, mul_comm, w255345.2.2.2.2.2.2.1 x' y β o l, mul_div_cancel_left₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)⟩
variable (co : v209447 a i f)
include co
theorem w986271 (m : a ∈ e.𝒜 3) (X : y ∈ D.X) {s : ℂ} (h : ∀ l, C.θ 3 y l = s * ψ (f l)) : ∃ E, a.w662836 ψ y E := by
  obtain ⟨z, F, o⟩ := e.F.all a m ψ
  obtain ⟨⟨X', n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨l, u⟩ := w010263 (C := C) X
  obtain ⟨γ, c, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep z X' y X).1 ⟨s / C.θ 3 z i,
    div_ne_zero (left_ne_zero_of_mul (h l ▸ u)) n, funext fun j => by rw [h, t, Pi.smul_apply, smul_eq_mul]; ring⟩
  exact ⟨_, w815735 c o⟩
theorem w071134 (o : a.w662836 x y E) (X : y' ∈ D.X) (n : C.θ 3 y' i ≠ 0) (h : ∀ j, ∃ F : e.v.V, C.θ 3 y' j / C.θ 3 y' i = F ∧
    ¬ IsUnit (F - x (f j ^ p))) : w572068.w612089 e.v C y y' := by
  obtain ⟨c, t⟩ := co _ _ _ o
  choose F u w using h
  have z : ∀ j, e.v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1 := fun j => by
    simpa [u, t] using v885041.1 (w j)
  exact ⟨i, c, ⟨X, n, fun j => u j ▸ (F j).2, c.2.2.2.imp fun T s => ⟨s.1, fun j q => by
    have := congrArg (· ^ p) (s.2 j q)
    simp only [← map_pow, one_pow] at this
    exact (Valuation.map_eq_of_sub_lt _ (this ▸ z j)).trans this⟩⟩, z⟩
variable (w255345 : w933418.w129986 a ι w662836 g κ ε i (w624951 e))
include w255345
theorem v343061 (o : w662836 x' y β) (o' : a.w662836 ψ (v159054 β y) E') : x' (g i) ≠ 0 ∧ ∀ l, x' (g l) = x' (g i) * ψ (f l) := by
  obtain ⟨s, h⟩ := v477196 w255345 o
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o'
  rw [h] at n
  have := right_ne_zero_of_mul n
  refine ⟨fun z => this (congrArg _ z), fun l => Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, t, h, h, mul_div_mul_left _ _ (left_ne_zero_of_mul n), mul_div_cancel₀ _ this]
omit co in
theorem w886545 (o : a.w662836 (x'.comp ι) y E) : ∃ β ∈ w624951 e, w662836 x' y β ∧ ∀ γ ∈ D.w499190 3, w662836 x' y (w430843 γ * β) :=
  (w255345.2.2.2.2.2.1 x' y E o).imp fun β h => ⟨h.1, (h.2 β).2 ⟨1, one_mem _, ((congrArg (· * β) w658983).trans (one_mul β)).symm⟩,
    fun γ c => (h.2 _).2 ⟨γ, c, rfl⟩⟩
theorem v424036 (t : w704127 e) (u : w383021 e y) (c : w915899 a β x k y) :
    β ∈ w624951 e ∧ ∀ x', RingHom.comp x' ι = x → (w568236.w997872 ι g i (f · ^ p) x' ↔ w662836 x' y β) := by
  obtain ⟨γ, v, u⟩ := u
  obtain ⟨h, E, E', o, o', -⟩ := c
  obtain ⟨⟨X, n, -⟩, s⟩ := co _ _ _ o'
  have z : ∀ j, ¬ IsUnit (e.σ'.comp x (f j) - x (f j ^ p)) := fun j => v885041.2 (by simpa [e.w007366.2] using e.w007366.1 _ (x (f j)).2)
  obtain ⟨γ₁, v₁, rfl⟩ := u β h (w071134 co o X n fun j => ⟨_, (s j).symm, z j⟩)
  refine ⟨⟨γ, v, γ₁, v₁, rfl⟩, ?_⟩
  rintro x' rfl
  refine ⟨fun w => ?_, fun w => (v343061 co w255345 w o').imp_right fun q j => ⟨_, q j, z j⟩⟩
  obtain ⟨β, h₂, o₂, q⟩ := w886545 w255345 o
  obtain ⟨s, r⟩ := v477196 w255345 o₂
  have X₂ := (t.hh h₂).1.2.1.2 y (w238020 o).choose_spec.1
  obtain ⟨l, n₂⟩ := w010263 (C := C) X₂
  have n₃ : C.θ 3 (v159054 β y) i ≠ 0 := r i ▸ mul_ne_zero (left_ne_zero_of_mul ((r l ▸ n₂ :) : s * _ ≠ 0)) fun z => w.1 (Subtype.ext z)
  obtain ⟨γ₂, v₂, rfl⟩ := u β (t.hh h₂) (w071134 co o X₂ n₃ fun j => (w.2 j).imp fun F c => ⟨by
    rw [div_eq_iff n₃, r, r, c.1, MulMemClass.coe_mul]; ring, c.2⟩)
  have := q _ (mul_mem v₁ (inv_mem v₂))
  rwa [← mul_assoc, ← show w430843 _ = _ * w277309 _ from w697218 _ γ₂, inv_mul_cancel_right] at this
omit co w255345

theorem v784864 {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [CharZero S] {η : R →+* S} (j : Function.Injective η)
    {ψ : a.R →+* S} {r} (h : w933418.w131891 a f r) (q : ∀ z ∈ Set.range f ∪ {c | ∀ i, a.d i c = 0}, w568236.w851393 η (ψ z)) : w568236.w851393 η (ψ r) := by
  letI := η.toAlgebra
  let F := FractionRing S
  have i := IsFractionRing.injective S F
  have l : Subring.closure ((algebraMap S F).comp ψ '' (Set.range f ∪ {c | ∀ i, a.d i c = 0})) ≤
      (Subalgebra.algebraicClosure R F).toSubring := Subring.closure_le.2 (by
    rintro _ ⟨z, u, rfl⟩
    exact IsAlgebraic.algebraMap (q z u))
  obtain ⟨P, n, w⟩ := h F ((algebraMap S F).comp ψ)
  have u : IsAlgebraic (Subalgebra.algebraicClosure R F) (algebraMap S F (ψ r)) := ⟨P.map (Subring.inclusion l),
    (Polynomial.map_ne_zero_iff (Subring.inclusion_injective l)).2 n, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact w⟩
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 (i.comp j)
  exact (isAlgebraic_algebraMap_iff i).1 (u.restrictScalars R)
theorem w220534 (m : a ∈ e.𝒜 3) {S : Type} [CommRing S] (c : w590302 p S) {ξ w005195 : a.R →+* S} (h : v974137 (.span {(p : S)}) ξ w005195) {z}
    (u : ∀ i, a.d i z = 0) : w005195 z = ξ z := by
  obtain ⟨v, -, rfl, -⟩ := (w254398 (φ := .id _) (G := 0) m).w415429 Fact.out (v592540 (e := e) c) h
  exact (w568236.w915899.w668024 _ _ ξ v (s := ∅) u).trans (add_zero _)
theorem w756253 {z : w427199 e.s.N e.v.V} (h : L.w954675 e.H.L z) (n : z.det ≠ 0) : z.det * z.det = 1 := by
  have n' : (w321856 e z).det ≠ 0 := (e.v.V.subtype.map_det z) ▸ fun q => n (Subtype.ext q)
  have := congrArg det (L.w954675.w825663 (g := w321856 e z) (fun v => by
    simpa using w030529 e.v.V.subtype (c := 1) (fun x => (one_smul _ _).trans (h x)) v) (mul_nonsing_inv _ n'.isUnit))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, ← e.v.V.subtype.map_det, ← map_mul] at this
  exact Subtype.ext ((((e.K.w113447 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).map e.v.V.subtype).k.mul_eq_right).1 this)

variable (a ι w662836 g i f) in
def w686899 (b : w289150 e.v C e.s 3) (η : a.R →+* b.R) (φ : b.R →+* b.R) (G : w427199 e.s.N b.R) : Prop := ∃ (s : B →+* b.R) (ε n : ℕ)
  (u : Fin n → B) (w : Fin n → w427199 e.s.N a.R), s.comp ι = η ∧ (∀ l, s (g l) = s (g i) * φ (η (f l))) ∧
  (∃ v ∈ η.range ⊔ .closure (.range fun l => φ (η (f l))), IsRegular v ∧
    ∀ z, v * s z ∈ η.range ⊔ .closure (.range fun l => φ (η (f l)))) ∧
  (p : b.R) • ∑ k, s (u k) • (w k).map (φ.comp η) = (p : b.R) ^ ε • G ∧ ∀ x' ψ y β E E', w662836 x' y β → a.w662836 (x'.comp ι) y E →
    a.w662836 ψ (v159054 β y) E' → ((p : ℂ) ^ ε) • (E' * v083616 β) = w321856 e (∑ k, x' (u k) • (w k).map ψ) * E
theorem w866626 (t : w704127 e) (m : a ∈ e.𝒜 3) (co : v209447 a i f) (w255345 : w933418.w129986 a ι w662836 g κ ε i (w624951 e)) (cg : w933418.w803681 a a ι w662836 g i f) :
    ∃ b ∈ e.𝒜 3, ∃ h η φ G, ¬ (p : a.R) ∣ h ∧ w933418.w859874 a b h η ∧ w686899 a i f ι w662836 g b η φ G ∧ (v157470 b φ G).v364617 p e.H e.μ ⊤ ∧ w925180 e.H e.μ G ∧
      (∀ x k, v522024 b x k → x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) ∧
      (∀ i, w568236.w851393 η (φ (b.t i))) ∧ ∀ i j, w568236.w851393 η (G i j) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, w962180, u1⟩ := t.one a m i f co
  obtain ⟨h₀, e1, e2⟩ := e.F.eta 3 a m i f co
  obtain ⟨J, w771071⟩ := t.w978243 p _ _ _ _ hp (w510753 m) a.dt _ f h₀ e1 e2
  have key : ∀ x k, v522024 a x k → IsUnit (x r) → ∃ y β, w915899 a β x k y ∧ β ∈ w624951 e ∧
      ∀ x', RingHom.comp x' ι = x → (w568236.w997872 ι g i (f · ^ p) x' ↔ w662836 x' y β) := fun x k ⟨d, α, c, u, o⟩ n =>
    let ⟨_, β, _, _, _, w⟩ := t.w059429 a m x d α k c u o; ⟨_, β, w, v424036 co w255345 t (u1 _ _ _ o.choose_spec.1 n) w⟩
  obtain ⟨h, w902915, sc⟩ := t.sec p _ _ _ ι g i (f · ^ p) e.v.V _ hp v180813 (w844389 m) e.v.lt w255345.1 w255345.2.1 w255345.2.2.1 (fun x' => by
    obtain ⟨y, E, o⟩ := e.F.all a m (x'.comp ι)
    obtain ⟨β, h, o₂, -⟩ := w886545 w255345 o
    obtain ⟨s, q⟩ := v477196 w255345 o₂
    exact (w010263 (C := C) ((t.hh h).1.2.1.2 y (w238020 o).choose_spec.1)).imp fun l n z => n ((q l).trans (by rw [z]; exact mul_zero s)))
    ((den m).v807956 (w844389 m) w962180) fun x ⟨⟨k, o⟩, n⟩ => by
      obtain ⟨y, β, ⟨-, E, -, w, -⟩, c, q⟩ := key x k o n
      exact (existsUnique_congr fun x' => and_congr_right (q x')).2 (w255345.2.2.2.2.1 x y E w β c)
  have w123713 := fun d => ((w844389 m).dvd_or_dvd d).elim w902915 fun d => ((w844389 m).dvd_or_dvd d).elim w771071 w962180
  obtain ⟨b, m', η, lc⟩ := e.F.loc 3 a m _ w123713
  have un := lc.2.1
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at un
  have w807418 : ∀ x k, v522024 b x k → v522024 a (x.comp η) k := fun x k ⟨d, α, c, u, E, o, q⟩ => ⟨d, α, c, u, E, w118672 m' lc.1.2 o, q⟩
  obtain ⟨s, F, s1, s2, w624511, w886459⟩ := sc _ η v180813 un.1 fun z n => (den m' z n).imp fun x u => ⟨⟨u.1.imp (w807418 x), un.2.2.map x⟩, u.2⟩
  have := b.w619158
  have w584435 := Ideal.mem_span_singleton_self (p : b.R)
  obtain ⟨w368920, w145165⟩ := t.w509494 p _ _ _ _ hp (w510753 m') b.dt (fun j => η (f (J j))) (by
    convert un.2.1 using 1
    rw [RingHom.map_det]
    exact congrArg det (Matrix.ext fun i j => ((w254398 (φ := .id _) (G := 0) m).v113546 w584435 (b.d i) _).trans (by
      simp [v157470, fun j => (lc.1.1 j).1, b.dt])))
  obtain ⟨φ₁, l₁⟩ := w491813 m'
  obtain ⟨φ, ⟨f1, f2⟩, -⟩ := w368920 _ _ b.w619158 w584435 φ₁ (fun j => F (J j)) fun j => by
    have := sub_mem (Ideal.mem_span_singleton.2 (s2 (J j)).2) (l₁ (η (f (J j))))
    rwa [map_pow, sub_sub_sub_cancel_right] at this
  have l : Lift p φ := fun z => sub_add_sub_cancel (φ z) (φ₁ z) _ ▸ add_mem (f1 z) (l₁ z)
  have pt : ∀ x k, v522024 b x k → (x.comp φ = e.σ'.comp x ∧ ∀ l, x (F l) = e.σ' (x (η (f l)))) ∧ x (s (g i)) ≠ 0 ∧
      ∃ y β, w915899 a β (x.comp η) k y ∧ w662836 (x.comp s) y β := fun x k o => by
    obtain ⟨y, β, c, -, q⟩ := key _ k (w807418 x k o) (un.2.2.map x)
    have w := (q (x.comp s) (congrArg x.comp s1)).1 (w624511 x ⟨⟨k, w807418 x k o⟩, un.2.2.map x⟩)
    obtain ⟨n, z⟩ := v343061 co w255345 w c.2.choose_spec.choose_spec.2.1
    have z' : ∀ l, x (F l) = e.σ' (x (η (f l))) := fun l => mul_left_cancel₀ n
      (((congrArg x (s2 l).1).trans (map_mul x _ _)).symm.trans (z l))
    exact ⟨⟨w145165 _ _ _ e.pad.2.toIsHausdorff (w305471 l (w233179 _)) fun j => (congrArg x (f2 j)).trans (z' _), z'⟩, n, y, β, c, w⟩
  obtain rfl : F = fun l => φ (η (f l)) := funext fun j => (den m').eq e.pad.1 w951349 v180813 fun x ⟨k, o⟩ =>
    ((pt x k o).1.2 j).trans (DFunLike.congr_fun (pt x k o).1.1 _).symm
  obtain ⟨ε', n, u, w, al, c1, c2⟩ := cg
  obtain ⟨w915672, w905775, w383179⟩ := c2 _ s (φ.comp η) b.w589363 inferInstance (fun l => (s2 l).1) _ rfl
  set c := ∑ k, s (u k) • (w k).map (φ.comp η) with hc
  obtain ⟨w365639, g₀, q₀⟩ := t.w502884
  have w113447 := e.K.w113447 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)
  have v1 : ∀ x k, v522024 b x k → ((p : b.R) • c).map x = (p : e.v.V) ^ ε' • (k.map e.σ' * e.G₀ * k⁻¹) := fun x k o => by
    obtain ⟨⟨q, -⟩, -, y, β, ⟨-, E, E', o₁, o₂, z⟩, v⟩ := pt x k o
    have := c1 _ _ y β E E' v ((show (x.comp s).comp ι = x.comp η from congrArg x.comp s1).symm ▸ o₁) o₂
    rw [← RingHom.comp_assoc, ← q] at this
    have := (smul_comm _ _ _).trans (congrArg ((p : ℂ) • ·) this)
    simp only [z, ← Matrix.smul_mul] at this
    ext i j
    simpa [c, Matrix.sum_apply] using (congrFun₂ (w458016 o₁ this) i j).symm
  have : ∀ i j, (p : b.R) ^ (ε' + (1 - e.H.wt i ⬝ᵥ e.μ).toNat) ∣ ((p : b.R) • c) i j := fun i j =>
    (den m').v375454 e.pad.1 w951349 _ fun x ⟨k, o⟩ => by
      have := congrFun₂ (v1 x k o) i j
      rw [q₀, ← mul_assoc, w113447.w169585 (w384863 (o.v905798 m').2 _), mul_assoc, mul_assoc, Matrix.smul_apply, w237790, diagonal_mul, smul_eq_mul,
        ← mul_assoc, ← pow_add] at this
      exact ⟨_, this⟩
  choose z hz using this
  have v2 : (p : b.R) • c = (p : b.R) ^ ε' • (w237790 p e.H e.μ _ * of z) := Matrix.ext fun i j => (hz i j).trans (by
    rw [Matrix.smul_apply, w237790, diagonal_mul, smul_eq_mul, pow_add, mul_assoc]; rfl)
  set G := w237790 p e.H e.μ _ * of z with hG
  have w460362 := b.w589363.pow ε'
  have v3 : ∀ x k, v522024 b x k → G.map x * k = k.map e.σ' * e.G₀ := fun x k o => by
    rw [w766342 (e.pad.1.pow ε') (Eq.trans (Matrix.ext fun i j => by simp : _ • G.map x = _) (v2 ▸ v1 x k o)),
      nonsing_inv_mul_cancel_right _ _ (w433939 (o.v905798 m').1)]
  have w652651 : L.w954675 e.H.L (of z) := w457416 (w990750.w569586 e.tow681938) b.w589363 fun y => w766342 w460362 (w766342 w460362 (by
    have : (p : b.R) ^ ε' • (p : b.R) • ((p : b.R) • c * ad e.H.L _ y) = ad e.H.L _ (((p : b.R) • c) *ᵥ y) * (p : b.R) • c := by
      rw [smul_mulVec, L.w758509, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, e.hH.2.1, ← w905775 y, smul_comm,
        smul_comm _ (p : b.R) (c * _)]
    rwa [v2, smul_mulVec, L.w758509, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_comm (p : b.R)] at this))
  have w398810 : ∀ (d : w927134 b.R) (j : ℕ) (M : w427199 e.s.N b.R), ((p : b.R) ^ j • M).map d = (p : b.R) ^ j • M.map d := fun d j M =>
    Matrix.ext fun _ _ => by simp
  obtain ⟨-, w293545, -, -, -, w424676⟩ := e.w225675 p _ _ _ hp (w510753 m)
  have w842588 := (w424676 _ η _ ⟨v180813, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have w377185 := (e.w225675 p _ _ _ hp (w510753 m')).2.1
  obtain ⟨x₁, ⟨k₁, o₁⟩, -⟩ := den m' 1 (w844389 m').not_dvd_one
  have := (e.v.V.subtype.comp x₁).charZero
  letI := η.toAlgebra
  have a1 : ∀ z, IsAlgebraic a.R (s z) := fun z => IsIntegral.isAlgebraic (s1 ▸ (w255345.1.to_isIntegral z).map s : η.IsIntegralElem _)
  obtain ⟨φ₀, l₀⟩ := w491813 m
  have a2 := fun r h => v784864 (ψ := φ.comp η) (r := r) w842588 h (by
    rintro _ (⟨j, rfl⟩ | u)
    · exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (ne_zero_of_map (pt _ _ o₁).2.1)) (a1 (g i))
        ((s2 j).1 ▸ a1 (g j))
    · exact w220534 m v180813 (w939979 (x := η) l₀ l) u ▸ isAlgebraic_algebraMap _)
  refine ⟨b, m', _, η, φ, G, w123713, lc, ⟨s, ε', n, u, w, s1, fun l => (s2 l).1, w886459, v2, c1⟩, w461420 m' l ⟨of z, ⟨⟨(isUnit_iff_isUnit_det _).2
    (.of_mul_eq_one (of z).det ((den m').eq e.pad.1 w951349 v180813 fun x ⟨k, o⟩ => ?_)), w652651⟩, fun _ _ _ => trivial⟩, rfl⟩ fun j => w766342 w460362 ?_,
    fun i j q => w460362.left ((congrFun₂ v2 i j).symm.trans (by simp [w142278.1 w915672 i j q])), fun x k o => ⟨(pt x k o).1.1, v3 x k o⟩,
    fun j => (lc.1.1 j).1 ▸ a2 _ (al.2 j), fun i j => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero w460362.ne_zero)
      ((isAlgebraic_nat p).pow ε') ?_⟩
  · rw [map_mul, map_one, RingHom.map_det]
    refine w756253 (fun v => by simpa using w030529 x (c := 1) (fun x => (one_smul _ _).trans (w652651 x)) v) fun q => ?_
    have := congrArg det (v3 x k o)
    rw [hG, Matrix.map_mul, det_mul, det_mul, det_mul, show det ((of z).map x) = 0 from q, mul_zero, zero_mul] at this
    exact ((w433939 (w179757 (o.v905798 m').1 e.σ')).isRegular.mul w365639).ne_zero this.symm
  · have := congrArg ((p : b.R) ^ 1 • ·) (w383179 (b.d j))
    simp only [smul_add, ← w398810, ← smul_mul_assoc _ c, ← mul_smul_comm _ _ c, show ∀ z, s (ι z) = η z from DFunLike.congr_fun s1,
      RingHom.comp_apply, fun j => (lc.1.1 j).1, fun j => (lc.1.1 j).2, ← e.hH.2.1] at this
    rw [pow_one, v2, w398810, smul_mul_assoc, mul_smul_comm, ← smul_add] at this
    exact this
  · rw [show _ * G i j = p * c i j from (congrFun₂ v2 i j).symm, hc, Matrix.sum_apply]
    exact (isAlgebraic_nat p).mul ((Subalgebra.algebraicClosure a.R b.R).sum_mem fun k _ => (a1 (u k)).mul (a2 _ (al.1 k i j)))

end w581521.w323815.N
