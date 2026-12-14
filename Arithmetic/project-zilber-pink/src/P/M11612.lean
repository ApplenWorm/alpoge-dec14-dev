import P.M06019
import P.M86032
import P.M63005
import P.M67818

set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846
open Lie (v298013)
open w692049 (w555103)
open w933418 (w940399 v159054 v083616 Over w846758)
open Ideal (mem_span_singleton)

section
variable {P : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop}
  {Q : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → Prop}
theorem w220504 (h : ∀ D C p [Fact p.Prime] (e : w579524 D C p), Top.w976102 D → 3 < p → Q e) : w632955 fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem w722487 (h : w632955 P) (k : w632955 fun e _ => ∀ c, P e c → Q e) : w632955 fun e _ => Q e := fun D C g s =>
  let ⟨c, _, h⟩ := h D C g s
  let ⟨c', _, k⟩ := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem w725154 (s : w380013.w681938) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem toE {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : w225957 P) : w632955 fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.tow681938).imp fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg w837581.tow681938 u) l⟩
theorem toP {P : ∀ (_ : ℕ) {n l : ℕ}, w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop} (h : w280016 P) :
    w225957 fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (w725154 e.tow681938)⟩

variable {p : ℕ}
theorem w788783 (w : w460388) (e : Loc p) : w371044 p e.W := by
  obtain ⟨⟨-, h, m⟩, pa, -, -, -, ac, -⟩ := w.2 p e
  have m' : IsLocalRing.maximalIdeal e.W = w584435 p e.W :=
    m.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)))
  refine ⟨e.v.hp.1, pa, m' ▸ IsLocalRing.maximalIdeal.isMaximal _, fun f w097175 d => ?_⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (f.map (IsLocalRing.residue _)) (by rw [w097175.degree_map]; exact d.ne')
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, m'] at ha
  exact ⟨a, mem_span_singleton.1 ha⟩
theorem w671525 (e : Loc p) : Function.Injective e.ι := fun _ _ h =>
  have := congrArg Subtype.val h
  Subtype.ext (Subtype.ext this)
theorem w547470 (e : Loc p) {a b : e.W} (h : e.ι a ∣ e.ι b) : a ∣ b := by
  obtain ⟨w, h⟩ := h
  have h' := congrArg Subtype.val h
  by_cases z : a.1 = 0
  · rw [show a = 0 from Subtype.ext z, map_zero, zero_mul, map_eq_zero_iff _ (w671525 e)] at h
    exact h ▸ dvd_zero a
  refine ⟨⟨b.1 / a.1, ?_⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
  change ((b.1 / a.1 : e.K) : ℂ) ∈ e.w.V
  rw [Subfield.coe_div, show (b.1 : ℂ) = a.1 * w from h', mul_div_cancel_left₀ _ fun u => z (Subtype.ext u)]
  exact w.2

section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : w798693 p W m}
theorem v750018 (h : w590302 p A) {f : A} (k : ∀ i : ℕ, (p : A) ^ i ∣ f) : f = 0 := h.2.haus f fun i => SModEq.zero.2 (by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, mem_span_singleton]; exact k i)
theorem w324479 (h : IsAdicComplete (w584435 p A) A) {a b : A} (u : IsUnit a) (k : (p : A) ∣ b - a) : IsUnit b := by
  have := u.mul (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (mem_span_singleton.2 k)) u.unit⁻¹.1)
  rwa [mul_add, mul_left_comm, u.mul_val_inv, mul_one, mul_one, sub_add_cancel] at this
theorem w113031 (h : w590302 p A) (m : (w584435 p A).IsMaximal) {a : A} (k : ¬ (p : A) ∣ a) : IsUnit a := by
  obtain ⟨b, c, u, e⟩ := m.exists_inv (mt mem_span_singleton.1 k)
  exact isUnit_of_mul_isUnit_right (w324479 h.2 isUnit_one (b := b * a) (by
    rw [← e, sub_add_cancel_left, dvd_neg]; exact mem_span_singleton.1 u))
theorem w754871 (f : A →+* B) {a : A} {i : ℕ} (h : (p : A) ^ i ∣ a) : (p : B) ^ i ∣ f a := by simpa using map_dvd f h
theorem w669836 (f : A →+* B) {a : A} (h : (p : A) ∣ a) : (p : B) ∣ f a := by simpa using map_dvd f h
theorem w054314 {f : A →+* B} (s : v795985 p f) (r : IsRegular (p : B)) (i : ℕ) : ∀ a, (p : B) ^ i ∣ f a → (p : A) ^ i ∣ a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rintro a ⟨c, h⟩
    obtain ⟨a, rfl⟩ := s a ⟨p ^ i * c, by rw [h]; ring⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at h
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (ih a ⟨c, r.1 h⟩)
theorem w992154 {f : A →+* B} (s : v795985 p f) (h : w590302 p A) (r : IsRegular (p : B)) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun a z => v750018 h fun i => w054314 s r i a (z ▸ dvd_zero _)
theorem w794719 (m : (w584435 p A).IsMaximal) (n : w584435 p B ≠ ⊤) (f : A →+* B) : v795985 p f := fun _ h => mem_span_singleton.1
  ((m.eq_of_le (Ideal.comap_ne_top f n) (w581521.w568236.v011502 f)).ge (mem_span_singleton.2 h))
theorem w377851.comp {η : R →+* S} {θ : S →+* A} : w377851 p η → w377851 p θ → w377851 p (θ.comp η) := fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a c, by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, d, RingHom.comp_assoc]⟩
theorem w748126 : w377851 p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem w733712.comp {φ ψ χ} {i : R →+* S} {k : S →+* A} (a : w733712 p φ ψ i) (b : w733712 p ψ χ k) : w733712 p φ χ (k.comp i) :=
  ⟨b.1, b.2.1, b.2.2.1, by rw [← RingHom.comp_assoc, b.2.2.2.1, RingHom.comp_assoc, a.2.2.2.1, RingHom.comp_assoc],
    a.2.2.2.2.comp b.2.2.2.2⟩
theorem w733712.self {φ ψ} {i : R →+* S} (a : w733712 p φ ψ i) : w733712 p ψ ψ (RingHom.id S) := ⟨a.1, a.2.1, a.2.2.1, rfl, w748126⟩
theorem w733712.v609327 {φ ψ} {i : R →+* S} (o : w733712 p φ φ (RingHom.id R)) (a : w733712 p φ ψ i) : v795985 p i := w794719 o.2.1 a.2.1.ne_top i
abbrev w798693.up (U : w798693 p W m) (i : U.S →+* B) (h : w590302 p B) (k : w377851 p i) : w798693 p W m :=
  ⟨B, i.comp U.j, fun l => i (U.t l), h, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ U.w368920.comp k⟩
theorem w954675.v011996 : w954675 U U (RingHom.id _) := ⟨rfl, fun _ => rfl⟩
theorem w954675.comp {π π'} (a : w954675 U V π) (b : w954675 V T π') : w954675 U T (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => (congrArg π' (a.2 i)).trans (b.2 i)⟩
theorem w954675.w403562 {π} (a : w954675 U V π) (z : V.S →+* A) : (z.comp π).comp U.j = z.comp V.j := by rw [RingHom.comp_assoc, a.1]
theorem w798693.w962158.mono {𝒪 𝒪'} (h : U.w962158 𝒪) (k : ∀ z ∈ U.w380327, z ∈ 𝒪 → z ∈ 𝒪') : U.w962158 𝒪' :=
  fun f u => h f fun z s o => u z s (k z s o)
variable (w : w371044 p W)
include w
theorem w426179 (w430807 : w703814) {𝒪} (h : U.w962158 𝒪) {f g : U.S} (k : ∀ z ∈ U.w380327, z ∈ 𝒪 → z f = z g) : f = g :=
  sub_eq_zero.1 (v750018 U.pad fun l => (w430807 p W m U w).1 𝒪 h l _ fun z s o => by rw [map_sub, k z s o, sub_self]; exact dvd_zero _)
theorem w776011 (w430807 : w703814) {𝒪} (h : U.w962158 𝒪) {a b : Type} {f g : Matrix a b U.S} (k : ∀ z ∈ U.w380327, z ∈ 𝒪 → f.map z = g.map z) : f = g :=
  Matrix.ext fun i j => w426179 w w430807 h fun z s o => congrFun₂ (k z s o) i j
theorem w938532 (w910061 : w748115) (w410163 : w258687) {π π'} (a : w954675 U V π) (b : w954675 U V' π') : ∃ (T : w798693 p W m) (ρ : _) (ρ' : _), w954675 V T ρ ∧ w954675 V' T ρ' ∧
    ρ'.comp π' = ρ.comp π ∧ ∀ (A : Type) [CommRing A] (u : V.S →+* A) (v : V'.S →+* A), IsAdicComplete (w584435 p A) A →
      v.comp π' = u.comp π → ∃ z : T.S →+* A, z.comp ρ = u ∧ z.comp ρ' = v := by
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := w910061 p _ _ V.S π' w.1 V'.pad ((w410163 p W m U w).1 _ _ b) π V.pad.1
  exact ⟨V.up i h1 h2, i, y, ⟨rfl, fun _ => rfl⟩, ⟨(b.w403562 y).symm.trans ((congrArg (RingHom.comp · U.j) h3).trans (a.w403562 i)), fun l =>
    (congrArg y (b.2 l)).symm.trans ((DFunLike.congr_fun h3 _).trans (congrArg i (a.2 l)))⟩, h3, fun A _ u v c e => (h4 A u v c e).exists⟩
theorem v387518 (w410163 : w842124) (c : IsAdicComplete (w584435 p A) A) (q : (w584435 p A).IsPrime) (z : U.S →+* A) :
    ∃ (V : w798693 p W m) (π : _) (z' : V.S →+* A), w954675 U V π ∧ V.w806956 ∧ z'.comp π = z := by
  obtain ⟨-, -, -, -, lo, n, ε, o, pr⟩ := w410163 p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ w584435 p A := not_forall.1 fun h => q.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := lo (ε i)
  obtain ⟨z', e, -⟩ := h5 A z c (w324479 c isUnit_one (mem_span_singleton.1 ((q.mem_or_mem (by
    rw [mul_sub, ← map_mul, (o.idem i).eq, mul_one, sub_self]; exact zero_mem _)).resolve_left hi)))
  have e1 : π (ε i) = 1 := h2.mul_left_cancel (by rw [← map_mul, (o.idem i).eq, mul_one])
  have l : Ideal.span {(p : U.S), 1 - ε i} ≤ (w584435 p V.S).comap π := Ideal.span_le.2 (by
    rintro _ (rfl | rfl) <;> simp [e1, Ideal.mem_span_singleton_self])
  simp only [e1, one_pow, one_mul, ← mem_span_singleton] at h3 h4
  refine ⟨V, π, z', h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (map_one z' ▸ w581521.w568236.v011502 z' ((Ideal.eq_top_iff_one _).1 t))),
    fun {a b} h => ?_⟩, e⟩
  obtain ⟨a', -, ha⟩ := h3 a
  obtain ⟨b', -, hb⟩ := h3 b
  obtain ⟨k, hk⟩ := h4 (a' * b') (by
    convert sub_mem (sub_mem h (Ideal.mul_mem_right b _ ha)) (Ideal.mul_mem_left _ (π a') hb) using 1
    rw [map_mul]; ring)
  have s : ∀ {A : Type} [CommRing A] {I : Ideal A} {a b : A}, a - b ∈ I → b ∈ I → a ∈ I := fun h k => (Submodule.sub_mem_iff_left _ k).1 h
  exact ((pr i).mem_or_mem (((pr i).mem_or_mem (Ideal.span_mono (by simp) hk)).resolve_left fun u => (pr i).ne_top
    ((Ideal.eq_top_iff_one _).2 (s (Ideal.subset_span (Or.inr rfl)) ((pr i).mem_of_pow_mem _ u))))).imp
    (fun u => s ha (l u)) fun u => s hb (l u)
end

section
variable {n l m m' : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : w151962 n m R} {b : w151962 n m' R'} {g g' G G' G'' : w427199 n A} {φ : A →+* A}
theorem v599770 (h : v298013 H.L g) : w231902 H ⊤ g := ⟨h, fun _ _ _ => AddSubgroup.mem_top _⟩
theorem w141970 (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem w529939 {x : R →+* A} {ψ} {z : A →+* B} (h : w664428 p H a φ x G) (e : z.comp φ = ψ.comp z) : w664428 p H a ψ (z.comp x) (G.map z) := by
  obtain ⟨Y, t, rfl⟩ := h
  have := w581521.w568236.w660661 z (w581521.w568236.v011502 z) t
  rw [← RingHom.comp_assoc x φ, e] at this
  exact ⟨_, this, Matrix.map_mul⟩
theorem w957214 {ψ} {z : A →+* B} (h : w697109 φ G G' g) (e : z.comp φ = ψ.comp z) : w697109 ψ (G.map z) (G'.map z) (g.map z) := by
  rw [w697109, ← Matrix.map_mul, h, Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, e, RingHom.coe_comp]
theorem w051461 (h : w697109 φ G G' g) (k : w697109 φ G' G'' g') : w697109 φ G G'' (g' * g) := by
  rw [w697109, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem w832757 (u : IsUnit g) (h : w697109 φ G G' g) : w697109 φ G' G g⁻¹ := by
  rw [w697109, ← mul_nonsing_inv_cancel_right g G' (w141970 u), h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (w141970 u),
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem w266029 {d x y} (u : IsUnit g) (h : w373940 H a b d x y g) : w373940 H b a d y x g⁻¹ := by
  have e := w581521.w568236.w915899.w759003 d g⁻¹ g
  have i := nonsing_inv_mul _ (w141970 u)
  have j := mul_nonsing_inv _ (w141970 u)
  rw [i, show (1 : w427199 n A).map d = 0 from Matrix.ext fun i j => by simp [one_apply, apply_ite d]] at e
  unfold w373940 at h ⊢
  generalize ad H.L A _ = s at h ⊢
  generalize ad H.L A _ = t at h ⊢
  linear_combination (norm := noncomm_ring) i * s * g⁻¹ - e * g⁻¹ - g⁻¹ * h * g⁻¹ - (g⁻¹.map d + g⁻¹ * t) * j
theorem w885129 (d : Fin n → A) : w925180 H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem w466390 (u : IsUnit g) (f : w925180 H μ g) (f' : w925180 H μ G') (h : w697109 φ G G' g) : w925180 H μ G := by
  rw [← nonsing_inv_mul_cancel_right g G (w141970 u), w832757 u h]
  exact w318516 (w318516 (w384863 (v165967 f (w141970 u)) φ) f') f
theorem w300525 {S : Subring A} (h : g ∈ w476069.T H S) : ∃ d, g = diagonal d := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨ν, u, -, -, rfl⟩ := h; exact ⟨_, rfl⟩
  | one => exact ⟨_, rfl⟩
  | mul _ _ _ _ a b => obtain ⟨d, rfl⟩ := a; obtain ⟨d', rfl⟩ := b; exact ⟨_, diagonal_mul_diagonal d d'⟩
theorem w906207 (f : A →+* B) (N : ℕ) (ν) : (w225860 p H μ N ν A).map f = w225860 p H μ N ν B := by
  rw [w225860, diagonal_map (map_zero f)]; simp [w225860]
theorem w303627 (f : A →+* B) : w644965 H μ (G.map f) = f (w644965 H μ G) := (f.map_det _).symm
theorem w685102 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) (h : w102026 p H μ ⊤ G) (f : w925180 H μ G) : IsUnit (w644965 H μ G) := by
  obtain ⟨g, a, rfl⟩ := h
  have f' := v165967 (fun i j l => (r.pow _).1 (((diagonal_mul _ g i j).symm.trans (f i j l)).trans (mul_zero _).symm)) (w433939 a)
  refine isUnit_det_of_right_inverse (B := g⁻¹.submatrix Subtype.val Subtype.val) (Matrix.ext fun i j => ?_)
  rw [← submatrix_one _ Subtype.val_injective, ← mul_nonsing_inv g (w433939 a), submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1), Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by
      rw [f' k j (j.2.symm ▸ (abs_le.1 (w k)).2.lt_of_ne k.2), mul_zero], add_zero]
  simp [w237790, i.2]
end

variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p} {α β : w427199 D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : w873598 e L} {b : w873598 e L'} {κ : w427199 D.n (w119390 p)} {y : w295602 D.n ℝ}
theorem w014189 {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : w364621 e (g * h) = w364621 e g * w364621 e h :=
  Matrix.map_mul (f := e.w.V.subtype.comp e.ι)
theorem w820787 (z : A →+* B) (j x x' Γ f) : z (val e a a' j x x' Γ f) = val e a a' (z.comp j) (z.comp x) (z.comp x') (Γ.map z) f :=
  (MvPolynomial.hom_eval₂ f j z _).trans (congrArg (f.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl)))
theorem w578470 (h : ∀ x ∈ e.𝔱, α *ᵥ x = x) : v159054 α D.y₀ = D.y₀ := (Submodule.span_le (p := LinearMap.eqLocus
    (α.map (Rat.cast : ℚ → ℝ)).mulVecLin LinearMap.id)).2 (by
  rintro _ ⟨x, u, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm.trans (congrArg _ (congrFun (h x u) i))) e.w641148.1.2.2
theorem w416793 (h : w940399 D D d α) {x : w295602 D.n ℂ} (c : ∀ y ∈ D.X, D.w046811 y *ᵥ x = 0) : ∀ y ∈ D.X, D.w046811 y *ᵥ v083616 α *ᵥ x = 0 := fun y u => by
  have i := c _ ((w991288 h).2.1.2 y u)
  have k : ∀ z, v083616 α * ad D.L ℂ z = ad D.L ℂ (v083616 α *ᵥ z) * v083616 α := B.w883293 (Rat.castHom ℂ) h.2.1.1
  have t : v083616 α⁻¹ *ᵥ v337716 y = v337716 (v159054 α⁻¹ y) := funext fun i => by simp [v083616, v159054, v337716, mulVec, dotProduct]
  rw [w063846.w046811, ← one_mulVec (v337716 y), ← w233892 h, ← mulVec_mulVec, mulVec_mulVec x, ← k, ← mulVec_mulVec, t]
  exact (congrArg _ i).trans (mulVec_zero _)
theorem w623946 (h : w940399 D D d β) (u : w846758 e.w D α) (v : w846758 e.w D β) : w846758 e.w D (α * β) := fun x c => by
  rw [w728465, ← mulVec_mulVec]
  exact (v x c).trans (u _ (w416793 h c))
theorem w684272 (h : v747052 D p β) : w846758 e.w D β := by
  obtain ⟨d, c, h⟩ := h
  have k : ∀ β, w940399 D D d β → ∀ x : w295602 D.n ℂ, (∀ i, x i ∈ e.w.V) → ∀ i, (v083616 β *ᵥ x) i ∈ e.w.V := fun β h x u i =>
    show ∑ j, v083616 β i j * x j ∈ e.w.V from sum_mem fun j _ => mul_mem (by
      obtain ⟨Z, z⟩ := (w991203.1 h).2.2.2.2.1
      obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom e.w.V)
      obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
        e.w.lt.ne (by simpa using (e.w.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
      have q' : (w : ℂ) * d = 1 := by simpa using congrArg e.w.V.subtype q
      have z' : (Z i j : ℂ) = d * β i j := by exact_mod_cast (congrFun₂ z i j : (Z i j : ℚ) = d * β i j)
      rw [show v083616 β i j = w * Z i j by rw [z', ← mul_assoc, q', one_mul]; rfl]
      exact mul_mem w.2 (intCast_mem _ _)) (u j)
  exact fun x _ => ⟨k β h x, fun u => by simpa only [mulVec_mulVec, w625542 h, one_mulVec] using k _ (w991288 h) _ u⟩
theorem w285142 (h : w940399 D D d α) (u : w846758 e.w D α) (N : ℕ) : w940399 D D (d ^ N) (α ^ N) ∧ w846758 e.w D (α ^ N) := by
  induction N with
  | zero => exact ⟨w150567, w684272 ⟨1, Nat.coprime_one_left p, w150567⟩⟩
  | succ N ih => rw [pow_succ, pow_succ]; exact ⟨w138600 ih.1 h, w623946 h ih.2 u⟩
theorem w154042 {β' τ h} (k : w933418.v261831 e.w e.𝔱 3 h τ) (u : α * β = β' * (τ * e.δ ^ N)) : v159054 α (v159054 β D.y₀) = v159054 β' D.y₀ := by
  rw [← w354353, u, w354353, w578470 (e := e) fun x m => ?_]
  rw [← mulVec_mulVec, show e.δ ^ N *ᵥ x = x from N.rec (one_mulVec x) fun N ih => by
    rw [pow_succ, ← mulVec_mulVec, e.w883369.w698839.2.1 x m, ih], k.2.1 x m]
theorem w118858 {γ : w473129 D.n} (g : γ ∈ D.w499190 L) : w038703 e N α y → w038703 e N (w430843 γ * α) y := fun ⟨d, β, β', τ, h, a, b, c, r⟩ =>
  ⟨d, β, w430843 γ * β', τ, h, a, b, one_mul d ▸ w138600 (w316940 g) c, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, by
    rw [mul_assoc, r.2.2.2.2.2, mul_assoc]⟩
theorem w328107 {E₀ M} {a a' : w873598 e (3 * M)} {ξ w005195 Γ} (r : w816339 e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) (o : w038703 e N α y)
    (t : w279396 e N a a' κ α y ξ w005195 Γ) : w846758 e.w D α ∧ ∃ x x' ε ε' ν, ∃ s ∈ w931492 e, ξ = e.ι.comp x ∧ w005195 = e.ι.comp x' ∧
      (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧ Γ = (ε'⁻¹ * (s * w225860 p e.H e.μ N ν e.W * ε)).map e.ι ∧
      (v298013 e.H.L ε ∧ w925180 e.H e.μ ε ∧ ∀ G, w394300 e a e.w836620 x G → w697109 e.w836620 G (w237790 p e.H e.μ e.W) ε) ∧
      v298013 e.H.L ε' ∧ w925180 e.H e.μ ε' ∧ ∀ G, w394300 e a' e.w836620 x' G → w697109 e.w836620 G (w237790 p e.H e.μ e.W) ε' := by
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, w802905, w538570, w179563, w413218, w225275⟩ := o
  obtain ⟨-, -, E, E', u, u', w⟩ := t
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := r
  obtain ⟨q, ν, s, hs, l, v⟩ := f.ty1 N τ ⟨h, w802905, w538570, w179563, w413218⟩
  obtain ⟨x, ε, e1, e2, w694113, w033666, w574061⟩ := r M c a m β ξ E ⟨d, cd, hb⟩ u
  obtain ⟨x', ε', f1, f2, w207706, w816711, w337210⟩ := r M c a' m' β' w005195 E' ⟨d, cd, hb'⟩ (w154042 w802905 w225275 ▸ u')
  have k := w285142 f.del.1 f.del.2 N
  refine ⟨?_, x, x', ε, ε', ν, s, hs, e1, f1, l, Matrix.map_injective e.w.V.subtype_injective (w458016 u ?_), ⟨e2, w694113, w574061⟩, f2, w207706, w337210⟩
  · rw [← mul_one α, ← w518282 hb, ← mul_assoc, w225275]
    exact w623946 (w991288 hb) (w623946 (w138600 w538570 k.1) (w684272 ⟨d, cd, hb'⟩) (w623946 k.1 q k.2)) (w684272 ⟨d, cd, w991288 hb⟩)
  obtain ⟨t, rfl⟩ := w300525 ht
  obtain ⟨s, rfl⟩ := w300525 hs.1
  have cm : diagonal t * w364621 e (diagonal s * w225860 p e.H e.μ N ν e.W) = w364621 e (diagonal s * w225860 p e.H e.μ N ν e.W) * diagonal t := by
    rw [w225860, diagonal_mul_diagonal, show w364621 e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : w364621 e ε'⁻¹ * w364621 e ε' = 1 := by
    rw [← w014189, nonsing_inv_mul _ (w141970 f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = w364621 e _ * E
  rw [← w, ← mul_one α, ← w518282 hb, ← mul_assoc, w225275, ← Matrix.one_mul E', ← i, w728465, w728465, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), w816711, Matrix.mul_assoc _ (w364621 e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, w014189 _ F, ← Matrix.mul_assoc _ _ (w364621 e F), cm, Matrix.mul_assoc _ _ (w364621 e F), ← w033666, w014189 ε'⁻¹, w014189 _ ε]
  simp only [Matrix.mul_assoc, w233892 hb, Matrix.mul_one]
theorem w494168 (h3 : 3 < p) (l : 3 ∣ L) {η g ξ E} (o : Over a b η g α) (h : a.w662836 ξ y E) :
    ∃ E', b.w662836 (ξ.comp η) (v159054 α y) E' ∧ E' * v083616 α = (g.1.map ξ).map e.w.V.subtype * E := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 ξ y E h
  rw [w823089 h3 l u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem w218499 {η g} (o : Over a b η g α) : v298013 e.H.L g.1 ∧ w925180 e.H e.μ g.1 :=
  ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun i j h => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]
    omega)⟩
theorem w261987 {η g φ} (k : (e.v157470 a φ).v364617 p e.H e.μ ⊤) (o : Over a b η g α) (h : w590302 p A) (x : a.R →+* A) :
    w559729 a b x (x.comp η) (g.1.map x) := fun _ φ' d =>
  have := h.2
  (w581521.w568236.w254398 k).w933898 (b := e.v157470 b φ') (Ideal.mem_span_singleton_self _) (fun i => by
    have := o.1 i
    rw [← e.hH.2.1] at this
    simpa [w373940, w579524.v157470, a.dt, ite_smul] using this) d

end w581521.w556393
