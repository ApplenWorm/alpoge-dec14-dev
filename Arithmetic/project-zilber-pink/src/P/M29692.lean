import P.M85855

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.N
open Matrix w380013 w380013.w559729 w380013.K w380013.A
open w063846 hiding mk
open w933418 (w940399 v159054 v083616 Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : w798693 p W m} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {g g' G G' : w427199 n A}
theorem w904914 {ι : Type} [Fintype ι] (d : U.w806956) {𝒪 : ι → Set (U.S →+* W)} (h : U.w962158 {z | ∃ i, z ∈ 𝒪 i}) : ∃ i, U.w962158 (𝒪 i) := by
  by_contra! k
  simp only [w798693.w962158, not_forall] at k
  choose f a b using k
  obtain ⟨i, -, t⟩ := Ideal.IsPrime.prod_mem_iff.1 (Ideal.mem_span_singleton.2 (h (∏ i, f i) fun z s ⟨i, o⟩ =>
    (a i z s o).trans (map_dvd z (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))))
  exact b i (Ideal.mem_span_singleton.1 t)
def v382633 (U : w798693 p W m) {τ : Fin m → U.S} (h : w377851 p (eval₂Hom U.j τ)) : w798693 p W m := ⟨U.S, U.j, τ, U.pad, h⟩
theorem w620528 (h : ∀ k j, H.wt k ⬝ᵥ μ ≠ 1 → H.wt j ⬝ᵥ μ = 1 → g' k j = 0) : w644965 H μ (g * g') = w644965 H μ g * w644965 H μ g' := by
  refine (congrArg det (Matrix.ext fun i j => ?_)).trans (det_mul _ _)
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by rw [h k j k.2 j.2, mul_zero], add_zero]
  rfl
theorem w408059 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (o : (p : A) = 0) (n : w102026 p H μ ⊤ G) (f : w925180 H μ g) (u : IsUnit g.det) (f' : w925180 H μ g')
    (u' : IsUnit g'.det) (h : G' * g = g' * G) : IsUnit (w644965 H μ G) ↔ IsUnit (w644965 H μ G') := by
  have k : ∀ {g g' : w427199 _ A}, w925180 H μ g' → w644965 H μ (g * g') = _ := fun f =>
    w620528 fun k j a b => f k j (b ▸ (abs_le.1 (w k)).2.lt_of_ne a)
  have v : ∀ {g : w427199 _ A}, w925180 H μ g → IsUnit g.det → IsUnit (w644965 H μ g) := fun f u => .of_mul_eq_one_right _ (by
    rw [← k f, nonsing_inv_mul _ u, w644965, submatrix_one _ Subtype.val_injective, det_one])
  obtain ⟨t, -, rfl⟩ := n
  have s := (k f).symm.trans ((congrArg _ h).trans (w620528 fun k j a _ => by
    have := (abs_le.1 (w k)).2
    rw [w237790, diagonal_mul, o, zero_pow (by omega), zero_mul]))
  exact ⟨fun a => isUnit_of_mul_isUnit_left (s ▸ (v f' u').mul a :), fun a => isUnit_of_mul_isUnit_right (s ▸ a.mul (v f u) :)⟩
end

variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : w873598 e L} {b b' : w873598 e L'} {c : w873598 e L''}
  {α α' β β' : w427199 D.n ℚ} {U : w110935 e} {A : Type} [CommRing A] {y y' y'' : w295602 D.n ℝ} {k k' : w427199 D.n (w119390 p)} {E E' : w387038 e}
  {ξ : a.R →+* e.w.V} {w005195 : a'.R →+* e.w.V} {Γ : w427199 e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} 
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
theorem w394610 {x : a.R →+* A} {x' x'' s t} (h : w559729 a b x x' s) (k : w559729 b c x' x'' t) : w559729 a c x x'' (t * s) :=
  fun φ φ' d => w581521.w568236.w126605 (h φ (.id _) d) (k _ φ' d)
theorem w155213 {x : a.R →+* A} {x'} (h : w559729 a b x x' (g.1.map x)) : w559729 b a x' x (g⁻¹.1.map x) :=
  fun φ φ' d => inv_eq_left_inv (X.w137143 (g := g) x) ▸ w266029 (.of_mul_eq_one _ (X.w308509 x)) (h φ' φ d)
theorem hint (h : w940399 D D (p ^ j) α) (q) : w153377 q 1 (w342685 p α) := (w228848 h).mono (by rw [Nat.cast_pow, norm_pow, w951349 v387606, one_pow, inv_one])
variable (D j) in
theorem v500975 [NeZero L] : ∃ k : w427199 D.n (ZMod L) → w427199 D.n (w119390 p), ∀ α, w940399 D D (p ^ j) α → ∃ s, w929197 L (w342685 p α) (k s) :=
  ⟨fun s => w342685 p (((p : ℚ) ^ j)⁻¹ • s.map fun v => ((v.val : ℤ) : ℚ)), fun α h => by
    obtain ⟨Z, z⟩ := (w991203.1 h).2.2.2.2.1
    refine ⟨Z.map Int.cast, w480588 v387606 ⟨j, Z.map (· / L), ?_⟩⟩
    rw [smul_sub, smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 v387606.ne_zero)), ← Nat.cast_pow, ← z]
    ext i l
    simp only [w692049.w277309, Matrix.sub_apply, map_apply, Matrix.smul_apply, smul_eq_mul, ZMod.val_intCast]
    exact_mod_cast sub_eq_of_eq_add' (Int.emod_add_mul_ediv _ _).symm⟩
theorem w297786 (c : d.Coprime p) (h : w940399 D D d β) (h' : w940399 D D d β') : w038703 e N α y → w038703 e N (β' * α * β⁻¹) (v159054 β y) :=
  fun ⟨_, _, _, τ, w, r1, r2, w080042, w773159, w126696, w884570, w597132, w969214, w841389⟩ => ⟨_, _, _, τ, w, c.mul_left r1, w138600 h r2, w138600 h' w080042,
    by rw [w773159, w354353], w126696, w884570, w597132, w969214, by rw [mul_assoc, ← mul_assoc β⁻¹, w840396 h, one_mul, mul_assoc, w841389, mul_assoc]⟩
theorem w518415 (t : w279396 e N a a' k α y ξ w005195 Γ) (u : a.w662836 ξ y' E) (u' : a'.w662836 w005195 y'' E') :
    ∃ β, y'' = v159054 β y' ∧ w279396 e N a a' k β y' ξ w005195 Γ ∧ (w038703 e N α y → w038703 e N β y') := by
  obtain ⟨h, cg, F, F', v, v', t⟩ := t
  obtain ⟨γ, m, rfl, rfl⟩ := (X.w660725 v).1 u
  obtain ⟨γ', m', rfl, rfl⟩ := (X.w660725 v').1 u'
  have s : v159054 (w430843 γ') (v159054 α y) = v159054 (w430843 γ' * α * (w430843 γ)⁻¹) (v159054 (w430843 γ) y) := by rw [w354353, X.w081288 (w316940 m), w354353]
  refine ⟨_, s, ⟨by simpa using w138600 (w138600 (w316940 m') h) (w991288 (w316940 m)), w917721 ?_ cg, E, E', u, s ▸ u', ?_⟩,
    w297786 (Nat.coprime_one_left p) (w316940 m) (w316940 m')⟩
  · have := w003214 (fun q => (hint (p := p) h q).w078504 (w719297 γ⁻¹)) (w977139 m' v387606)
    rw [one_mul] at this
    have := w917721 this (w769196 (hint h) (w977139 (inv_mem m) v387606))
    rwa [mul_one, ← w439922, ← w439922, ← w002485, ← mul_assoc] at this
  · refine X.w525376 (w316940 m) ?_
    rw [Matrix.mul_assoc _ E, ← t, Matrix.smul_mul, Matrix.mul_assoc E', Matrix.mul_assoc E', ← w728465, ← w728465, mul_assoc,
      w840396 (w316940 m), mul_one]
variable (κ : X.w613442 e) (w166225 : 3 ∣ L)
include κ w166225
theorem w255494 (w597550 : w581521.E.w102596 D) (t : w279396 e N a a' k α y ξ w005195 Γ) (t' : w279396 e N a a' k' α' y ξ w005195 Γ) (s : v159054 α y = v159054 α' y) : α = α' := by
  obtain ⟨-, -, F, F', v, v', t⟩ := t
  obtain ⟨-, -, _, _, u, u', t'⟩ := t'
  obtain rfl := X.w918133 κ.v371353 w166225 u v
  obtain rfl := X.w918133 κ.v371353 w166225 u' (s ▸ v')
  have t := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (v387606 (p := p)).ne_zero)) (t.trans t'.symm)
  refine Matrix.ext fun i j => sub_eq_zero.1 (congrFun (w597550 (fun i => α i j - α' i j) fun y m => funext fun i => ?_) i)
  have := ((a'.fr _ _ _ v').2.1.2.2.1 (v337716 (w729349 fun i => α i j - α' i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, v337716, w729349, mul_sub, sub_eq_zero, Matrix.mul_apply] using congrFun₂ t r j) y m
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ i).trans (B.w600122 Complex.ofRealHom y ▸ congrFun this i))
theorem w497020 (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (l : 3 ∣ L') (u : a.w662836 ξ y E) (u' : a'.w662836 w005195 (v159054 α y) E')
    (t : w279396 e N b b' k α y (ξ.comp η) (w005195.comp η') Γ) (cg : w929197 L (w342685 p α) k') {Γ'} (s : Γ' = g'⁻¹.1.map w005195 * (Γ * g.1.map ξ)) :
    w279396 e N a a' k' α y ξ w005195 Γ' := by
  subst s
  obtain ⟨h, -, F, F', v, v', t⟩ := t
  obtain rfl := X.w918133 κ.v371353 l (X.w463428 κ.v371353 w166225 o u) v
  obtain rfl := X.w918133 κ.v371353 l (X.w463428 κ.v371353 w166225 o' u') v'
  refine ⟨h, cg, E, E', u, u', ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← t, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.map_mul, X.w137143, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem w829639 (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : w940399 D D d β) (h' : w940399 D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : w940399 D D (p ^ j) α) (r' : w940399 D D (p ^ j) (β' * α * β⁻¹)) (u : w279396 e N a a' k α' y ξ w005195 Γ) (cg : w929197 L (w342685 p α) k) {Γ'}
    (s : Γ' = g'.1.map w005195 * (Γ * g⁻¹.1.map ξ)) :
    w279396 e N b b' (w342685 p (β' * α * β⁻¹)) (β' * α' * β⁻¹) (v159054 β y) (ξ.comp η) (w005195.comp η') Γ' := by
  subst s
  obtain ⟨k, cg', E, E', w, w', u⟩ := u
  obtain ⟨F, z, s⟩ := X.w121208 κ.v371353 w166225 o w
  obtain ⟨F', z', s'⟩ := X.w121208 κ.v371353 w166225 o' w'
  have cg := w917721 cg' (w125699 cg)
  have w136914 : ∀ γ, β * γ⁻¹ * β'⁻¹ = (β' * γ * β⁻¹)⁻¹ := fun γ => by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (w518282 h), mul_assoc]
  have c1 := X.w340245 l h h' cg
  have c2 := X.w340245 l h' h (w206640.2 fun q => w291191 (w206640.1 cg q) (norm_nonneg _) (w753809 k) (w735497 r)
    (hint (w991288 k) q) (hint (w991288 r) q))
  simp only [← w439922] at c1
  simp only [← w439922, w136914] at c2
  refine ⟨X.w356084 (mul_right_comm d _ d ▸ w138600 (w138600 h' k) (w991288 h)) (c.mul_left c) (fun q => (w206640.1 c1 q).w471698 (w968726 q _)
    (hint r' q)) fun q => (w206640.1 c2 q).w471698 (w968726 q _) (hint (w991288 r') q), c1, F, F', z, ?_, X.w525376 h ?_⟩
  · rwa [w354353, X.w081288 h, w354353]
  · rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc (g'.1.map w005195), mul_assoc Γ, X.w137143, mul_one,
      Matrix.map_mul, Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← w728465, ← w728465, mul_assoc, w840396 h, mul_one]
omit w166225
variable (ha : a ∈ e.𝒜 L)
include ha
theorem w895681 (e1 : w842124) (e2 : w914625) (w694113 : w258687) (w293545 : U.w806956) {x : a.R →+* U.S} {w} (s : w ∈ U.w380327) (o : a.w662836 ((e.ι.comp w).comp x) y E)
    (z : U.S →+* e.w.V) (t : z.comp U.j = e.ι) : ∃ y E, a.w662836 (z.comp x) y E := by
  obtain ⟨n, ε, _, h⟩ := w220534 (w788783 κ.w644784 _) e1 e2 w694113 U
  obtain ⟨i, (u : ε i = 1)⟩ := v918387 h.1 (w217656 U.pad.2.toIsHausdorff w293545) (.id _)
  exact w355349 ha h x (i := i) (u ▸ map_one _) (u ▸ map_one _) (t.trans (v762676 s).symm) o
theorem w048827 (P : w590302 p A) {ψ φ x G} (l : Lift p ψ) (l' : w933418.Lift a φ) (h : w394300 e a ψ x G) {B : Type} [CommRing B] (o : (p : B) = 0)
    (z : A →+* B) : G.map z = (e.Φ a φ).map (z.comp x) := by
  obtain ⟨Y, t, rfl⟩ := κ.w793426 ha P l h l'
  rw [Matrix.map_mul, show Y.map z = (1 : w427199 _ A).map z from Matrix.ext fun i j => sub_eq_zero.1 ((map_sub z _ _).symm.trans
    (w487574 z (I := ⊥) o ((κ.w609755 ha (κ.v592540 P) t.1 (X.w102200 t)).2 i j))), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
theorem w323916 (c : d.Coprime p) (h : w940399 D D d β) (x : a.R →+* U.S) {φ φ'} (l : w933418.Lift a φ) (l' : w933418.Lift b φ') :
    IsUnit (w644965 e.H e.μ ((e.Φ a φ).map x)) ↔ IsUnit (w644965 e.H e.μ ((e.Φ b φ').map (x.comp η))) := by
  have P : w590302 p a.R := ⟨a.w589363, a.w619158⟩
  have k : ∀ G : w427199 _ U.S, IsUnit (w644965 e.H e.μ G) ↔ IsUnit (w644965 e.H e.μ (G.map (mk (w584435 p U.S)))) := fun G => by
    rw [w303627]; exact ⟨(·.map _), w841299 (U.pad.2.le_jacobson_bot _)⟩
  obtain ⟨G, u⟩ := κ.w901181 ha P l (.id _)
  obtain ⟨G', u'⟩ := κ.w901181 hb P l ((RingHom.id _).comp η)
  have t := congrArg (·.map ((mk (w584435 p U.S)).comp x)) (κ.w955724 ha P l hb c h o u u')
  simp only [Matrix.map_mul, w048827 κ ha P l l u v918797, w048827 κ hb P l l' u' v918797] at t
  obtain ⟨s, as, v⟩ := (w990750.w219399 e ha l).wn
  rw [k, k]
  exact w408059 (w725154 e.tow681938) v918797 ⟨_, w179757 as ((mk _).comp x), (congrArg (·.map ((mk (w584435 p U.S)).comp x)) v).trans
    (Matrix.map_mul.trans (by rw [w449680]))⟩ (w384863 (X.w628838 o) ((mk _).comp x)) (w433939 (w179757 (X.w174498 o) _))
    (w384863 (X.w628838 o) (((mk _).comp x).comp φ)) (w433939 (w179757 (X.w174498 o) _)) t
theorem ext (w910061 : w748115) (e1 : w842124) (x : b.R →+* U.S) (z : U.S →+* e.W) (ζ : a.R →+* e.W) (t : ζ.comp η = z.comp x) :
    ∃ (T : w110935 e) (π : _) (x' : a.R →+* T.S) (w : T.S →+* e.W), w954675 U T π ∧ T.w806956 ∧ x'.comp η = π.comp x ∧ w.comp π = z ∧ w.comp x' = ζ := by
  have w := w788783 κ.w644784 e.toLoc
  obtain ⟨B, _, i, y, P, f, k, r⟩ := w910061 p _ _ U.S η w.1 ⟨a.w589363, a.w619158⟩ (w092481 κ ha hb o) x U.pad.1
  obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := r _ z ζ w.2.1.2 t
  obtain ⟨T, π, v, hm, w293545, rfl⟩ := v387518 (U := U.up _ P f) w e1 w.2.1.2 w.2.2.1.isPrime v
  exact ⟨T, π.comp i, π.comp y, v, hm, w293545, congrArg π.comp k, rfl, rfl⟩
theorem w909182 (x : a.R →+* U.S) : w559729 a b x (x.comp η) (g.1.map x) :=
  (w990750.w305302 e ha).elim fun _ l => w261987 (w990750.w219399 e ha l) o U.pad x
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (w694113 : w258687) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : w427199 e.s.N U.S}
omit κ ha hb in
theorem v817012 (z : U.S →+* A) (s : w427199 _ a'.R) (u : w427199 e.s.N a.R) : (s.map x' * (G * u.map x)).map z =
    s.map (z.comp x') * (G.map z * u.map (z.comp x)) := Matrix.map_mul.trans (congrArg _ Matrix.map_mul)
include ha' hb' w694113 w166225
theorem w655517 [NeZero L] (l : 3 ∣ L') (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (w293545 : U.w806956) (fa : w417289 b N b' k U (x.comp η) (x'.comp η') G)
    (on : ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → (∃ y E, a.w662836 (z.comp x) y E) ∧ ∃ y E, a'.w662836 (z.comp x') y E) :
    ∃ τ, ∃ h : w377851 p (eval₂Hom U.j τ), ∃ k', w417289 a N a' k' (v382633 U h) x x' (g'⁻¹.1.map x' * (G * g.1.map x)) := by
  obtain ⟨k, hk⟩ := v500975 (p := p) (L := L) D (2 * N)
  obtain ⟨ψ, lb⟩ := w990750.w305302 e hb
  obtain ⟨i, w807418⟩ := w904914 w293545 (𝒪 := fun i => {z | ∃ α y, w038703 e N α y ∧ w279396 e N a a' (k i) α y ((e.ι.comp z).comp x)
      ((e.ι.comp z).comp x') ((g'⁻¹.1.map x' * (G * g.1.map x)).map (e.ι.comp z))}) (fa.w807418.mono fun z s ⟨α, y, w557745, t⟩ => by
    obtain ⟨⟨_, _, u⟩, _, _, u'⟩ := on _ (v762676 s)
    obtain ⟨α, rfl, t, w289646⟩ := w518415 t (X.w463428 κ.v371353 w166225 o u) (X.w463428 κ.v371353 w166225 o' u')
    obtain ⟨i, cg⟩ := hk α t.1
    exact ⟨i, α, _, w289646 w557745, w497020 κ w166225 o o' l u u' t cg (v817012 _ _ _)⟩)
  exact ⟨_, w622479 κ ha ha X.w320527 w694113 fa.nb.1.1, k i, ⟨⟨fun _ => rfl, fun z j => (on z j).1⟩, fun φ l =>
    (w323916 κ ha hb o (Nat.coprime_one_left p) w150567 x l lb).2 (fa.nb.2 ψ lb)⟩, w807418,
    w394610 (w394610 (w909182 κ ha hb o x) fa.fl) (w155213 (w909182 κ ha' hb' o' x'))⟩
theorem w234668 (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : w940399 D D d β) (h' : w940399 D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : w940399 D D (p ^ j) α) (r' : w940399 D D (p ^ j) (β' * α * β⁻¹)) (fa : w417289 a N a' k U x x' G) (cg : w929197 L (w342685 p α) k) :
    ∃ τ, ∃ h : w377851 p (eval₂Hom U.j τ), w417289 b N b' (w342685 p (β' * α * β⁻¹)) (v382633 U h) (x.comp η) (x'.comp η')
      (g'.1.map x' * (G * g⁻¹.1.map x)) := by
  obtain ⟨φ, la⟩ := w990750.w305302 e ha
  refine ⟨_, w622479 κ ha hb o w694113 fa.nb.1.1, ⟨⟨fun _ => rfl, fun z j => ?_⟩, fun φ' l => (w323916 κ ha hb o c h x la l).1 (fa.nb.2 φ la)⟩,
    fa.w807418.mono fun z _ ⟨_, _, w557745, u⟩ => ⟨_, _, w297786 c h h' w557745, w829639 κ w166225 c l h h' o o' r r' u cg (v817012 _ _ _)⟩,
    w394610 (w394610 (w155213 (w909182 κ ha hb o x)) fa.fl) (w909182 κ ha' hb' o' x')⟩
  obtain ⟨_, _, u⟩ := fa.nb.1.2 z j
  exact ⟨_, (X.w121208 κ.v371353 w166225 o u).imp fun _ => And.left⟩
omit κ ha hb ha' hb' w694113 w166225

theorem w066701 (w644784 : w460388) (w910061 : w748115) (e1 : w842124) (e2 : w914625) (w694113 : w258687) (w763651 : w937554) (w227681 : w610366) : w033972 :=
  (((v457408 w644784).v873474 (Q := fun {D _ _ _} _ => w581521.E.w102596 D) (w220504 fun D _ _ _ e s _ => (w763651 D _ s e.w641148).1)).v873474 w227681).mono
    fun {D _ p _} e ⟨⟨κ, w597550⟩, w227681⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', w576969, h'⟩ r r'
      M w335936 a ha a' ha' ξ w005195 E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ w940399 D D d β ∧ w940399 D D d β' :=
    ⟨_, cd.mul_left w576969, X.w514161 h h'.1, mul_comm d' d ▸ X.w514161 h' h.1⟩
  obtain ⟨L, w809109, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (w335936.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← w354353, r, w354353] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, w518282 h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := w511153 κ (ξ := z.comp x) hb ha w335936 cd h w809109 l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := w511153 κ (ξ := z.comp x') hb' ha' w335936 cd h' w809109 l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, w293545, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : w110935 e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      w954675 U T π ∧ T.w806956 ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, w456038, rfl, rfl⟩ := ext κ m hb o w910061 e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, w293545, w475049, rfl, rfl⟩ := ext κ m' hb' o' w910061 e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, w293545, congrArg π.comp w456038.symm, w475049.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.w380327 := (hm.w403562 w).symm.trans s
  have fa := (w227681 M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change w279396 e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have w166225 := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.w399798 w809109))
  obtain ⟨_, w368920, k, fa⟩ := w655517 κ w166225 m hb m' hb' w694113 (dvd_mul_right _ _) o o' w293545 fa fun z j =>
    ⟨w895681 κ m e1 e2 w694113 w293545 s v z j, w895681 κ m' e1 e2 w694113 w293545 s v' z j⟩
  have t := w497020 κ w166225 o o' (dvd_mul_right _ _) v v' t w608540 (v817012 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (w227681 L w809109 c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (v762676 s)
  obtain ⟨_, e', t', -⟩ := w518415 t' v v'
  obtain rfl := w255494 κ w166225 w597550 t t' e'
  obtain ⟨_, _, fa⟩ := w234668 κ w166225 m ha m' ha' w694113 cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, w829639 κ w166225 cd l' h h' q q' r r' t w608540 (v817012 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩

end w581521.w556393.N
