import P.M86032

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix w063846 K
open w933418 (w940399 v159054 v083616 w467740 w605271 w289150)
variable {D : w063846} {C : D.v410370} {p d : ℕ} [Fact p.Prime] {e : w579524 D C p} {P Q T : w300491 e} {y y' : w295602 D.n ℝ} {α : w427199 D.n ℚ}
  {a a' η : w427199 D.n (w119390 p)} {c c' : w289150 e.w C e.s 3} {h h' : w427199 e.s.N ℂ}
theorem w623584 (u : Eq P Q) : w957932 P.y P.a Q.y Q.a := let ⟨d, c, α, a, b, b', _⟩ := u; ⟨d, α, c, a, b, b'⟩
theorem w494901 (P : w300491 e) (c : d.Coprime p) (u : w940399 D D d α) : Eq P ⟨v159054 α P.y, w342685 p α * P.a, P.E * v083616 α⁻¹⟩ :=
  ⟨d, c, α, u, rfl, rfl, by rw [Matrix.mul_assoc, w625542 u, Matrix.mul_one]⟩
theorem w238254 (u : w957932 P.y P.a y a) : ∃ E, Eq P ⟨y, a, E⟩ := by
  obtain ⟨d, α, c, u, rfl, rfl⟩ := u
  exact ⟨_, w494901 P c u⟩
theorem w463005 (u : w957932 y a P.y P.a) : ∃ E, Eq ⟨y, a, E⟩ P := let ⟨d, α, c, u, a, b⟩ := u; ⟨_, d, c, α, u, a, b, rfl⟩
theorem w307845 : Eq P P := ⟨1, Nat.coprime_one_left p, 1, w150567, (w221738 _).symm, by rw [w410623, one_mul],
  by rw [w501138, Matrix.mul_one]⟩
theorem w237871 (u : Eq P Q) : Eq Q P := by
  obtain ⟨d, c, α, u, a, b, b'⟩ := u
  exact ⟨d, c, α⁻¹, w991288 u, by rw [a, ← w354353, w840396 u, w221738], by rw [b, ← mul_assoc, w753809 u, one_mul],
    by rw [← b', Matrix.mul_assoc, w233892 u, Matrix.mul_one]⟩
theorem v475396 (u : Eq P Q) (u' : Eq Q T) : Eq P T := by
  obtain ⟨d, c, α, u, a, b, f⟩ := u
  obtain ⟨d', c', β, u', a', b', f'⟩ := u'
  exact ⟨_, c'.mul_left c, _, w138600 u' u, by rw [a', a, w354353], by rw [b', b, w439922, mul_assoc],
    by rw [w728465, ← Matrix.mul_assoc, f', f]⟩
theorem w344974 (u : Eq P Q) (η) : Eq (P.v475459 η) (Q.v475459 η) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, (congrArg (· * η) b).trans (mul_assoc _ _ _), f⟩
theorem w911472 (u : Eq P Q) (g) : Eq (P.v099498 g) (Q.v099498 g) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, b, (Matrix.mul_assoc _ _ _).trans (congrArg (_ * ·) f)⟩
theorem w782293 {γ : w473129 D.n} (g : γ ∈ D.w499190 3) (u : Q.y = v089970 γ P.y) (v : Q.a = w342685 p (w430843 γ) * P.a) (w : Q.E * v083616 (w430843 γ) = P.E) :
    Eq P Q := ⟨1, Nat.coprime_one_left p, _, w316940 g, u.trans (w149260 _ _).symm, v, w⟩
theorem w474683 (u : Eq P Q) (o : P.v364617) : Q.v364617 := ⟨(w623584 u).w583643 o.1, (w623584 u).v413562 o.2⟩
theorem w373776 {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (k : a ∈ w784683 D p 3) (o : c.w662836 x y E) : w588642 P c x h :=
  ⟨m, w474683 (w237871 u) ⟨w238020 o, k.1⟩, _, u, k, E, o, rfl⟩
theorem w506488 {x} (u : w588642 P c x h) : ∃ y a E, Eq P ⟨y, a, h * E⟩ ∧ a ∈ w784683 D p 3 ∧ c.w662836 x y E := by
  obtain ⟨-, -, ⟨y, a, F⟩, u, k, E, o, rfl⟩ := u
  exact ⟨y, a, E, u, k, o⟩
theorem w400288 {x} (u : w588642 P c x h) (v : Eq P Q) : w588642 Q c x h :=
  let ⟨_, _, _, w, k, o⟩ := w506488 u; w373776 u.1 (v475396 (w237871 v) w) k o
theorem w583579 (u : w957932 P.y P.a y a) (v : w957932 Q.y Q.a y' a') (k : a ∈ w784683 D p 3) (r : w669257 e y a y' a') : v035323 P Q :=
  let ⟨_, u⟩ := w238254 u; let ⟨_, v⟩ := w238254 v; ⟨_, _, u, v, k, r⟩
theorem w078764 {R : Type} [CommRing R] {x x' : R →+* e.w.V} : (∀ f, e.v.ν (x' f - x f).1 < 1) ↔ w237649 x x' :=
  forall_congr' fun f => e.toLoc.v269580.symm.trans (by rw [Valuation.map_sub_swap]; rfl)
variable (D p) in
def v896959 : Prop := ∀ a ∈ w234091 D p, ∀ y, ∃ y' a', w957932 y a y' a' ∧ a' ∈ w784683 D p 3
theorem w283741 (g : ∀ a ∈ w234091 D p, (∃ N, w541669 N a) ∧ ∃ d α, Nat.Coprime d p ∧ w940399 D D d α ∧ (w342685 p α)⁻¹ * a ∈ w784683 D p 3) : v896959 D p :=
  fun a u _ => let ⟨d, _, c, v, w⟩ := (g a u).2; ⟨_, _, ⟨d, _, c, w991288 v, rfl, rfl⟩, w803080 (p := p) v ▸ w⟩
theorem w511153 (i : w605271 e.w C y) : ∃ c ∈ e.𝒜 3, ∃ x E, c.w662836 x y E := e.w369873.cover 1 y (Nat.coprime_one_left p) i
variable (h3 : 3 < p)
include h3
theorem w694001 (r : v035323 P Q) (u : w957932 P.y P.a y a) (v : w957932 Q.y Q.a y' a') (k : a ∈ w784683 D p 3) (k' : a' ∈ w784683 D p 3) :
    w669257 e y a y' a' := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  exact w669257.v475459 h3 (η := 1) r j (by rw [mul_one]; exact (w623584 s).symm.trans u) (by rw [mul_one]; exact (w623584 t).symm.trans v) k k'
theorem w178935 (r : v035323 P Q) : v035323 Q P := let ⟨_, _, s, t, j, r⟩ := r; ⟨_, _, t, s, w669257.w488808 h3 r j, w669257.symm r⟩
theorem w436521 (r : v035323 P Q) (r' : v035323 Q T) : v035323 P T := by
  obtain ⟨_, _, s, t, j, w⟩ := r'
  obtain ⟨_, _, s', -, j', -⟩ := id r
  exact ⟨_, _, s', t, j', (w694001 h3 r (w623584 s') (w623584 s) j' j).trans w⟩
theorem w208219 (n : v896959 D p) (r : v035323 P Q) (g : η ∈ w234091 D p) : v035323 (P.v475459 η) (Q.v475459 η) := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  obtain ⟨_, _, u, k⟩ := n _ (w893178 j.1 g) P'.y
  obtain ⟨_, _, v, k'⟩ := n _ (w893178 (w669257.w488808 h3 r j).1 g) Q'.y
  exact w583579 (((w623584 s).v475459 η).trans u) (((w623584 t).v475459 η).trans v) k (w669257.v475459 h3 r j u v k k')
theorem w922289 (n : v896959 D p) {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (g : a ∈ w234091 D p) (o : c.w662836 x y E) :
    ∃ c' x' h', w588642 P c' x' h' := by
  obtain ⟨_, _, ⟨d, α, cd, v, rfl, rfl⟩, k⟩ := n a g y
  obtain ⟨c', m', x', E', o'⟩ := w511153 (e.w236842 d α y v (w238020 o))
  obtain ⟨j, -, -, w⟩ := (w317807 h3 m m' cd v o o').symm
  exact ⟨c', x', h * j.map _, w373776 m' (v475396 u ⟨d, cd, α, v, rfl, rfl, by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w]⟩) k o'⟩
theorem w496615 {x x'} (u : w588642 P c x h) (n : w237649 x x') (h') : ∃ Q, v035323 P Q ∧ w588642 Q c x' h' := by
  obtain ⟨y, a, E, w, k, o⟩ := w506488 u
  obtain ⟨y', E', o'⟩ := e.w369873.all c u.1 x'
  obtain ⟨a', r⟩ := w560314 h3 (w679049 o o' n) k
  exact ⟨⟨y', a', h' * E'⟩, w583579 (w623584 w) w957932.v419109 k r, w373776 u.1 w307845 (r.w488808 h3 k) o'⟩
theorem w622779 {x x'} (u : w588642 P c x h) (r : v035323 P Q) (v : w588642 Q c' x' h') : ∃ x'' h'', w588642 Q c x'' h'' ∧ w237649 x x'' := by
  obtain ⟨y, a, E, w, k, o⟩ := w506488 u
  obtain ⟨y', a', E', w', k', o'⟩ := w506488 v
  obtain ⟨γ, g, s, -⟩ := w694001 h3 r (w623584 w) (w623584 w') k k' 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨x'', E'', w696705, n⟩ := w041507 (w815735 g o) s
  obtain ⟨j, -, rfl⟩ := e.w369873.w857745 3 3 c u.1 c' v.1 _ _ _ _ _ _ w696705 o'
  exact ⟨x'', h' * j, w373776 u.1 (by rwa [Matrix.mul_assoc]) k' w696705, n⟩
theorem w169192 {x} (u : w588642 P c x h) (r : v035323 P Q) (v : w588642 Q c x h) : Eq P Q := by
  obtain ⟨y, a, E, w, k, o⟩ := w506488 u
  obtain ⟨y', a', E', w', k', o'⟩ := w506488 v
  obtain ⟨γ, g, rfl, rfl⟩ := ((c.fr _ _ _ o).2.2 _ _).1 o'
  refine v475396 w (v475396 (w782293 g rfl (w072121 h3 fun M m c => ?_) ?_) (w237871 w'))
  · obtain ⟨γ', g', s, t⟩ := w694001 h3 r (w623584 w) (w623584 w') k k' M m c
    exact w917721 (w125699 t) (w003214 (fun _ => w367226 k) (w050328 e c g' g s))
  · rw [w743427]; exact Matrix.mul_assoc _ _ _
theorem w468591 (n : v896959 D p) (o : P.v364617) (g : η ∈ w784683 D p 3) (r : v035323 P (P.v475459 η)) : η = 1 := by
  obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
  refine w072121 h3 fun M m c => ?_
  obtain ⟨γ, g', s, t⟩ := w694001 h3 r u (u.v475459 η) k (w459576 k g) M m c
  have := w769196 (w396064.1 k.2.2) (w917721 (w125699 t) (w003214 (fun _ => w367226 k)
    (w050328 e c g' (one_mem _) (by rw [v834731]; exact s))))
  rwa [w658983, w410623, one_mul, ← mul_assoc, w994853 h3 k.1, one_mul] at this
omit h3
theorem w462014 (w644784 : w460388) (w895915 : w557007) (e : Loc p) {m : ℕ} {R : Type} [CommRing R] (t : Fin m → R) (pad : w590302 p R)
    (w368920 : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
      ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) (x : R →+* e.w.V) : ∃ x' : R →+* e.W, w237649 x (e.ι.comp x') := by
  obtain ⟨⟨-, hϖ, w382937⟩, w857491, -, -, -, -, w020667, -⟩ := w644784.2 p e
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have z : ∀ a b : e.w.V, IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ e.w.V.valuation (a - b : ℂ) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; rfl
  have s : Function.Surjective ρ := fun r => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨a, u⟩ := w020667 r
    exact ⟨a, ((z _ _).2 (e.v269580.2 u)).symm⟩
  have k : RingHom.ker ρ = Ideal.span {(p : e.W)} := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ s), w382937]
    exact congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))
  let ι := RingHom.quotientKerEquivOfSurjective s
  let ξ := ι.symm.toRingHom.comp ((IsLocalRing.residue _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (ξ (t i))
  obtain ⟨x', ⟨u, -⟩, -⟩ := w895915 p m R t pad w368920 e.W _ (k ▸ w857491.2) (k ▸ Ideal.mem_span_singleton_self _) ξ τ hτ
  exact ⟨x', fun f => (z _ _).1 (ι.symm_apply_eq.1 (RingHom.congr_fun u f).symm)⟩
omit [Fact p.Prime] in
theorem w569586 (s : w681938) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
omit [Fact p.Prime] in
theorem w692178 (e : Loc p) {c : ℕ} (l : c < p) : w476069.v364617 c e.w.V.toSubring := by
  have n : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c.factorial_ne_zero
  obtain ⟨a, b, u⟩ := Nat.isCoprime_iff_coprime.2 (e.v.hp.1.coprime_iff_not_dvd.2 fun t => l.not_ge (e.v.hp.1.dvd_factorial.1 t))
  refine ⟨_, (e.w.V.valuation_le_one_iff _).1 ?_, inv_mul_cancel₀ n⟩
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n), ← not_lt]
  intro t
  have i : ∀ (a : ℤ) (z : ℂ), e.w.V.valuation z < 1 → e.w.V.valuation (a * z) < 1 := fun a z w => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((e.w.V.valuation_le_one_iff _).2 (intCast_mem _ a)) zero_le' w
  have := Valuation.map_add_lt _ (i a _ e.w.lt) (i b _ t)
  rw [show (a * p + b * c.factorial : ℂ) = 1 by exact_mod_cast u, map_one] at this
  exact lt_irrefl _ this
theorem v040221 (grp : w993993) (w303724 : w238941) (w644784 : w460388) (w895915 : w557007) (w213413 : w183076) (fb : w920562) (w451289 : w476069.w776871) : w883958 := fun D C g w996693 => by
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  obtain ⟨c2, -, w303724⟩ := w303724 D C g w996693
  obtain ⟨w915672, -, w213413⟩ := w213413 D C g w996693
  obtain ⟨w905775, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨w383179, -, w451289⟩ := w451289 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + w915672 + w905775 + w383179 + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨w979360, G2, w792351, -⟩ := grp p e he (by omega)
  replace w303724 := w303724 p e he (by omega)
  replace w213413 := w213413 p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := w283741 w792351
  refine ⟨fun P o => ?_, fun P Q => ⟨w237871, fun r => ⟨w178935 h3 r, fun T t => t.elim (w436521 h3 r) fun t => ?_,
    fun η => w208219 h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => w496615 h3 u (w078764.1 t),
      fun Q => w169192 h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := w511153 (u.w583643 o.1)
    obtain ⟨F, v⟩ := w463005 (P := (⟨y, a, (1 : w427199 e.s.N ℂ) * E⟩ : w300491 e)) u
    have t := w373776 m v k w
    refine ⟨w583579 u u k (w669257.v419109 (u.w583643 o.1)), ⟨F, c, x, t⟩, ?_, fun η => w468591 h3 n o⟩
    obtain ⟨x', w733626⟩ := w462014 w644784 w895915 e.toLoc c.t ⟨c.w589363, c.w619158⟩ c.w368920 x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := w496615 h3 t w733626 ((1 : w427199 e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := w213413 3 c m
    obtain ⟨-, w857491, -, w384715, -⟩ := w644784.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ v387606 (by omega) (w569586 _) _ _ _ (ok φ l).1 _ e.w836620 x' w857491 w384715
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((w237790 p e.H e.μ e.W * g).map e.W.subtype)⁻¹, w583579 (w623584 s :) (w623584 s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, w237790, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, v475396 (w237871 t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := w506488 u
    exact w922289 h3 n u.1 (w344974 w η) (w893178 k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := w622779 h3 u r v
    exact ⟨x'', h'', s, w078764.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := w506488 u
  obtain ⟨y', a', E', w', k', o'⟩ := w506488 v
  obtain ⟨d, cd, α, hk, (rfl : y' = v159054 α y), (rfl : a' = w342685 p α * (a * η)), f⟩ := v475396 (w237871 (w344974 w η)) w'
  obtain ⟨j, -, fl, t⟩ := w317807 h3 u.1 v.1 cd hk o o'
  have w492569 : ∀ k ∈ w784683 D p 3, k ∈ e.w611110 := fun k u => ⟨1, 1, k, u, w150567, by rw [w410623, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [w501138, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (w979360 e.w611110 (.inl (.inr rfl))).2
  have s := (I _ (w492569 a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, w857745⟩ := (I _ (w492569 _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, w282462 h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := w857745 c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := w303724 _ _ (w138600 (w991288 hk₀) hk) (by rwa [w439922, f₀, ← mul_assoc, w753809 hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.w369873.w857745 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (w451289 ⊤ ℂ e.w.V (w692178 e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    w458016 o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [w458016 o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← w728465,
        ← mul_assoc, w518282 hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)

end w581521.w380013.A
