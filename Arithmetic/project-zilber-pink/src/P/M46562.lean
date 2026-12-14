import P.M13937
import P.M49448

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w662836
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846
open w933418 (w940399 v159054 v083616 Over w846758 w277309)
variable {p d N M M' : ℕ} [Fact p.Prime] {D : w063846} {𝒞 : D.v410370} {α α' β β' : w427199 D.n ℚ} {e : w579524 D 𝒞 p} {E E' Z Z' : w387038 e}
  {y : w295602 D.n ℝ} {b : w873598 e (3 * M)} {b' : w873598 e (3 * M')} {n n' : w397618 e} {x : ℂ}
theorem w535553 : v667774 e.w E E' → w287700 e.w.V E E' := fun ⟨_, u, _, r⟩ => r ▸ w501240 (f := e.w.V.subtype) (fun w => w.2) u
theorem w369753 : w161820 e N α y → w940399 D D (p ^ (2 * N)) α ∧ w933418.w605271 e.w 𝒞 y ∧ w342685 p α ∈ w784683 D p 3 :=
  fun ⟨v, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, o, _⟩ => ⟨h, w238020 o, w295128 h v⟩
theorem w190659 (γ : w476069.w161820 e.H e.W) : n ∈ v885827 p e.H e.μ e.w836620 N → ∃ m, n * m = (p : e.W) ^ (4 * N) • 1 ∧ m * n = (p : e.W) ^ (4 * N) • 1 := by
  rintro ⟨ν, g, ⟨h, -⟩, l, rfl⟩
  obtain ⟨g', -, a, b⟩ := γ.w086024 h
  obtain ⟨r, k⟩ : ∃ r, w225860 p e.H e.μ N ν e.W * diagonal r = (p : e.W) ^ (4 * N) • 1 := ⟨_, by
    rw [w225860, diagonal_mul_diagonal, smul_one_eq_diagonal]
    refine congrArg diagonal (funext fun i => pow_mul_pow_sub _ (Int.toNat_le.2 ?_))
    have := abs_le.1 (l i)
    have := mul_le_mul_of_nonneg_left (abs_le.1 (w725154 e.tow681938 i)).1 (Int.natCast_nonneg N)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    omega⟩
  exact ⟨g' * diagonal r, by rw [mul_assoc, ← mul_assoc g, a, one_mul, k], by
    rw [mul_assoc, ← mul_assoc _ _ g, w225860, commute_diagonal, ← w225860, k, smul_mul_assoc, one_mul, mul_smul_comm, b]⟩
theorem w263344 (w : w590302 p e.W) {m g ε : w397618 e} (h : m * n = (p : e.W) ^ (4 * N) • 1) (u : IsUnit g) (c : w686899 p (4 * N + 1) g ε) :
    ∃ k, IsUnit k ∧ n * ε = k * (n * g) := by
  choose r k using fun i j => Ideal.mem_span_singleton.1 (c i j)
  obtain ⟨g', a⟩ := u.exists_left_inv
  refine ⟨1 - (p : e.W) • (n * of r * g' * m), (isUnit_iff_isUnit_det _).2 (w324479 w.2 isUnit_one (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq.1 ?_))), ?_⟩
  · rw [RingHom.map_det, map_sub, map_one, map_one, show (Ideal.Quotient.mk _).mapMatrix ((p : e.W) • _) = 0 from Matrix.ext fun _ _ =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)), sub_zero, det_one]
  · rw [sub_mul, one_mul, smul_mul_assoc, mul_assoc _ m, ← mul_assoc m, h, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', a, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub, ← show g - ε = _ • of r from Matrix.ext k, sub_sub_cancel]
theorem w618620 {m m' : w397618 e} (h : n * m = (p : e.W) ^ N • 1) (h' : n' * m' = (p : e.W) ^ N • 1) (r : w287700 e.w.V (w364621 e n) (w364621 e n')) :
    ∃ g, IsUnit g ∧ n' = g * n := by
  have t : ∀ {n n' m : w397618 e} {k}, n * m = (p : e.W) ^ N • 1 → w231743 e.w.V k → w364621 e n' = k * w364621 e n → ∃ G, w364621 e G = k := fun {n n' m k} h u r => by
    have : k = ((p : ℂ) ^ N)⁻¹ • w364621 e (n' * m) := by
      rw [w014189, r, mul_assoc, ← w014189, h, w714016, w243675, mul_smul_comm, mul_one, inv_smul_smul₀ (v918797 N)]
    exact ⟨of fun i j => ⟨⟨k i j, this ▸ mul_mem (inv_mem (pow_mem (natCast_mem e.K p) N)) ((n' * m) i j).1.2⟩, u i j⟩, rfl⟩
  obtain ⟨k, k', u, u', i, r⟩ := r
  obtain ⟨G', rfl⟩ := t h' u' (n' := n) (by rw [r, ← mul_assoc, i, one_mul])
  obtain ⟨G, rfl⟩ := t h u r
  rw [← w014189] at i r
  exact ⟨G, .of_mul_eq_one G' (mul_eq_one_comm.1 (w663732 (i.trans w243675.symm))), w663732 r⟩
variable (x α Z) in
def w230289 : Prop := ∃ β, v747052 D p β ∧ ∃ M, M.Coprime p ∧ ∃ b ∈ e.𝒜 (3 * M), ∃ ξ E, b.w662836 ξ (v159054 (β * α) D.y₀) E ∧
  w287700 e.w.V Z (x • (E * v083616 (β * α)))
theorem w230289.v376620 (k : v747052 D p β) : w230289 (β * α) Z x → w230289 α Z x := fun ⟨_, k', r⟩ => ⟨_, w808056 k' k, by rwa [mul_assoc]⟩
section
variable (h3 : 3 < p) (up : w933418.w335341 e.𝒜)
include h3 up
theorem w526934 (c : M.Coprime p) (m : b ∈ e.𝒜 _) {ξ} (o : b.w662836 ξ y E) : ∃ a ∈ e.𝒜 3, ∃ x E', a.w662836 x y E' ∧ w287700 e.w.V E E' := by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  have t := w221738 y
  obtain ⟨a, w845128, x, E', u⟩ := e.w369873.cover 1 y (Nat.coprime_one_left p) (w238020 o)
  obtain ⟨a', ma', x', η, g, ⟨F, u'⟩, rfl, w⟩ := up _ M l c a w845128 x y E' u
  obtain ⟨f, -, ψ, ψ', j, j', ζ, v, v', rfl, rfl, F'', u''⟩ := e.w369873.meet _ a' ma' b m x' ξ y F E u' o
  have A := w884595 h3 l l v u'' (t.symm ▸ u')
  have B := w884595 h3 l l v' u'' (t.symm ▸ o)
  have B' := w884595 h3 l dvd_rfl w u' (t.symm ▸ u)
  rw [w501138, Matrix.mul_one] at A B B'
  exact ⟨a, w845128, _, E', u, (w535553 B).symm.trans ((w535553 A).trans (w535553 B'))⟩
theorem w230289.w145165 : w230289 α Z x → w230289 α Z' x → w287700 e.w.V Z Z' := by
  rintro ⟨β, k, M, c, b, m, ξ, E, o, r⟩ ⟨β', k', M', c', b', m', w005195, E', o', r'⟩
  obtain ⟨a, w845128, _, F, u, s⟩ := w526934 h3 up c m o
  obtain ⟨a', ma', _, F', u', s'⟩ := w526934 h3 up c' m' o'
  obtain ⟨d, cd, h⟩ := w808056 k' (w116634 k)
  have q : β' * β⁻¹ * (β * α) = β' * α := by rw [mul_assoc, ← mul_assoc _ β, w840396 k.choose_spec.2, one_mul]
  have := (s.trans ((w535553 (w317807 h3 w845128 ma' cd h u (by rwa [← w354353, q]))).trans (s'.symm.mul _))).mul (v083616 (β * α))
  rw [Matrix.mul_assoc, ← w728465, q] at this
  exact (r.trans (this.smul x)).trans r'.symm
end
def w975152 : Prop := w632955 fun {D _ p _} e _ => (∀ N α y β β' α', w161820 e N α y → v747052 D p β → v747052 D p β' → α' * β = β' * α →
    w940399 D D (p ^ (2 * N)) α' → w933418.Eqv p 3 α' 1 → w161820 e N α' (v159054 β y)) ∧
  ∀ N α β y, w161820 e N α (v159054 β y) → v747052 D p β → ∃ β' α₀, v747052 D p β' ∧ β' * α₀ = α * β ∧ w161820 e N α₀ y
theorem w902978 (w684822 : w033972) (gp : w993993) : w975152 := w722487 w684822 <| w722487 gp <| w220504 fun D C p _ e _ h3 _ gp _ w684822 => by
  refine (fun h k => ⟨h, k h⟩ : _ → (_ → _) → _) (fun N α y β β' α' g k k' q h v => ?_) fun t N α β y g k => ?_
  · have c := Nat.coprime_one_left p
    have i := e.w236842 _ _ _ k.choose_spec.2 (w369753 g).2.1
    obtain ⟨a, m, ξ, E, o⟩ := e.w369873.cover 1 _ c i
    obtain ⟨a', m', w005195, E', o'⟩ := e.w369873.cover 1 _ c (e.w236842 _ _ _ h i)
    obtain ⟨U, x, x', Γ, f, z, s, rfl, rfl, t⟩ := w684822 N α y β β' α' g k k' q h 1 c a m a' m' ξ w005195 E E' o o'
    exact ⟨v, 1, c, a, m, a', m', U, x, x', Γ, f, z, s, t⟩
  have h := (w369753 g).1
  have b := k.choose_spec.2
  obtain ⟨-, d, β', c, b', u⟩ := gp.2.2.1 _ (w803180 (w138600 h b))
  have k' : v747052 D p β' := ⟨d, c, b'⟩
  rw [w803080 b', ← w439922] at u
  have := t N α _ _ _ (β'⁻¹ * (α * β)) g (w116634 k) (w116634 k') (by rw [mul_assoc, mul_assoc, w518282 b, mul_one])
    (w356084 e.w (w138600 (w991288 b') (w138600 h b)) u (by
      rw [w728465, w728465, ← mul_smul_comm, ← smul_mul_assoc]
      exact (w810347 _ (w116634 k')).mul ((w462474 _ h).mul (w810347 _ k))) (by
      rw [inv_eq_right_inv (w476069.v011509.w962140 (w840396 b') (w476069.v011509.w962140 (w518282 h) (w518282 b))), w728465, w728465, ← smul_mul_assoc, ← mul_smul_comm]
      exact ((w810347 _ (w116634 k)).mul (w462474 _ (w991288 h))).mul (w810347 _ k'))) (w557443 three_pos (by rw [w410623]; exact u.2.1))
  rw [← w354353, w840396 b, w221738] at this
  exact ⟨β', _, k', by rw [← mul_assoc, w518282 b', one_mul], this⟩
def w564580 : Prop := w632955 fun {D _ p _} e _ => ∀ N E₀, w816339 e E₀ → ∀ n ∈ v885827 p e.H e.μ e.w836620 N,
  ∃ α, w161820 e N α D.y₀ ∧ w230289 α (w364621 e n * E₀) (p ^ (2 * N))
theorem w020667 (w : w460388) (w410163 : w842124) (w292559 : w183076) (cn : w943314) (nb : w375998) (w583643 : w189954) (ge : w802107) (w357546 : w610366) (tr : w975152) : w564580 :=
  w722487 w292559 <| w722487 (toE (toP cn)) <| w722487 nb <| w722487 w583643 <| w722487 ge <| w722487 w357546 <| w722487 tr <| w722487 (toE (toP w320304)) <|
    w220504 fun D C p _ e _ h3 _ K _ tr _ w357546 _ ge _ w583643 _ nb _ cn _ w292559 N E₀ w022064 n hn => by
  have c := Nat.coprime_one_left p
  have W := w788783 w e.toLoc
  obtain ⟨-, w857491, -, w811440, -⟩ := w.2 p e.toLoc
  obtain ⟨-, -, -, ⟨i, ch, -⟩, -⟩ := e.w883369.w602365.2
  obtain ⟨a₀, m₀, w545084, F, w737203⟩ := e.w369873.cover 1 _ c ⟨i, ch⟩
  obtain ⟨φ₀, l₀⟩ := (w292559 _ a₀ m₀).1
  have t := (w221738 D.y₀).symm
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨F', o⟩, -, l, fl⟩ := e.w369873.can _ a₀ m₀ φ₀ w545084 _ F l₀ w737203 (e.w369873.hs _ a₀ m₀ φ₀ 1 1 w545084 F l₀ c w150567 (t ▸ w737203))
  have ok := ((w292559 _ a m).2 φ l).1
  obtain ⟨x₀, -, rfl, -⟩ := w022064.2 1 c a m 1 ξ F' w028418 (t ▸ o)
  obtain ⟨-, ⟨U, x, n1, w570428⟩, w074350⟩ := nb 1 c a m
  obtain ⟨y, -⟩ := w570428 e.W (.id _) x₀ w857491.2 ⟨_, _, _, o, fun c _ => ⟨_, rfl, rfl⟩⟩
  obtain ⟨J, I, π, ⟨h1, h2, -, h4⟩, -, -⟩ := (w074350 U x n1).2.2 φ (4 * N + 1) l (w303627 x ▸ (w685102 (w725154 e.tow681938) a.w589363 ok.wn fun i j h =>
    fl i j (by
      have := e.hH.2.2 i
      have := e.hH.2.2 j
      rw [Fin.lt_def]
      omega)).map x)
  have pt : ∀ {V : w110935 e} {𝒪}, V.w962158 𝒪 → ¬ (p : V.S) ∣ 1 → ∃ z, z ∈ 𝒪 := fun h k => by_contra fun q => k (h 1 fun z _ o => (q ⟨z, o⟩).elim)
  have w951349 : ∀ {A : Type} [CommRing A], (w584435 p A).IsPrime → ¬ (p : A) ∣ 1 := fun h k =>
    h.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 k))
  obtain ⟨z₀, -⟩ := pt (w410163 p _ _ J W).2.2.2.1 fun k => w951349 W.2.2.1.isPrime (map_one y ▸ w669836 y (h4 1 (by rwa [map_one])))
  obtain ⟨V₀, π₀, -, g1, g2, -⟩ := v387518 W w410163 w857491.2 W.2.2.1.isPrime z₀
  have pl := fun U I => ((cn _ _ _ ok e.W rfl e.w836620 U W w811440).2 (4 * N + 1) I).1
  obtain ⟨I₀, -, w674330, -⟩ := pl J I V₀ π₀ g1
  obtain ⟨a', κ, V, π', x', g, ⟨m', w655860, s1, s2, fa⟩, w293545⟩ := ge N 1 c a m V₀ φ I₀ l (by rw [w674330, h2]; exact (n1.pull h1).pull g1) g2 n hn
  obtain ⟨I₁, -, w630743, w367541, -⟩ := pl V₀ I₀ V π' s1
  rw [← w630743, ← w367541] at fa
  obtain ⟨z, s, β, E, ε, w383048, v, rfl, cp⟩ := pt (w583643 _ E₀ w022064 1 c a m V φ I₁ l fa.nb.1 1 ⟨one_mem _, map_one e.w836620.mapMatrix⟩) (w951349 w293545)
  obtain ⟨α, y, -, t⟩ := (w357546 1 c a m a' m' N κ V _ x' _ fa).2.2.2.2.1 _ (w694380 s)
  obtain ⟨γ, -, t⟩ := w647257 (fun _ => w367226 w655860) t v
  obtain ⟨-, t2, E₁, E', v₁, v₂, q⟩ := id t
  obtain ⟨β', α₀, k', r, w113447⟩ := tr.2 N _ β _
    ⟨w410531 dvd_rfl w655860 t, 1, c, a, m, a', m', V, _, x', _, fa.v694194 (w125699 t2), z, s, w676120 (w125699 t2) t⟩ w383048
  refine ⟨α₀, w113447, β', k', 1, c, a', m', _, E', by rwa [r, w354353], ?_⟩
  obtain ⟨n', -, a1⟩ := w190659 (K _ e.W (w144888 e.w e.K.subtype)).1 hn
  obtain ⟨k, u, a2⟩ := w263344 w857491 a1 (I₁.fr.1.1.1.map z.mapMatrix) cp
  rw [one_mul] at a2
  change _ = w364621 e (Matrix.map _ z) * E₁ at q
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, s, w823089 h3 dvd_rfl v₁ v, mul_assoc, w014189, Matrix.mul_assoc] at q
  rw [r, w728465 _ β, ← Matrix.mul_assoc E', ← Matrix.smul_mul, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc (w364621 e n), ← w014189, a2, w014189 k,
    Matrix.mul_assoc (w364621 e k)]
  exact ((w092969 u).symm.trans (w092969 (s2.1.map z.mapMatrix))).mul _

theorem w177947 (w : w460388) (w733344 : w829697) (w022064 : w767177) (w779923 : w681509) (up : w242234) (tr : w975152) (w592866 : w564580) : w018890 :=
  w722487 (toE w733344) <| w722487 w022064 <| w722487 w779923 <| w722487 up <| w722487 tr <| w722487 w592866 <| w722487 (toE (toP w320304)) <|
    w220504 fun D C p _ e _ h3 _ K _ w592866 _ tr _ up _ w779923 _ ⟨E₀, w022064⟩ _ w733344 N β w383048 => by
  obtain ⟨-, w857491, -⟩ := w.2 p e.toLoc
  obtain ⟨g1, s, sl, g2⟩ := w733344 N
  choose! A A1 A2 using w592866 N E₀ w022064
  obtain ⟨F, t, ht, f, rfl⟩ := w022064.1
  obtain ⟨S, hS⟩ := f.sec
  obtain ⟨t', -, tt⟩ := w476069.v011509.w296321 ht
  have w233073 : ∀ n ∈ s, ∀ n' ∈ s, w287700 e.w.V (w364621 e n * (t * w364621 e F)) (w364621 e n' * (t * w364621 e F)) → n = n' := fun n a n' a' r => by
    have := (r.mul (w364621 e S)).mul t'
    simp only [Matrix.mul_assoc _ _ (w364621 e S), v208596 hS, mul_one, mul_assoc, tt] at this
    obtain ⟨_, b, -⟩ := w190659 (K _ e.W (w144888 e.w e.K.subtype)).1 (sl a)
    obtain ⟨_, b', -⟩ := w190659 (K _ e.W (w144888 e.w e.K.subtype)).1 (sl a')
    exact (g2 n' (sl a')).unique ⟨a, w618620 b b' this⟩ ⟨a', 1, isUnit_one, (one_mul _).symm⟩
  have w222901 : ∀ {x Z}, x ∈ v885827 p e.H e.μ e.w836620 N → w287700 e.w.V (w364621 e x * w364621 e F) Z → ∃ n : s, w287700 e.w.V (w364621 e n.1 * w364621 e F) Z := fun a r => by
    obtain ⟨n, ⟨b, g, u, rfl⟩, -⟩ := g2 _ a
    rw [w014189, Matrix.mul_assoc] at r
    exact ⟨⟨n, b⟩, (w092969 u).trans r⟩
  have B : ∀ α, w161820 e N α D.y₀ → ∃ n : s, w287700 e.w.V (w364621 e n.1 * w364621 e F) ((p : ℂ) ^ (2 * N) • (w364621 e F * v083616 α)) := fun α g => by
    obtain ⟨-, h1, j, w271445, h2⟩ := w779923 N α g
    obtain ⟨Γ, a, b, r⟩ := v807956 hS f w857491 (K _ _ (w144888 e.w _)).2 (w369753 g).1 h1 w271445 h2
    obtain ⟨x, c, k, u, q⟩ := g1 Γ a fun i j => by rw [b, sub_self]; exact zero_mem _
    rw [q, w014189, Matrix.mul_assoc] at r
    exact w222901 c ((w092969 u.1).trans r)
  choose φ hφ using fun n : s => B _ (A1 n (sl n.2))
  have w842588 : ∀ {d α} (n : s), w940399 D D d α → w846758 e.w D α → w342685 p α ∈ w784683 D p 3 →
      w287700 e.w.V (w364621 e (φ n).1 * w364621 e F) ((p : ℂ) ^ (2 * N) • (w364621 e F * v083616 α)) → ∃ γ ∈ D.w499190 3, α = w430843 γ * A n := fun n h o k r =>
    have g := A1 n (sl n.2)
    inj hS f h3 (w369753 g).1 h (w779923 N _ g).1 o (w369753 g).2.2 k (.v745273 (v918797 _) ((hφ n).symm.trans r))
  have sj : Function.Surjective φ := Finite.surjective_of_injective fun n n' q => by
    have g := A1 n' (sl n'.2)
    obtain ⟨γ, m, z⟩ := w842588 n (w369753 g).1 (w779923 N _ g).1 (w369753 g).2.2 (q ▸ hφ n')
    exact Subtype.ext (w233073 _ n.2 _ n'.2 ((A2 n (sl n.2)).w145165 h3 up (.v376620 (w785371 m) (z ▸ A2 n' (sl n'.2)))))
  refine ⟨fun α ⟨d, β₁, β', τ, h, cd, hb, hb', y, w802905, w538570, w179563, w413218, w225275⟩ k v => ?_, fun α α' g g' M c b m M' c' b' m' ξ w005195 E E' k o o' u q => ?_⟩
  · obtain ⟨q, ν, r, hr, l, z⟩ := f.ty1 N τ ⟨h, w802905, w538570, w179563, w413218⟩
    have w749756 := w285142 f.del.1 f.del.2 N
    obtain ⟨n, a⟩ := w222901 (x := r * w225860 p e.H e.μ N ν e.W) ⟨ν, r, ⟨w476069.w202949 hr.1, hr.2⟩, l, by
      obtain ⟨r, rfl⟩ := w300525 hr.1
      exact commute_diagonal _ _⟩ .v419109
    obtain ⟨n, rfl⟩ := sj n
    obtain ⟨γ, m, i⟩ := w842588 n (w138600 w538570 w749756.1) (w623946 w749756.1 q w749756.2) (w439922 τ _ ▸ w459576 (w295128 w538570 w802905.2.2.1) (N.rec
      (by rw [pow_zero, w410623]; exact w932978) fun N ih => by
        rw [pow_succ, w439922]; exact w459576 ih (w295128 e.w883369.w698839.1.choose_spec e.w883369.w698839.2.2.1))) (by rwa [z, w014189 _ F])
    exact y ▸ tr.1 N _ _ β₁ _ α (A1 n (sl n.2)) ⟨d, cd, hb⟩ (w808056 ⟨d, cd, hb'⟩ (w785371 m)) (by rw [w225275, i, mul_assoc]) k v
  have T : ∀ {α M} {b : w873598 e (3 * M)} {ξ E}, w161820 e N α (w933418.v159054 β D.y₀) → M.Coprime p → b ∈ e.𝒜 _ → b.w662836 ξ (w933418.v159054 α (w933418.v159054 β D.y₀)) E →
      ∃ n ∈ s, ∃ β', v747052 D p β' ∧ β' * A n = α * β ∧ w287700 e.w.V (w364621 e n * (t * w364621 e F)) ((p : ℂ) ^ (2 * N) • (E * v083616 α * v083616 β)) :=
    fun {α M b ξ E} g c m o => by
      obtain ⟨β', α₀, k', r, g⟩ := tr.2 N α β _ g w383048
      obtain ⟨n, a⟩ := B _ g
      obtain ⟨n, rfl⟩ := sj n
      obtain ⟨γ, l, rfl⟩ := w842588 n (w369753 g).1 (w779923 N _ g).1 (w369753 g).2.2 a
      rw [← mul_assoc] at r
      have k := w808056 k' (w785371 l)
      exact ⟨n, n.2, _, k, r, (A2 n (sl n.2)).w145165 h3 up ⟨_, k, M, c, b, m, ξ, E, by rwa [r, w354353], by
        rw [r, w728465, Matrix.mul_assoc]; exact .v419109⟩⟩
  obtain ⟨n, a, β₁, k₁, r₁, s₁⟩ := T g c m o
  obtain ⟨n', a', β₂, k₂, r₂, s₂⟩ := T g' c' m' o'
  rw [q, Matrix.mul_assoc _ E] at s₂
  obtain rfl := w233073 n a n' a' ((s₁.trans (((w501240 (f := e.w.V.subtype) (fun w => w.2) u).mul _).smul _)).trans s₂.symm)
  have h := (w369753 g).1
  have z : β₂ * β₁⁻¹ = α' * α⁻¹ := by
    rw [← mul_one (β₂ * β₁⁻¹), ← w476069.v011509.w962140 (w518282 h) (w518282 w383048.choose_spec.2), ← r₁, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc β₂,
      w840396 k₁.choose_spec.2, mul_one, r₂, mul_assoc α', w518282 w383048.choose_spec.2, mul_one]
  obtain ⟨d, cd, i⟩ := w808056 k₂ (w116634 k₁)
  obtain ⟨γ, l, y⟩ := w728312 i cd three_pos (w915672 h3) (by rw [z, w439922, ← w803080 h]; exact w459576 (w369753 g').2.2 (w520097 h3 (w369753 g).2.2))
  exact ⟨γ, l, (by rw [← y, z, mul_assoc, w840396 h, mul_one] : α' = w430843 γ * α)⟩
theorem v122109 (w : w460388) (w410163 : w842124) (w292559 : w183076) (gp : w993993) (cn : w943314) (w733344 : w829697) (up : w242234) (nb : w375998) (w022064 : w767177) (w583643 : w189954) (w357546 : w610366)
    (ge : w802107) (w684822 : w033972) (w779923 : w681509) : w018890 := w177947 w w733344 w022064 w779923 up (w902978 w684822 gp) (w020667 w w410163 w292559 cn nb w583643 ge w357546 (w902978 w684822 gp))

end w581521.w556393.w662836
