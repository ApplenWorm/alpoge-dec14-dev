import P.M71532
import P.M11612

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w101995
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846
open w933418 (w940399 v159054 v083616 w846758 w253276 w263970)

theorem w049946 {n : ℕ} {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A] {x : R →+* A} {x' : R' →+* A} {φ φ' σ} {G G'} {Γ : w427199 n A}
    (h : x.comp φ = RingHom.comp σ x) (h' : x'.comp φ' = σ.comp x') (c : w697109 σ (G.map x) (G'.map x') Γ) (j : ℕ) :
    (w072818 φ' G' j).map x' * Γ = Γ.map (σ ^ j : A →+* A) * (w072818 φ G j).map x := by
  induction j with
  | zero => simp [w072818, v881710]
  | succ j ih =>
    have u : ∀ g : w427199 n R, (g.map φ).map x = (g.map x).map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h _
    have u' : ∀ g : w427199 n R', (g.map φ').map x' = (g.map x').map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h' _
    rw [w072818, w072818, Matrix.map_mul, Matrix.map_mul, u, u', mul_assoc, c, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, mul_assoc, pow_succ']
    rfl
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L N d k : ℕ} {α β : w427199 D.n ℚ} {y y' : w295602 D.n ℝ} {E E' : w387038 e}
  {κ κ' : w427199 D.n (w119390 p)}
theorem w356084 (h : w940399 D D (d * p ^ k) α) (c : d.Coprime p) (u : ∀ q, w153377 q 1 (w342685 p α)) (u' : ∀ q, w153377 q 1 (w342685 p α⁻¹)) : w940399 D D (p ^ k) α := by
  have t : ∀ α : w427199 D.n ℚ, (∃ A, w692049.w277309 A = ((d * p ^ k : ℕ) : ℚ) • α) → (∀ q, w153377 q 1 (w342685 p α)) → ∃ A, w692049.w277309 A = ((p ^ k : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => w912447.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ k : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (Nat.pos_of_mul_pos_left (w708056 c)).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine w454609 (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (w968726 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := w991203.1 h
  exact w991203.2 ⟨pow_pos v387606.pos k, h1, h2, h3, t _ h4 u, t _ h5 u'⟩
theorem w382937 {a : e.w.V} (h : IsUnit a) : 1 ≤ e.v.ν a.1 := by
  obtain ⟨u, h⟩ := h.exists_right_inv
  have := congrArg (fun z : e.w.V => e.v.ν z.1) h
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.w285451 _).1 u.2)
theorem w730162 {a : w873598 e L} {ξ} (h : a.w662836 ξ y E) (h' : a.w662836 ξ y' E') : ∃ γ ∈ D.w499190 L, E' * v083616 (w430843 γ) = E :=
  let ⟨γ, g, _, u⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'; ⟨γ, g, w743427 γ ▸ u⟩
theorem w344415 {A : Type} [CommRing A] (G : w427199 e.s.N A) : w644965 e.H e.μ G = (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    show _ ↔ _ = 2
    omega) (of fun i j : {c // e.s.w c = 2} => G i.1 j.1)
theorem w506623 (N : ℕ) : w342685 p (e.δ ^ N) ∈ w784683 D p 3 := by
  induction N with
  | zero => rw [pow_zero, w410623]; exact w932978
  | succ N u => rw [pow_succ, w439922]; exact w459576 u (e.w883369.w698839.1.elim fun _ h => w295128 h e.w883369.w698839.2.2.1)
theorem w367727 (N : ℕ) : v159054 (e.δ ^ N) D.y₀ = D.y₀ := by
  induction N with
  | zero => exact w221738 _
  | succ N u => rw [pow_succ, w354353, w578470 e.w883369.w698839.2.1, u]
variable (e) in
abbrev v722287 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem w932148 (n : ℕ) (w) : v722287 e ((e.w836620 ^ n) w) = (e.v.σ.toRingHom ^ n) (v722287 e w) :=
  RingHom.congr_fun (w536098 (x := v722287 e) (φ := e.w836620) (σ := e.v.σ.toRingHom) (RingHom.ext fun w => e.hK.1 w.1) n) w
section
variable {a a' : w873598 e L} {ξ w005195 Γ}
theorem w465831 (w597550 : w581521.E.w102596 D) (o : a.w662836 ξ y E) (h : (p : ℂ) ^ k • (E * v083616 α) = (p : ℂ) ^ k • (E * v083616 β)) : α = β := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => congrFun (w597550 (fun i => (α - β) i j) fun y' m => funext fun r => ?_) i)
  have := ((a.fr _ _ _ o).2.1.2.2.1 (v337716 (w729349 fun i => (α - β) i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, mul_apply, v337716, w729349, mul_sub, sub_eq_zero] using congrFun₂ (smul_right_injective _ (v918797 (K := ℂ) (p := p) k) h) r j) y' m
  rw [w046811, w581521.L.w108612] at this
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ r).trans (congrFun this r))
theorem v321794 (w597550 : w581521.E.w102596 D) (t : w279396 e N a a' κ α y ξ w005195 Γ) (t' : w279396 e N a a' κ' β y' ξ w005195 Γ) (o : w846758 e.w D β) : w846758 e.w D α := by
  obtain ⟨-, -, E, E', u, u', t⟩ := t
  obtain ⟨h, -, F, F', v, v', t'⟩ := t'
  obtain ⟨γ, g, rfl⟩ := w730162 u v
  obtain ⟨γ', g', rfl⟩ := w730162 v' u'
  rw [w465831 (α := α) (β := w430843 γ' * β * w430843 γ) (k := 2 * N) w597550 u' (by
    rw [t, ← Matrix.mul_assoc, ← t', w728465, w728465, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])]
  exact w623946 (w316940 g) (w623946 h (w684272 ⟨1, Nat.coprime_one_left p, w316940 g'⟩) o) (w684272 ⟨1, Nat.coprime_one_left p, w316940 g⟩)
variable (w644784 : w460388) {φ : a.R →+* a.R} (l : w933418.Lift a φ) {x : a.R →+* e.W}
include w644784 l
theorem w046201 (K : w990750.w613442 p e.H e.μ ⊤) (m : a ∈ e.𝒜 L) (f : w933418.w925180 (e.Φ a φ)) (h : ∀ G, w394300 e a e.w836620 x G → w925180 e.H e.μ G) :
    x.comp φ = e.w836620.comp x ∧ w394300 e a e.w836620 x ((e.Φ a φ).map x) := by
  obtain ⟨-, P, -, w492604, -⟩ := w644784.2 p e.toLoc
  have o := w990750.w219399 e m l
  have d := w990750.w612098 K.hp.1 K.hp.2 P
  have q := w990750.w939979 (x := x) l w492604
  obtain ⟨⟨Y, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d q
  obtain ⟨g, w412269, eg⟩ := o.wn
  have r := K.w199536 o d q t (w304167 (w384863 (v687841.1 f) x) (by
    rw [show e.Φ a φ = _ from eg, Matrix.map_mul, w449680, det_mul, w237790, det_diagonal]
    exact (IsRegular.prod fun _ _ => P.1.pow _).mul (w433939 (w179757 w412269 x)).isRegular) (h _ ⟨φ, l, Y, t, rfl⟩))
  exact ⟨r, φ, l, 1, r ▸ K.v122109 o d _, (one_mul _).symm⟩
theorem w968583 (h : x.comp φ = e.w836620.comp x) : ∃ n, 0 < n ∧ ∀ r, (e.w836620 ^ n) (x r) = x r := by
  obtain ⟨-, P, -, -, w723868, -⟩ := w644784.2 p e.toLoc
  obtain ⟨f, w368920, -⟩ := a.w368920
  obtain ⟨n, n0, u⟩ := w785716 _ (w584435 p e.W) f w368920 x (w568236.v011502 x) e.w836620 (w568236.v011502 _) fun w => by
    obtain ⟨b, hb, l⟩ := (e.hK.2 w.1.1).1 w.1.2 1 one_pos
    obtain ⟨n, n0, hn⟩ := w955839 e.v.σ.toRingHom v387606 hb
    have ν : ∀ n c, e.v.ν ((e.v.σ.toRingHom ^ n) c) = e.v.ν c := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n u => exact fun c => pow_succ e.v.σ.toRingHom n ▸ (u _).trans (e.v.fr c).1
    refine ⟨n, n0, by_contra fun k => (w382937 ((w113031 P (w788783 w644784 _).2.2.1 (mt Ideal.mem_span_singleton.2 k)).map e.ι)).not_gt ?_⟩
    show e.v.ν (v722287 e _) < 1
    rw [map_sub, w932148, ← sub_add_sub_cancel _ b]
    nth_rw 1 [← hn]
    exact (e.v.w173738 _ _).trans_lt (max_lt (by rwa [← map_sub, ν]) (by rwa [e.v.ν.map_sub]))
  have := P.2
  exact ⟨n, n0, RingHom.congr_fun (w199536 v387606 w723868 l (x := (e.w836620 ^ n).comp x) (by
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← RingHom.mul_def, ← RingHom.mul_def, pow_mul_comm']) h
    fun r => Ideal.mem_span_singleton.1 (u r))⟩
end
variable {a a' : w873598 e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : w940399 D D p e.δ ∧ w846758 e.w D e.δ) (m : a ∈ e.𝒜 3) (l : w933418.Lift a φ)
  (f : w933418.w925180 (e.Φ a φ))
include h3 hδ m l f
theorem v480059 (o : Prop) (c : d.Coprime p) (N : ℕ) : ∀ x β E, (o → w940399 D D d β) → a.w662836 x (v159054 β D.y₀) E → ∃ α β' E', w940399 D D (p ^ N) α ∧
    w342685 p α ∈ w784683 D p 3 ∧ (o → w940399 D D d β') ∧ α * β = β' * e.δ ^ N ∧ a.w662836 (x.comp (φ ^ N)) (v159054 α (v159054 β D.y₀)) E' ∧
    (p : ℂ) ^ N • (E' * v083616 α) = ((w072818 φ (e.Φ a φ) N).map x).map e.w.V.subtype * E := by
  induction N with
  | zero => exact fun x β E h u => ⟨1, β, E, w150567, pow_zero e.δ ▸ w506623 0, h, by simp, by rwa [w221738], by
      rw [w072818, v881710, v881710, w501138, pow_zero, one_smul, Matrix.mul_one, Matrix.one_mul]⟩
  | succ N ih =>
    intro x β E h u
    obtain ⟨γ, g, β₁, h₁, r, F, F', v, v', w⟩ : ∃ γ ∈ D.w499190 3, ∃ β', (o → w940399 D D d β') ∧ e.δ * w430843 γ * β = β' * e.δ ∧
        w933418.w588642 a a p φ (e.Φ a φ) (e.δ * w430843 γ) x (v159054 β D.y₀) := by
      by_cases n : o
      · obtain ⟨γ, g, β', k⟩ := e.w369873.w733495 a m φ d β x E l f c (h n) u
        exact ⟨γ, g, β', fun _ => k.1, k.2⟩
      · obtain ⟨γ, g, -, k⟩ := e.w369873.ord a m φ l f x _ E u
        exact ⟨γ, g, e.δ * w430843 γ * β * e.δ⁻¹, fun z => (n z).elim, by rw [mul_assoc _ _ e.δ, w840396 hδ.1, mul_one], k⟩
    obtain rfl := w823089 h3 dvd_rfl v u
    have t : v159054 (e.δ * w430843 γ) (v159054 β D.y₀) = v159054 β₁ D.y₀ := by rw [← w354353, r, w354353, w578470 e.w883369.w698839.2.1]
    obtain ⟨α, β', E', a1, a2, a3, w560602, w531508, w142267⟩ := ih _ β₁ F' h₁ (t ▸ v')
    refine ⟨α * (e.δ * w430843 γ), β', E', by simpa only [pow_succ, mul_one] using w138600 a1 (w138600 hδ.1 (w316940 g)), by
      rw [w439922, w439922]; exact w459576 a2 (w459576 (pow_one e.δ ▸ w506623 1) (w558873 h3 (w859955 g))), a3,
      by rw [mul_assoc, r, ← mul_assoc, w560602, mul_assoc, pow_succ], by rwa [w354353, t, pow_succ'], ?_⟩
    rw [w728465, pow_succ', mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul, w142267, Matrix.mul_assoc, ← Matrix.mul_smul, w, w072818,
      Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
    rfl
omit h3 hδ m l f in
theorem w277831 (G : w427199 e.s.N a.R) {ξ} {w005195 : a'.R →+* e.w.V} {Γ} : (G.map fun r => .X (.inl r)).map (w716966 e.ι ξ w005195 Γ) = G.map ξ :=
  Matrix.ext fun _ _ => w129346 ..
theorem w333962 {ξ w005195 Γ} (g : w929197 3 κ (w342685 p 1)) (o : w038703 e N α y) (t : w279396 e N a a' κ α y ξ w005195 Γ) : w925012 k (w263970 e.w D 3 N False 1) MvPolynomial.C
    (fun r => .X (.inl ((φ ^ N) r))) (fun r => .X (.inr (.inl r))) ((p : w380013.v667774 e a a') ^ N • (w072818 φ (e.Φ a φ) N).map fun r => .X (.inl r))
    ((p : w380013.v667774 e a a') ^ k • w794481 a a') (w716966 e.ι ξ w005195 Γ) := by
  obtain ⟨d, β, β', τ, -, cd, b, b', rfl, -, hτ, -, -, r⟩ := o
  obtain ⟨t1, t2, E, E', o, o', t⟩ := t
  obtain ⟨α₁, β₁, F, a1, a2, a3, w560602, w531508, w142267⟩ := v480059 h3 hδ m l f True cd N ξ β E (fun _ => b) o
  have hk := w138600 (w138600 b' hτ) (w991288 (a3 trivial))
  have q : β' * τ * β₁⁻¹ * α₁ = α := by
    rw [← mul_one α, ← mul_one α₁, ← w518282 b, ← mul_assoc α, ← mul_assoc α₁, r, w560602, mul_assoc β₁, mul_assoc _ β₁⁻¹, ← mul_assoc β₁⁻¹,
      w840396 (a3 trivial), one_mul, ← mul_assoc, ← mul_assoc]
  generalize β' * τ * β₁⁻¹ = θ at q hk
  subst q
  have w488808 := w295128 t1 (w557443 three_pos (w917721 t2 g))
  rw [w439922] at w488808
  replace w488808 := w566326 h3 a2 w488808
  have w492569 := w520097 h3 w488808
  rw [w803080 hk] at w492569
  rw [mul_right_comm] at hk
  have u := w841299 w531508 a1 w142267
  rw [w354353] at o'
  rw [two_mul, pow_add, w728465, ← Matrix.mul_assoc] at t
  have w := (smul_mul_smul_comm ((p : ℂ) ^ k / p ^ N) _ ((p : ℂ) ^ N) _).trans
    (congrArg₂ (· • ·) (div_mul_cancel₀ _ (v918797 N)) (nonsing_inv_mul_cancel_right _ (Γ.map e.w.V.subtype) u))
  refine ⟨w867343 .., θ, ⟨w356084 hk (cd.mul_left cd) (fun _ => w367226 w488808) fun _ => w367226 w492569, w557443 three_pos ?_, False.elim⟩,
    ξ.comp (φ ^ N), w005195, _, F, E', _, funext fun r => (w129346 e.ι ξ w005195 Γ _).symm, funext fun r => (w039159 e.ι ξ w005195 Γ r).symm, w531508, o',
    (w651116 (v918797 N) (v918797 k) (w233892 a1) w142267 w).2 t, ?_⟩
  · rw [w410623]; exact w488808.2.1
  · rw [v182749, v182749, v182749, v182749, w704190, w277831, w]
variable (w597550 : w581521.E.w102596 D) (m' : a' ∈ e.𝒜 3)
include w597550 m'
theorem v113116 {ξ w005195 Γ} (g : w929197 3 κ (w342685 p 1)) (t : w279396 e N a a' κ α (v159054 1 D.y₀) ξ w005195 Γ) (h : ∀ f, (∀ α y ζ ζ' Γ', w038703 e N α y →
    w279396 e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ w005195 Γ f = 0) : w940399 D D (p ^ N) (α * (e.δ ^ N)⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ : ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ k c, w253276 a a' (w263970 e.w D 3 N False 1) B ι ι' ω ζ k c :=
    e.w369873.tg 1 c1 a m a' m' N False 1
  obtain ⟨-, β, u, x, x', y, F, F', c', h1, h2, o, o', w456038, w475049⟩ := w366545 T (w716966 e.ι ξ w005195 Γ) (w867343 e.ι ξ w005195 Γ) fun f' u =>
    h f' fun α y ξ w005195 Γ o t => u _ (w333962 h3 hδ m l f g o t)
  obtain rfl : x = ξ.comp (φ ^ N) := RingHom.ext fun r => (congrFun h1 r).trans (w129346 ..)
  obtain rfl : x' = w005195 := RingHom.ext fun r => (congrFun h2 r).trans (w039159 ..)
  obtain ⟨-, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F₁, a1, -, a3, w560602, w531508, w142267⟩ := v480059 h3 hδ m l f True c1 N ξ 1 E (fun _ => w150567) v
  obtain ⟨γ, g, rfl⟩ := w730162 w531508 o
  obtain ⟨γ', g', rfl⟩ := w730162 o' v'
  rw [v182749, v182749, v182749, v182749, w704190, w277831] at w475049
  have := (w651116 (F := E' * v083616 (w430843 γ' * β * w430843 γ)) (v918797 N) (v918797 k) (w233892 a1) w142267 w475049).1 (by
    rw [← Matrix.mul_assoc c', ← w456038, w728465, w728465, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])
  rw [← pow_add, ← two_mul, ← t, Matrix.mul_assoc, ← w728465] at this
  rw [← w465831 w597550 v' this, ← mul_one α₁, w560602, ← mul_assoc, mul_assoc _ (e.δ ^ N), w518282 (w285142 hδ.1 hδ.2 N).1, mul_one]
  simpa only [one_mul, mul_one] using w138600 (w138600 (w138600 (w316940 g') u.1) (w316940 g)) (a3 trivial)
theorem w731638 (w644784 : w460388) {φ'} (l' : w933418.Lift a' φ') (f' : w933418.w925180 (e.Φ a' φ')) {x : a.R →+* e.W} {x' : a'.R →+* e.W} {Γ : w397618 e}
    (t : w279396 e N a a' κ α (v159054 1 D.y₀) (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)) (h : x.comp φ = e.w836620.comp x) (h' : x'.comp φ' = e.w836620.comp x')
    (c : w697109 e.w836620 ((e.Φ a φ).map x) ((e.Φ a' φ').map x') Γ) : ∃ j, 0 < j ∧ w940399 D D (p ^ j) (α * e.δ ^ j * α⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨n, n0, hn⟩ := w968583 w644784 l h
  have hc : v017302 e N a a' κ (v722287 e) ((v722287 e).comp x) ((v722287 e).comp x') (Γ.map (v722287 e)) := fun f u =>
    (w820787 e.w.V.subtype e.ι (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι) f).symm.trans (congrArg Subtype.val (u _ _ _ _ _ t))
  have al : ∀ i j, IsAlgebraic ((v722287 e).comp x).range (v722287 e (Γ i j)) := (v784864 (M := 1) c1 m m' ℂ _ _ _ _ hc).2.1
  obtain ⟨j, w271445, hj⟩ := w780393 (fun (s : Bool ⊕ _ × _) j => ∀ w ∈ s.elim (cond · (Set.range x) (Set.range x')) fun i => {Γ i.1 i.2},
      (e.w836620 ^ j) w = w) (Sum.rec (Bool.rec ((w968583 w644784 l' h').imp fun _ u => ⟨u.1, Set.forall_mem_range.2 u.2⟩)
      ⟨n, n0, Set.forall_mem_range.2 hn⟩) fun i => by
    obtain ⟨s, s0, u⟩ := w032781 (e.v.σ.toRingHom ^ n) (RingHom.injective _) Subtype.val_injective (RingHom.ext fun ⟨_, r, z⟩ => by
      subst z
      exact (w932148 n (x r)).symm.trans (congrArg (v722287 e) (hn r))) (al i.1 i.2)
    exact ⟨n * s, Nat.mul_pos n0 s0, fun _ z => z ▸ w671525 e.toLoc (Subtype.ext ((w932148 _ _).trans (pow_mul e.v.σ.toRingHom n s ▸ u)))⟩)
    fun _ b c u v w z => by rw [pow_add, RingHom.mul_def, RingHom.comp_apply, v w z, u w z]
  have i := congrArg (v722287 e).mapMatrix (w049946 h h' c j)
  rw [show Γ.map (e.w836620 ^ j : _ →+* _) = Γ from Matrix.ext fun r s => hj (.inr (r, s)) _ rfl, map_mul, map_mul] at i
  obtain ⟨hα, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F, -, a2, a3, w560602, w531508, w142267⟩ := v480059 h3 hδ m l f True c1 j _ 1 E (fun _ => w150567) v
  obtain ⟨α₂, -, F', w747348, -, -, -, w623347, w355749⟩ := v480059 h3 hδ m' l' f' False c1 j _ α E' False.elim (w221738 D.y₀ ▸ v')
  rw [RingHom.comp_assoc, w536098 h, show RingHom.comp _ x = x from RingHom.ext fun r => hj (.inl true) _ ⟨r, rfl⟩] at w531508
  rw [RingHom.comp_assoc, w536098 h', show RingHom.comp _ x' = x' from RingHom.ext fun r => hj (.inl false) _ ⟨r, rfl⟩] at w623347
  rw [mul_one] at w560602
  subst w560602
  obtain ⟨γ, g, rfl⟩ := w728312 (a3 trivial) c1 three_pos (w915672 h3) (w566326 h3 (w506623 j) (w439922 (p := p) β₁ _ ▸ a2))
  rw [w221738, w354353, w367727, w149260] at w531508
  rw [w728465, ← Matrix.mul_assoc, w823089 h3 dvd_rfl (w570223 g w531508) (w221738 D.y₀ ▸ v)] at w142267
  obtain ⟨γ', g', rfl⟩ := w730162 w623347 v'
  refine ⟨j, w271445, ?_⟩
  rw [w465831 (α := α * e.δ ^ j) (β := w430843 γ' * α₂ * α) (k := j + 2 * N) w597550 v' ?_, mul_assoc, w518282 hα, mul_one]
  · simpa only [one_mul] using w138600 (w316940 g') w747348
  rw [pow_add, mul_smul, mul_smul, w728465, w728465, w728465, ← Matrix.mul_assoc, ← Matrix.smul_mul, t, Matrix.mul_assoc, ← Matrix.mul_smul, w142267,
    smul_comm, ← Matrix.mul_assoc E', ← Matrix.mul_assoc E', ← Matrix.smul_mul, w355749, Matrix.mul_assoc, ← Matrix.mul_smul, t,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * E) i.symm
omit h3 hδ m l f w597550 m' in
theorem w454723 (w644784 : w460388) (ty : w090124) (nat : w670887) (w656176 : w366161) (w763651 : w937554) (w022064 : w767177) (w227681 : w610366) (w066701 : w033972) : w681509 := fun D 𝒞 g s => by
  obtain ⟨c1, _, w022064⟩ := w022064 D 𝒞 g s
  obtain ⟨c2, -, w227681⟩ := w227681 D 𝒞 g s
  obtain ⟨w915672, -, w066701⟩ := w066701 D 𝒞 g s
  obtain ⟨w905775, -, K⟩ := toE (toP (w990750.v457408 ty nat w656176)) D 𝒞 g s
  refine ⟨c1 + c2 + w915672 + w905775, by omega, fun p _ e u l N α w113447 => ?_⟩
  have c := Nat.coprime_one_left p
  have one : v747052 D p 1 := ⟨1, c, w150567⟩
  replace K : w990750.w613442 p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, w368920, -⟩, w022064⟩ := w022064 p e u (by omega)
  replace w227681 := w227681 p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, w443317, -⟩ := id w113447
  replace w066701 := w066701 p e u (by omega) N α D.y₀ 1 1 α w113447 one one (by simp) hα 1 c
  have w597550 := (w763651 D _ s e.w641148).1
  obtain ⟨-, P, -, w492604, -⟩ := w644784.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.w369873.cover 1 (v159054 1 D.y₀) c (by rw [w221738]; exact w238020 o₁)
  obtain ⟨φ₀, l₀⟩ := w990750.w305302 e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.w369873.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.w369873.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c w150567 u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.w369873.cover 1 (v159054 α (v159054 1 D.y₀)) c (by rw [w221738]; exact w238020 w443317)
  obtain ⟨φ₁, l₁⟩ := w990750.w305302 e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := w066701 a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, w005195, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.w369873.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← w344415, RingHom.comp_apply, ← w303627]
    exact ((w227681 a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, w846178, rfl, rfl, t⟩ := w066701 a m a' m' ξ w005195 E E' o o'
  obtain ⟨w603763, w777816, cm, -, off, -⟩ := w227681 a m a' m' N _ U x x' Γ fa
  have w481483 : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp w846178
  obtain ⟨_, _, v, t'⟩ := off _ w481483
  obtain ⟨w, ε, k, w873955, w636152, -, w564829⟩ := w022064 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => w671525 e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := w046201 w644784 l K m f fun G b => w466390 w873955.1 w636152 (w885129 _) (w564829 G b)
  obtain ⟨h', b'⟩ := w046201 w644784 l' K m' f' (x := z.comp x') fun G b' => w304167 (w384863 w777816 z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (w841299 q t1 t).ne_zero (((v722287 e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P w492604 b b') ▸ w318516 (w384863 (w384863 w777816 z) _) (w384863 (v687841.1 f) _))
  exact ⟨v321794 w597550 t t' v, v113116 K.hp.2 w368920.del m l f w597550 m' (w480588 v387606 ev) t fun r k => by
    have := w820787 (e.ι.comp z) U.j x x' Γ r
    rw [w481483] at this
    rw [← this, v750018 U.pad fun i => w603763 i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    w731638 K.hp.2 w368920.del m l f w597550 m' w644784 l' f' t h h' (cm _ _ z _ _ P w492604 b b')⟩

end w581521.w556393.w101995
