import P.M47527
import P.M70619
import P.M00373

set_option autoImplicit false
noncomputable section
namespace w581521.w882884.w915899
open Matrix w581521.w397618 w581521.w243304 w581521.L
open w933418 (v921748 w940399 Eqv w524132 w277309 v083616 v159054 v261831)
open w234091 (w966720 v080706 w693447 w001372 w302944 w254000 w762015 w490111 w545402 w394899 w700150 w035830 w230366)

section
variable {n p M N d d' : ℕ} {α β X Y : w427199 n ℚ} {A B : w427199 n ℤ} {u u' w : ℕ → w427199 n ℤ}
theorem w418969 (h : w217210 N A B) : Eqv p N (w277309 A) (w277309 B) := by
  choose Z e using h
  refine ⟨0, of Z, Matrix.ext fun i j => ?_⟩
  simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)
theorem w300222 (h : Eqv p (N * d * d') X Y) (b : w277309 B = (d : ℚ) • β) (a : w277309 A = (d' : ℚ) • α) : Eqv p N (β * X * α) (β * Y * α) :=
  let ⟨k, Z, e⟩ := h
  ⟨k, B * Z * A, by
    rw [← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, e, w418333, w418333, a, b]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_assoc, mul_comm (d' : ℚ)]⟩
theorem w682046 (h : Eqv p N X (w277309 A)) : ∃ k B, w277309 B = ((p ^ k : ℕ) : ℚ) • X :=
  let ⟨k, Z, e⟩ := h
  ⟨k, (p : ℤ) ^ k • A + (N : ℤ) • Z, by
    rw [show w277309 (_ + _) = w277309 _ + w277309 _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, w693582, w693582]
    push_cast
    linear_combination (norm := module) -e⟩
theorem v876836 (c : w966720 u') (c' : w966720 w) (i : v080706 u * v080706 u' = 1) (e : v080706 w * w693447 α = w693447 β * v080706 u) (a : w277309 A = (d : ℚ) • α) :
    ∃ B, w277309 B = (d : ℚ) • β := (w490111 ((c'.mul (.const A)).mul c) (by
  rw [w001372, w001372, w302944, show w234091.w277309 A = _ from a, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc, mul_assoc, i, mul_one])).imp
    fun _ => Eq.symm
theorem w105326 (c : w966720 u) (c' : w966720 w) (e : v080706 w * w693447 α = w693447 β * v080706 u) (a : w277309 A = (d : ℚ) • α) (b : w277309 B = (d : ℚ) • β) (o : 0 < N) :
    w217210 N (w N * A) (B * u N) := (w545402 (c'.mul (.const A)) ((w966720.const B).mul c)).2 (by
  rw [w001372, w001372, w302944, w302944, show w234091.w277309 A = _ from a, show w234091.w277309 B = _ from b, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc]) N o
end
variable {D : w063846} {C : D.v410370} {p M N d : ℕ} {α β δ : w427199 D.n ℚ} {u w : ℕ → w427199 D.n ℤ} {σ : ℂ ≃+* ℂ} {y y' z : w295602 D.n ℝ} {v : v921748 p}
theorem w555095 (m : C.w180751 σ y y' u) : w966720 u := (C.wf _ _ _ _ m).2.2.2.1
theorem w104479 (m : C.w180751 σ y y' u) : ∃ u', C.w180751 σ.symm y' y u' ∧ v080706 u * v080706 u' = 1 :=
  let ⟨u', a, b⟩ := C.inv _ _ _ _ m
  ⟨u', a, mul_eq_one_comm.1 ((w001372 u' u).symm.trans ((w254000 b).trans w762015))⟩
theorem w783540 (fn : w365847) (h : w940399 D D d α) (m : C.w180751 σ y y' u) (m' : C.w180751 σ (v159054 α y) z w) :
    ∃ β, w940399 D D d β ∧ v080706 w * w693447 α = w693447 β * v080706 u ∧ z = v159054 β y' := by
  obtain ⟨β, b, l, e⟩ := fn D D C C σ α y y' z u w h.2.1 m m'
  obtain ⟨β', b', l', -⟩ := fn D D C C σ α⁻¹ _ z y' w u (w991288 h).2.1 m' (show C.w180751 σ (v159054 α⁻¹ (v159054 α y)) y' u by
    rwa [← w354353, w840396 h, w221738])
  rw [w394899 (w555095 m) (w555095 m')] at l
  rw [w394899 (w555095 m') (w555095 m)] at l'
  obtain ⟨u', a, i⟩ := w104479 m
  obtain ⟨w', a', i'⟩ := w104479 m'
  have r : β * β' = 1 := w230366 (by
    rw [w700150, w035830, ← mul_one (w693447 β'), ← i', ← mul_assoc (w693447 β'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (v080706 w), ← w700150,
      w518282 h, w035830, mul_one])
  obtain rfl := inv_eq_right_inv r
  obtain ⟨o, -, -, -, ⟨_, s⟩, _, t⟩ := w991203.1 h
  exact ⟨β, w991203.2 ⟨o, r, b, b', v876836 (w555095 a) (w555095 m') i l s, v876836 (w555095 a') (w555095 m) i' l' t⟩, l, e⟩
theorem w092154 (h : w940399 D D d α) (h' : w940399 D D d β) (c : w966720 u) (c' : w966720 w) (e : v080706 w * w693447 α = w693447 β * v080706 u) (o : 0 < N) :
    Eqv p N (β * w277309 (u (N * d * d)) * α⁻¹) (w277309 (w N)) := by
  obtain ⟨d0, -, -, -, ⟨A, a⟩, A', a'⟩ := w991203.1 h
  obtain ⟨B, b⟩ := (w991203.1 h').2.2.2.2.1
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  have q := mul_pos (mul_pos o d0) d0
  have := w300222 (w418969 (p := p) (w105326 c c' e a b q)) (β := (d : ℚ)⁻¹ • 1) (w086039.trans (smul_inv_smul₀ n _).symm) a'
  rw [w418333, w418333, a, b] at this
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, inv_smul_smul₀ n, smul_inv_smul₀ n, mul_assoc _ α, w518282 h, mul_one] at this
  exact w136838 (w104452 (w418969 (c' _ _ q ⟨_, mul_assoc ..⟩)) this)
theorem w285142 (hp : p.Prime) (h : w940399 D D d α) {k : ℕ} {A} (a : w277309 A = ((p ^ k : ℕ) : ℚ) • α) : ∃ j, w940399 D D (p ^ j) α := by
  obtain ⟨-, h1, h2, h3, -⟩ := w991203.1 h
  have e := congrArg det (L.w954675.w825663 h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (w084195 D.mem)] at e
  obtain ⟨s, t⟩ : ∃ s : ℤ, s = α.det := (mul_self_eq_one_iff.1 e).elim (⟨1, by simp [·]⟩) (⟨-1, by simp [·]⟩)
  refine ⟨k + k * (D.n - 1), w991203.2 ⟨pow_pos hp.pos _, h1, h2, h3, ⟨(p : ℤ) ^ (k * (D.n - 1)) • A, ?_⟩, ((p : ℤ) ^ k * s) • A.adjugate, ?_⟩⟩
  · rw [w693582, a, smul_smul]; congr 1; push_cast; ring
  · rw [w693582, show w277309 A.adjugate = (w277309 A).adjugate from (Int.castRingHom ℚ).map_adjugate A, a, adjugate_smul,
      inv_eq_left_inv (B := α.det • α.adjugate) (by rw [smul_mul_assoc, adjugate_mul, smul_smul, e, one_smul]), smul_smul, smul_smul, ← t]
    congr 1; push_cast; rw [Fintype.card_fin]; ring
theorem w589679 {S : Subring ℂ} (h : w940399 D D d α) : v327689 S ((d : ℂ) • v083616 α) := fun i j => by
  obtain ⟨A, e⟩ := (w991203.1 h).2.2.2.2.1
  have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this ⊢
  exact this ▸ intCast_mem S _
theorem w597554 (hp : p.Prime) (v : v921748 p) (c : d.Coprime p) (h : w940399 D D d α) (h' : w940399 D D d β) (k : w940399 D D p δ) {A}
    (e : Eqv p M (α * δ * β) (w277309 A)) : w940399 D D p (α * δ * β) := by
  obtain ⟨_, _, a⟩ := w682046 e
  obtain ⟨j, b⟩ := w285142 hp (w138600 (w138600 h k) h') a
  have r : ∀ {α β δ}, w940399 D D d α → w940399 D D d β → w940399 D D p δ → v327689 v.V.toSubring ((p : ℂ) • v083616 (α * δ * β)) := fun h h' k => by
    rw [w728465, w728465, ← smul_mul_assoc, ← mul_smul_comm]
    exact (((w717904 hp c h).mul (w589679 k)).mul (w717904 hp c h')).le w454151
  obtain ⟨-, h1, h2, h3, -⟩ := w991203.1 b
  exact w991203.2 ⟨hp.pos, h1, h2, h3, w048594 hp b (r h h' k), w048594 hp (w991288 b) (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc]; exact r (w991288 h') (w991288 h) (w991288 k))⟩
open IntermediateField in
theorem v062926 (w331580 : w453791) (K : w559729) (f : FiniteDimensional ℚ K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) :
    v783488 fun p v => ∀ σ, w335949 v.V p σ → σ ζ = ζ ∧ ∀ a ∈ K, σ a = a :=
  have := adjoin.finiteDimensional a.isIntegral
  w157990 (w531484 (w373280 (ℚ⟮ζ⟯ ⊔ K) inferInstance) (w809396 (w331580.1 _ inferInstance))) fun _ _ _ h σ s =>
    ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_left (b := K) (mem_adjoin_simple_self ℚ ζ)), fun _ m => h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_right (b := K) m)⟩
variable {T : w534253} {o : w057085 T D} {m : T.w558391}
theorem w096560 (m : T.w558391) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 := by
  obtain ⟨I, h, -⟩ := m.w729444 x
  exact ⟨_, left_ne_zero_of_mul (map_mul (T.ev x) _ _ ▸ h)⟩
theorem w644741 (is : Is o 1 C M m) {x x'} (h : w810138.F.v089376 D.X (C.θ M) σ (o.pr x) (o.pr x')) :
    ∃ t, ∀ i, t * T.ev x' (m.z i) = σ (T.ev x (m.z i)) := by
  obtain ⟨a, e, k, -⟩ := is.w644741
  obtain ⟨s, b⟩ := k x
  obtain ⟨s', b'⟩ := k x'
  obtain ⟨t, t0, r⟩ := h.2.2
  obtain ⟨i, n⟩ := w096560 m x'
  have := left_ne_zero_of_mul (b' i ▸ n)
  refine ⟨σ s / (s' * t ^ (a + 1)), fun i => ?_⟩
  rw [b, b', w221738, w221738, r, map_mul, map_prod]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp
theorem w060461 (o : w057085 T D) (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm

theorem w059429 : w164586 := fun _ fn cn ex w331580 w249014 w072722 D C M T o m M0 w654583 is c 𝔱 b r => by
  obtain ⟨K, f, k⟩ := w249014 D C c M (w072722 D c 𝔱 b).1 M0 w654583
  refine w157990 (w531484 (w531484 (v062926 w331580 K f (C.base M M0 w654583).2) (w550606 M)) (w531484 r.1.2 (cn D c 𝔱 M b M0 w654583)))
    fun p v hp ⟨⟨fx, w641148⟩, rc, hh⟩ δ η x d ty e w425014 co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 w654583 (fx σ s).1
  obtain ⟨z, w, w383109, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := w783540 fn h mu w383109
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' w641148 hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := w104452 (w104452 (w300222 q (w991203.1 h').2.2.2.2.1.choose_spec (w991203.1 h).2.2.2.2.2.choose_spec)
    (w092154 h h' (w555095 mu) (w555095 w383109) l M0)) (w418969 g)
  obtain ⟨t, ht⟩ := w644741 (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ w383109 g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, w060461]
    exact ⟨w597554 hp v co h' (w991288 h) (hh _ ty).1.1 q, w086039 ▸ q, d, _, _, co, h, h', by rw [mul_assoc, w840396 h, mul_one]⟩
  · have := m.w873009 w425014 (T.ρ η⁻¹ (m.z i))
    rwa [← T.w231077 η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this

end w581521.w882884.w915899
