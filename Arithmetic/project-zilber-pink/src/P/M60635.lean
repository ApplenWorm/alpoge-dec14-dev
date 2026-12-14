import P.M92172
import P.M43356

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w806956
open Matrix w581521.w380013 w581521.w380013.w990750 w581521.w380013.w559729 w581521.w380013.K Filter
open w581521.w380013.A hiding w569586
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
theorem w630828.le {z : ℂ} (u : w630828 x z) (l : x ≤ y) : w630828 y z := let ⟨d, a, b, c⟩ := u
  ⟨d, a, ⟨b.1, fun σ => (b.2 σ).trans (Real.exp_le_exp.2 l)⟩, c.1, fun σ => (c.2 σ).trans (Real.exp_le_exp.2 l)⟩
theorem w012584 (x0 : 0 ≤ x) (u : x ≤ T ^ a) : x ^ b ≤ T ^ (a * b) := pow_mul T a b ▸ pow_le_pow_left₀ x0 u b
include h
theorem w898034 (u : x ≤ T ^ a) (l : a ≤ b) : x ≤ T ^ b := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem v758983 (u : x ≤ T ^ a) (v : y ≤ T ^ a) : x + y ≤ T ^ (a + 1) := by
  have : 0 ≤ T ^ a := by positivity
  rw [pow_succ]
  nlinarith
theorem w533501 (x0 : 0 ≤ x) (u : x ≤ T ^ a) : c * x ≤ T ^ (c + a) := pow_add T c a ▸ mul_le_mul
  ((show (c : ℝ) ≤ 2 ^ c by exact_mod_cast c.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le h c)) u x0 (by positivity)
end
theorem w262274 {n l : ℕ} {H : w692049.w555103 n l} {R : Type} [CommRing R] {Λ} {A A' : Subring R} (h : A ≤ A') : w476069.G H Λ A ≤ w476069.G H Λ A' :=
  sup_le (w476069.w935568 fun ν _ a b => w476069.w202949 (w476069.w553200 ν (h a) (h b))) (w476069.w185369 fun _ a b _ c => w476069.w808477 a b (h c))
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p}

theorem w071626 (E : w199358 e) (w391106 : ∀ P P' Q' : w300491 e, w773707 e.v.σ P P' → (w773707 e.v.σ P Q' → w380013.Eq P' Q') ∧
      ∀ g, w773707 e.v.σ (P.v099498 g) (P'.v099498 (g.map e.σ))) (fr : ∀ (P : w300491 e) h b, w704268 P h b → ∀ g ∈ w476069.G e.H ⊤ ⊤,
      w704268 (P.v099498 g) (g * h) (g * b * (g.map e.σ)⁻¹)) {g} (m : g ∈ e.𝒢) {x y F} (o : g.w662836 x y F) (k : H.w870640)
    (hk : ∀ z ∈ k, e.v.σ z = z ∧ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (z - q) < ε) (hx : ∀ r, x r ∈ e.w.V.toSubring ⊓ k.toSubring) {q}
    (w087246 : q ∈ w476069.G e.H ⊤ (e.w.V.toSubring ⊓ k.toSubring)) (w105579 : w925180 e.H e.μ q) : w306800.w767388 C e.v y ∧
      ∀ (P : w300491 e) b γ, P.y = y → w053045 P b γ → ∃ b', w053045 (⟨y, 1, q * F⟩ : w300491 e) b' γ := by
  obtain ⟨X, -, f, -⟩ := g.fr x y F o
  let w139685 : g.R →+* e.w.V := x.codRestrict _ fun r => (hx r).1
  constructor
  · have le : ∀ j, e.v.ν (C.θ 3 y j) ≤ e.v.ν (C.θ 3 y g.i) := fun j => by
      rw [← f j, map_mul]; exact mul_le_of_le_one_left (e.v.ν.nonneg _) (v863990 (w139685 _))
    obtain ⟨n0, i, n1⟩ := Q.w285094 (C := C) e.v X
    have w570428 := (n1.trans_le (le i)).antisymm (Q.w255983 e.v y g.i)
    obtain ⟨T, t1, t2⟩ := g.w344779
    refine ⟨X, ⟨T, t1, (map_prod _ _ _).trans (Finset.prod_eq_pow_card fun j m => ?_)⟩, fun i j => (hk _ ?_).2⟩
    · rw [← f j, map_mul, w570428, show e.v.ν (x (g.f j)) = 1 from (v863990 (w139685 _)).antisymm ((map_one e.v.ν).ge.trans
        (v456779.1 (((t2 j m).map w139685).dvd (a := 1)))), one_mul]
    · rw [← f i, ← f j, mul_div_mul_right _ _ (e.v.ν.pos_iff.1 (w570428 ▸ n0))]
      exact div_mem (hx _).2 (hx _).2
  rintro ⟨y, a, w218171⟩ b γ rfl ⟨rfl, ⟨h, -, -, -, mk⟩, w279216, w674276, c1, -⟩
  obtain ⟨c, G, z, w383109⟩ := E.w383109 mk
  obtain ⟨a, w845128, j, x', xj, -, den, on⟩ := e.w369873.w700060 g m w139685 y F o
  have o' := (on x' y F).2 (xj ▸ o)
  obtain ⟨κ, rfl⟩ : ∃ κ : w427199 e.s.N ℂ, w218171 = κ * F := by
    obtain ⟨y₀, a₀, F₀, ⟨d, cd, α, u, rfl, t2, w823203⟩, w450000, w737203⟩ := w506488 w383109.2.1
    obtain ⟨δ, g, rfl⟩ := w728312 u cd three_pos (w915672 E.v371353) (mul_one (w342685 p α) ▸ (show a₀ = _ from t2) ▸ w450000)
    obtain ⟨κ, -, w⟩ := e.w369873.w857745 3 3 a w845128 c w383109.2.1.1 _ _ _ _ _ _ o' (w570223 g (w149260 δ y ▸ w737203))
    exact ⟨w292559 e h * κ, by rw [Matrix.mul_assoc, ← w]; exact w823203.symm.trans (Matrix.mul_assoc _ _ _)⟩
  have w656684 : ∀ κ, ∀ b ∈ w784683 D p 3, w588642 (⟨y, b, κ * F⟩ : w300491 e) a x' κ := fun _ _ k => w373776 w845128 w307845 k o'
  have fx : ∀ r, (x' r : ℂ) = e.v.σ (x' r) := fun r => (sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (v527400 (e := e.toLoc))) fun n => by
      induction n generalizing r with
      | zero => exact v863990 (e := e.toLoc) (⟨_, (e.w285451 _).2 ((e.v.fr _).1.trans_le (v863990 (x' r)))⟩ - x' r)
      | succ n ih =>
        obtain ⟨r₀, w, hw⟩ := den r
        have : (x' r : ℂ) = p * x' w + x r₀ := by
          rw [eq_add_of_sub_eq hw, map_add, map_mul, map_natCast, show x' (j r₀) = _ from DFunLike.congr_fun xj r₀]; rfl
        rw [this, map_add, map_mul, map_natCast, (hk _ (hx _).2).1, add_sub_add_right_eq_sub, ← mul_sub, map_mul, e.v.hp.2, pow_succ']
        exact mul_le_mul_of_nonneg_left (ih w) (by positivity)))).symm
  have w456038 := w459576 w932978 w674276
  have w875864 : κ = κ.map e.v.σ := by
    obtain ⟨-, -, -, -, -, -, -, y', u, u', F', mk, li, w⟩ := id c1
    obtain ⟨F'', w'⟩ := w463005 (P := (⟨y, 1 * γ, κ.map e.v.σ * F⟩ : w300491 e)) (w623584 w :)
    exact (E.w400288 (w400288 (w656684 κ _ w456038) ((w391106 _ _ _ c1).1 ⟨a, x', x', κ, w656684 κ 1 w932978, w656684 _ _ w456038, fx, y', u, u', F'', mk, li, w'⟩))
      (w656684 _ _ w456038) w237649.v419109).2
  obtain ⟨w, i, G', rfl, -, w429097⟩ := E.w702260 w383109 w916645 (by rw [w578897]; exact w656684 κ 1 w932978)
  rw [w578897] at w429097
  generalize h * w364621 e i = h' at w429097
  obtain rfl := (E.w400288 (w656684 κ 1 w932978) w429097.2.1 w237649.v419109).2
  have hσ : v940888 e h' = h' := w337954 ((Matrix.ext fun i j => e.hK.1 _).trans w875864.symm)
  obtain ⟨_, w320304, w145921⟩ := E.G
  obtain ⟨t, ht⟩ := (w320304.two (map_natCast e.ι _ ▸ w145921.map e.ι)).exists_right_inv
  replace ht : 2 * t.1 = 1 := congrArg Subtype.val ht
  have h2 : IsUnit (2 : ↥(e.w.V.toSubring ⊓ k.toSubring)) := .of_mul_eq_one ⟨t, t.2,
    eq_inv_of_mul_eq_one_right ht ▸ (inv_mem (ofNat_mem k 2) : 2⁻¹ ∈ k)⟩ (Subtype.ext ht)
  obtain ⟨q, q0, rfl⟩ := (w476069.w412881 _ h2 ⊤).ge w087246
  obtain ⟨q', w358612, w862949⟩ : ∃ q' ∈ w476069.G e.H ⊤ (⊤ : Subring e.W), (Subring.subtype _).mapMatrix q = w292559 e (w364621 e q') :=
    ⟨_, w476069.w558780 (((e.w.V.toSubring ⊓ k.toSubring).subtype.codRestrict e.K fun z => (e.hK.2 _).2 fun ε p => ((hk _ z.2.2).2 ε p).elim fun r u =>
      ⟨r, SubfieldClass.ratCast_mem _ r, u⟩).codRestrict e.W fun z => z.2.1) h2 q0, rfl⟩
  have w695563 : v940888 e (w364621 e q') = w364621 e q' := w337954 (Matrix.ext fun i j => (e.hK.1 _).trans (by
    have := (hk _ (q i j).2.2).1
    rwa [show (q i j).1 = _ from congrFun₂ w862949 i j] at this))
  rw [w862949] at w105579 ⊢
  obtain ⟨a1, a2, a3⟩ := E.v905798 (.id _) w358612
  have d := fun {g} (m : g ∈ w476069.G e.H ⊤ (⊤ : Subring e.K)) => w433939 (E.v905798 e.W.subtype m).1
  have g1 := mul_mem (a3 e.W.subtype) (E.v905798 e.W.subtype w429097.1).2.1
  have w620125 : v940888 e (w364621 e q' * h'⁻¹) = w364621 e q' * h'⁻¹ := by
    rw [map_mul, w695563, show v940888 e h'⁻¹ = (v940888 e h')⁻¹ from w769529 (d w429097.1) _, hσ]
  have mk' := fr _ _ _ w429097.mk _ g1
  have c2 := (w391106 _ _ (w300491.mk y 1 F) c1).2 (w364621 e q' * h'⁻¹)
  rw [show (w364621 e q' * h'⁻¹).map e.σ = _ from w620125] at mk' c2
  rw [nonsing_inv_mul_cancel_right _ _ (d w429097.1)] at mk'
  have w855738 : w292559 e (w364621 e q') * F = w292559 e (w364621 e q' * h'⁻¹) * (w292559 e h' * F) := by
    rw [← Matrix.mul_assoc, ← map_mul, nonsing_inv_mul_cancel_right _ _ (d w429097.1)]
  have f1 : w925180 e.H e.μ q' := fun i j l => Subtype.ext (Subtype.ext (w105579 i j l))
  rw [w855738]
  refine ⟨_, rfl, ⟨_, E.w942977.2 ⟨q', w358612, rfl⟩, a1.1.1.map (w364621 e), w384863 f1 _, mk'⟩, show v940888 e _ = _ by
    rw [map_mul, map_mul, show v940888 e _⁻¹ = (v940888 e _)⁻¹ from w769529 (d g1) _, w620125, show v940888 e b = b from w279216], w674276, c2, ?_⟩
  obtain ⟨_, _, _, m''⟩ := E.w383109 mk'
  obtain ⟨l, l1, w079641⟩ := E.w247121 m''
  have w279810 := (E.K ⊤).w113447 _ _ E.v204373.2 (Ideal.mem_span_singleton_self _)
  have s1 := w279810.w169585 (p := p) (v165967 f1 (w433939 a1))
  have s2 : w364621 e (v156606 p e.H e.μ q'⁻¹) * e.H.w857491 e.μ e.ϖ = e.H.w857491 e.μ e.ϖ * w364621 e q'⁻¹ := w766342 w490573 (by
    have := congrArg (w364621 e) s1
    rw [map_mul, map_mul, show w364621 e (w237790 p e.H e.μ e.W) = _ from w449680 _] at this
    obtain ⟨d1, d2⟩ := w934556 (w569586 e.tow681938) e.hϖ
    rw [← smul_one_mul, ← d1, mul_assoc, ← mul_assoc (w237790 _ _ _ _), ← this, mul_assoc, d2, ← mul_assoc, mul_smul_one])
  have w857491 : e.H.w857491 e.μ e.ϖ ∈ w476069.G e.H ⊤ ⊤ := w476069.w202949 (w476069.w553200 _ trivial trivial)
  have w624511 := E.v467982 (w279810.w852985 E.v204373.1 (w860305 a1) s1) ((E.v905798 e.W.subtype (by
    rw [← mul_nonsing_inv_cancel_right _ (w364621 e _) (d w857491), s2]
    exact mul_mem (mul_mem w857491 ((E.v905798 (.id _) a2).2.2 _)) (E.v905798 e.W.subtype w857491).2.1)).2.2 _)
  refine ⟨_, E.w942977.2 ⟨_, mul_mem w358612 (mul_mem l1 w624511), rfl⟩, ?_⟩
  rw [map_mul, map_mul, mul_assoc (w364621 e q') (_ * _), mul_assoc (w364621 e l), s2, ← mul_assoc (w364621 e l), ← w079641, w695563, mul_assoc _ (w364621 e q'),
    ← map_mul, mul_nonsing_inv _ (w433939 a1), map_one, mul_one, mul_nonsing_inv_cancel_left _ _ (d (a3 _))]

theorem w754048 (ty : w090124) (nat : w670887) (w656176 : w366161) (w109143 : w476069.w781405) : w002015 := by
  intro S fib _ w644784 _ fb red w042884 w165869 w190975 w429533 w703078 hgt w358394 w566004 D w996693 w051283 g ζ z
  obtain ⟨c1, -, h1⟩ := w568829 ty nat w656176 fb w109143 w644784 red D _ g w996693
  obtain ⟨w383179, -, h5⟩ := w042884 D _ g w996693
  obtain ⟨w550517, -, w911673⟩ := w165869 D _ g w996693
  obtain ⟨c2, h2⟩ := hgt D g w996693 (w190975 D w996693 w051283)
  obtain ⟨w915672, m, h3⟩ := w358394 g.tow681938
  have w733344 := g.w672876.2.2.2
  have := w733344.fin.2.1
  choose n c r w902116 h0 using fun a : w933418.w132440 (S.C D) g.s g.K₁ g.N₀ => gen fib a z
  choose w905775 h4 using w566004
  obtain ⟨c₀, hc⟩ := (w733344.fin.1.image fun a => ((c a + c2 + 2) * (w915672 + 1) + 1) * w905775 (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + w383179 + w550517).factorial + 0) + 1 + w915672 * c a).bddAbove
  refine ⟨c₀, fun y k η U t B i ho ge de w320200 => ?_⟩
  obtain ⟨a, w845128, x, F, o⟩ := w733344.gen y i.1
  replace hc := hc ⟨a, w845128, rfl⟩
  obtain ⟨k', w747348, w583709, w462446, w810668⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, w079641⟩ := h2 a w845128 x y F k η U t B o i ho ge de w320200
  obtain ⟨q, w087246, w105579, Λ, -, q0, w358612⟩ := w429533 D g.tow681938 F y (w106151.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, w858857⟩ := g.hH.1.w858857
  have γ := (w858857 _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have w512593 := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, w823203⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have w748634 := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast w462446 : _ ≤ (c a : ℝ) * _).trans (w533501 t1 (d0 _) t2)
  obtain ⟨k₂, b, w306810, w895170, w688658, w004264, q', w862949, w343697, w330112⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q w087246 w583709 (w898034 t1 w748634 (by omega))
    (fun l i j => w630828.le (l1 l i j) (w898034 t1 le_rfl (by omega))) (fun σ u z v => (w079641 _).1 (w703078 D g w996693 a w845128 x y F U t σ o ge
      (w902116 a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (w810668 (some i)).1) z ((w079641 z).2 v))) w105579 fun z => by
      rw [← w079641, ← w358612]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.w667625 w087246).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (w915672 + (c a + 1)) := (by exact_mod_cast w688658 : _ ≤ (w915672 : ℝ) * _).trans (w533501 t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ w630828 (T ^ ((c a + c2 + 2) * (w915672 + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨w306810 (w810668 i).1, w630828.le (w810668 i).2 (w898034 t1 (w533501 t1 (by linarith) w823203) (by nlinarith))⟩, fun i => ⟨(w004264 i).1, w630828.le (w004264 i).2
      (w898034 t1 (w012584 (by positivity) (v758983 t1 (w898034 t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ w915672.le_succ))⟩⟩
  obtain ⟨r₀, w086941, w575353, r1, r2, w080042⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) w895170 (w898034 t1 w748634 (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have w085608 := (c1 + w383179 + w550517).factorial_pos
  refine ⟨r₀ * _, _, w086941, mul_pos w575353 w085608, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (w747348.trans w306810)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans w688658).trans ((Nat.mul_le_mul_left _ w462446).trans
      (mul_assoc w915672 _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact w898034 t1 (v758983 t1 (w898034 t1 (r1.trans (w012584 (by positivity) (v758983 t1 (w898034 t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (w898034 t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (w533501 t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl w951349 fx
  have l : c1 + w383179 + w550517 < p := not_le.1 fun u => w951349 ((v387606.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := w080042 p e.v fun u => w951349 (u.mul_right _)
  have w391106 := w911673 p e rfl (by omega) 1
  simp only [pow_one] at w391106
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have w841755 : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.w285451 _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (w071626 (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((w391106 P).2 P' u).1 P Q' v).1 w307845, ((w391106 P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) w845128 o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (w902116 a (A.comap x) fun i => w841755 (.inl (some i))) (w262274 (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => w841755 (.inr i))) w862949)
    w343697).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.w667625 (w193338 w862949)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((w079641 w).trans (w330112 w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.w667625 (w193338 w862949)).1).eq_iff

end w581521.w438664.w806956
