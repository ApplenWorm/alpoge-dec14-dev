import P.M03304
import P.M65830
import P.M67010
import P.M57893
import P.M70006

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.w800264
open Matrix Complex MvPolynomial w581521.w063846 w581521.H w581521.H.w638885 w581521.H.w068517 w581521.w964983 w581521.w964983.P
open w810138.w250134 (w059768)
open w810138.w250134.w036596 (w497977)
variable {n l : ℕ} {O : ValuationSubring ℂ} {A B : w427199 n ℂ} {D : w063846}

theorem v362421 {κ : Type} {j : ℕ} {p : Polynomial (MvPolynomial κ ℤ)} (h : w524790 j p) {t t' : κ → ℂ} {s : ℂ} (e : ∀ i, t' i = s * t i)
    (y : ℂ) : p.eval₂ (w059768 t') (s ^ j * y) = s ^ (j * p.natDegree) * p.eval₂ (w059768 t) y := by
  obtain rfl : t' = s • t := _root_.funext e
  have ev : ∀ (t : κ → ℂ) f, w059768 t f = eval t (MvPolynomial.map (Int.castRingHom ℂ) f) := fun t f => (eval_map _ _ _).symm
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [ev, ev, w810138.w954241.v565175 ((h i).map _), l, Nat.add_sub_cancel_left]
  ring
theorem w222759 (a : ∀ i j, A i j ∈ O) (b : ∀ i j, O.valuation (B i j) < 1) :
    (∀ i j, O.valuation ((A * B) i j) < 1) ∧ ∀ i j, O.valuation ((B * A) i j) < 1 := by
  have k := fun i j i' j' => (map_mul O.valuation _ _).trans_lt (w581521.N.w718029 ((O.valuation_le_one_iff _).2 (a i j)) (b i' j'))
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> rw [Matrix.mul_apply] <;> refine O.valuation.map_sum_lt one_ne_zero fun r _ => ?_
  exacts [k i r r j, mul_comm (A r j) _ ▸ k r j i r]
theorem v599491 (lp : l.Prime) (h : O.valuation (l : ℂ) < 1) (a : ℤ) : O.valuation (a : ℂ) < 1 ↔ (l : ℤ) ∣ a := by
  refine ⟨fun e => by_contra fun d => e.ne ?_, fun ⟨b, e⟩ => ?_⟩
  · have := w810138.w527224.w456837.w867645 O h lp (mt Int.natCast_dvd.2 d)
    obtain ⟨c, rfl | rfl⟩ := a.eq_nat_or_neg <;> simpa using this
  · rw [e, Int.cast_mul, mul_comm, map_mul, Int.cast_natCast]
    exact w581521.N.w718029 ((O.valuation_le_one_iff _).2 (intCast_mem O b)) h
theorem w766167 (cn : w731612) {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) (y : w295602 D.n ℝ) : D.v132842 (v089970 γ y) = v930430 D γ * D.v132842 y * v930430 D γ⁻¹ := by
  have e : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = v930430 D γ := Matrix.ext fun _ _ => ofReal_intCast _
  have a : v930430 D γ * D.w046811 y = D.w046811 (v089970 γ y) * v930430 D γ := by
    have := (w234091.Ab.w556210 ((cn D).2.2.1 γ h).1).2 (v337716 y)
    rw [← e, w063846.w046811, this]
    exact congrArg (fun x => ad D.L ℂ x * _) (_root_.funext fun i => (RingHom.map_mulVec ofRealHom _ y i).symm)
  have b : v930430 D γ * D.v132842 y = D.v132842 (v089970 γ y) * v930430 D γ := by
    simp only [w063846.v132842, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, ← mul_assoc, a]
    rw [mul_assoc _ (v930430 D γ), a, mul_assoc]
  rw [b, mul_assoc, show v930430 D γ * v930430 D γ⁻¹ = 1 from (L.w619373 γ).1, mul_one]
theorem v347674 {γ : w473129 D.n} {g : w427199 D.n ℚ} {w s : w427199 D.n ℤ} {P : w427199 D.n ℂ} (u : IsUnit g.det) (e : g * w430843 γ⁻¹ * w430135 w = w430135 s * (g * w430843 γ⁻¹))
    (h : ∀ i j, O.valuation ((v083616 g * P : w427199 D.n ℂ) i j) < 1 ∧ ((1 - P) * v083616 g⁻¹ : w427199 D.n ℂ) i j ∈ O) (i j) :
    O.valuation (((1 - v930430 D γ * P * v930430 D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (v930430 D γ * P * v930430 D γ⁻¹) : w427199 D.n ℂ) i j) < 1 := by
  have z : ∀ a : w427199 D.n ℤ, (Rat.castHom ℂ).mapMatrix (w430135 a) = a.map Int.cast := fun a => Matrix.ext fun _ _ => Rat.cast_intCast _
  have e' : v083616 g * v930430 D γ⁻¹ * w.map Int.cast = s.map Int.cast * (v083616 g * v930430 D γ⁻¹) := by
    have := congrArg (Rat.castHom ℂ).mapMatrix e
    rwa [map_mul, map_mul, map_mul, map_mul, z, z, show w430843 γ⁻¹ = w430135 (γ⁻¹).1 from rfl, z] at this
  have g1 : v083616 g⁻¹ * v083616 g = 1 := (map_mul (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [nonsing_inv_mul g u, map_one])
  have g2 : v930430 D γ * v930430 D γ⁻¹ = 1 := (L.w619373 γ).1
  have w731638 : v930430 D γ⁻¹ * v930430 D γ = 1 := (L.w619373 γ).2
  have : (1 - v930430 D γ * P * v930430 D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (v930430 D γ * P * v930430 D γ⁻¹) =
      v930430 D γ * ((1 - P) * v083616 g⁻¹ * (s.map Int.cast * (v083616 g * P * v930430 D γ⁻¹))) := by
    have k : v930430 D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * v930430 D γ = v083616 g⁻¹ * s.map Int.cast * v083616 g := by
      rw [← one_mul (v930430 D γ⁻¹), ← g1, mul_assoc (v083616 g⁻¹), mul_assoc (v083616 g⁻¹), e', mul_assoc, mul_assoc, mul_assoc, w731638, mul_one, mul_assoc]
    calc _ = v930430 D γ * (1 - P) * (v930430 D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * v930430 D γ) * (P * v930430 D γ⁻¹) := by
          nth_rewrite 1 [← g2]; noncomm_ring
      _ = _ := by rw [k]; simp only [mul_assoc]
  rw [this]
  exact (w222759 (fun _ _ => intCast_mem O _) (w222759 (fun i j => (h i j).2) (w222759 (fun _ _ => intCast_mem O _)
    (w222759 (fun _ _ => intCast_mem O _) fun i j => (h i j).1).2).1).1).1 i j

theorem w145191 : w582107 := by
  intro lv w059456 w589918 cn m0 pc hk core w066701 cos w783540 w501155 w942977 w221899 sep w750059 S D
  generalize S.C D = C
  obtain ⟨c, -⟩ := w589918 D
  obtain ⟨k, w⟩ := (v381367 C).full
  obtain ⟨ζ, z, G⟩ := w942977 D C c k w
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (w059456 D).2.2 ⊤ D.y₀ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, L.w889875⟩⟩
  obtain ⟨al, w066701⟩ := w066701 D y cm
  obtain ⟨N₀, Δ, w314287, core⟩ := core D y cm.1 al
  obtain ⟨c1, w066701⟩ := w066701 N₀ w314287
  obtain ⟨c0, w750059⟩ := w750059 D C c k w ζ z y G cm
  have x1 := w831684 c1 w810138.w250134.w036596.w497977.v011996
  obtain ⟨c2, h2⟩ := (x1.add (w831684 (D.n ^ 2) ((w810138.w250134.w036596.w497977.const 3).mul (w831684 3 x1)))).add (w831684 c0 (x1.add (w810138.w250134.w036596.w497977.const 2)))
  refine ⟨ζ, Fintype.card (w529675 C c), G.1, c2, fun Z N w749787 n0 w971215 => ?_⟩
  obtain ⟨l, q, O, lp, w447730, w900349, lq, q0, w764055, w161593, w753680, fl⟩ := w066701 Z N w749787 n0 w971215
  obtain ⟨r, p, w575353, p1, p2, w042049⟩ := w750059 q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  replace h2 := h2 Z w749787
  dsimp only at h2
  have w747348 : (3 * q ^ 3) ^ D.n ^ 2 ≤ (3 * (Z ^ c1) ^ 3) ^ D.n ^ 2 := by gcongr
  have w583709 : (q + 2) ^ c0 ≤ (Z ^ c1 + 2) ^ c0 := by gcongr
  have w462446 := Nat.le_of_dvd q0 lq
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have w589363 : ∀ γ ∈ D.w499190 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (v089970 γ x) i = D.w825404 (v930430 D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have w456755 : ∀ α, D.v463352 D α → ∀ γ ∈ D.w499190 3, ∀ a, ∀ x ∈ D.X, r * (z * w128421 C c k α a (v089970 γ x)) =
      (D.w825404 (v930430 D γ) x ^ k) ^ j * (r * (z * w128421 C c k (α * w430843 γ) a x)) := fun α i γ g a x b => by
    have := (w733844 cn (aut γ g) b).1
    rw [((w221899 D C c k w α i a).2 γ g x b).2, w964983.v276258, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (w427199 D.n ℚ), ∀ α, α ∈ 𝒜 ↔ w387423 D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (w059768 (C.θ 3 x)) (r * (z * w128421 C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have w322672 : ∀ α ∈ 𝒜, ∀ γ ∈ D.w499190 3, α * w430843 γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (w893910 (aut γ g) b)
    rw [w456755 α ((h𝒜 α).1 h).1.1.1 γ g a x b, v362421 p2 (w589363 γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (w733844 cn (aut γ g) b).1))⟩
  refine ⟨l, lp, w447730, by omega, w900349, w501155 D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * w128421 C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, by omega⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (w902096 D).smul_mem ((w902096 D).smul_mem
      (w221899 D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨w322672 α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, w933133.w259692 p1 (by omega), fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((w221899 D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [w456755 α ((h𝒜 α).1 h).1.1.1 γ g _ x b, w589363 γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (w902996 G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, w265582, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, w387164, w136914⟩, -, -, w807418⟩ := m0 D (w234091.w964141 C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨w783540 D C σ _ _ u _ _ v α β q mk mk' w265582 i d, fun a t b => ?_⟩, ⟨_, _, v, mk', w265582⟩, fun i a => ?_⟩
    · have w654583 := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (w234091.w964141 C).tot (3 * M) _ _ _ u' w654583 (dvd_mul_right _ _) w387164 t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((w807418 _ _ _ w654583 (dvd_mul_right _ _) ((w136914 _ w654583 _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (w059768 (C.θ 3 t')) = w059768 fun i => σ (C.θ 3 t' i) from
        RingHom.ext (w214489 σ.toRingHom _)] at this
      rw [s2, mul_left_comm, v362421 p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, v362421 p2 (t := C.θ 3 x) (t' := w810138.F.v343061 (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [w575353.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := v599491 lp w161593
  have w652651 := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v w753680 (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) w652651)) (fun a i j => (lt _).2 (w652651.trans (b a i j)))
    (fun a h i => (lt _).2 (w652651.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, g2, w731638⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (w322672 g ((h𝒜 g).2 ⟨g1, w042049 g g1 g2⟩) _ (inv_mem δ.2))
  have w476996 : ∀ γ, (v930430 D γ).map σ = v930430 D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [w766167 cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, w476996, w476996]
  exact v347674 ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs w731638 i j

end w581521.w624951.w800264
