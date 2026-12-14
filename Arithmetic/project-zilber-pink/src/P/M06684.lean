import P.M04964
import P.M80438
import P.M81188
import P.M97992
import P.M16811
import P.M94744
import P.M84293

set_option autoImplicit false
noncomputable section
namespace w399838.M.w404568
open MvPolynomial w399838.K w060607 w581521 w581521.w397618 w581521.w397618.w534253.w558391 w399838.w693945
open w581521.w397618.w534253 hiding X ext
variable {T : w534253} {m : T.w558391} {R : ℕ} {ι : Type} {b : ι → T.R}
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w531433 {κ : Type} [Fintype κ] (B : w524132 R) (n : Fintype.card κ ≤ R) {G : (κ → ℂ) → Prop} (g : w671894 R G) {P : ι → MvPolynomial κ ℂ}
    (p : ∀ I, v071449 R (P I)) (s : Finset κ) : w108942 w884241 (A 1 R) fun O (_ : Unit) => ¬ ∃ u, G u ∧ (∀ i, u i ∈ O.1 ∧ (i ∈ s → O.1.valuation (u i) = 1)) ∧
      ∀ I, ¬ O.1.valuation (eval u (P I)) = 1 := by
  classical
  have : w219439 (w407511 B) (Fintype.card κ) 0 := ⟨n⟩
  have := (w673381.v376620 (s := w407511 B) g).w321856.comp
  have := fun I => v921748.w130823 (s := w407511 B) (p I)
  exact w078961 B
theorem w981867 [Fintype ι] (h : v132643 m R) (s : ∀ I, w467740 m R (b I)) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    Ab (A 1 R) fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.w300491 V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose P p e using s
  have ev : ∀ x I, T.ev x (b I) = eval (w594299 m x) (map (algebraMap w340002 ℂ) (P I)) := fun x I => by rw [e, comp_aeval_apply, eval_map]; rfl
  obtain ⟨N, p0, o⟩ := v132643.B.w200466 (m := m) b (fun I => (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨_, (e I).symm⟩)) n
  refine fun q hq l V v => ⟨fun I => ?_, fun x k => by_contra fun z => ?_⟩
  · rw [e, (P I).as_sum, map_sum]
    exact sum_mem fun μ _ => by
      rw [aeval_monomial]
      exact mul_mem (w320738 _ (w152416 (K.P.w174985 (algebraMap w340002 ℂ) ((p I).2 μ)) q hq ((v381367 le_rfl).trans_lt l) V v :))
        (prod_mem fun i _ => pow_mem (m.w643224 _ _) _)
  obtain ⟨c, c1, c2⟩ := (w074953.1 k).2
  refine v783589.v863990 _ (fun O _ => ¬ ∃ u, u ∈ Set.range (w594299 m) ∧ (∀ i, u i ∈ O ∧ (i ∈ c.support → O.valuation (u i) = 1)) ∧
    ∀ I, ¬ O.valuation (eval u (map (algebraMap w340002 ℂ) (P I))) = 1) (w641148 h.1) (w531433 h.1 h.2.1 h.2.2.2.2.2 (fun I => ⟨le_trans (Finset.sup_mono
      (support_map_subset (algebraMap w340002 ℂ) (P I))) (p I).1, fun μ => by rw [coeff_map]; exact K.P.w174985 _ ((p I).2 μ)⟩) _) (fun n => ?_) q hq l V v
    ⟨_, ⟨x, rfl⟩, fun i => ⟨k.1 i, c2 i⟩, fun I t => z ⟨I, ev x I ▸ t⟩⟩
  obtain ⟨q, hq, l, O, v, -⟩ := Z.w404568.w031609 1 (N + n) one_pos
  refine ⟨q, hq, by omega, O, v, ?_⟩
  rintro ⟨_, ⟨x, rfl⟩, u, z⟩
  obtain ⟨I, t⟩ := (o q hq (Nat.not_dvd_of_pos_of_lt p0 (by omega)) O v).2 x (w074953.2 ⟨fun i => (u i).1, c, c1, fun i => (u i).2⟩)
  exact z I (ev x I ▸ t)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w704927 (B : w524132 R) {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ} {f : ι → Fin a → Fin r}
    {f' : m.κ → Fin a' → Fin r'} {π : T.X → Y} (p : ∀ x, π x ∈ U) (w592866 : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y) (fx : ∀ I, b I ∈ T.v062926 m.Γ)
    (v : ∀ x, ∃ s ≠ 0, ∀ I, T.ev x (b I) = s * ∏ k, θ (π x) (f I k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, w594299 m x i = s * ∏ k, θ' (π x) (f' i k))
    (g : w671894 R (w547025 U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R) (ξ I J) :
    w816339 ℂ (A 2 (A 1 R)) (w594299 m ξ) (T.ev ξ (b I) / T.ev ξ (b J)) := by
  have k : ∀ x (s : ℂ), s ≠ 0 → T.ev x (b I) / T.ev x (b J) = (∏ k, (s • θ (π x)) (f I k)) / ∏ k, (s • θ (π x)) (f J k) := fun x s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [q, Finset.prod_mul_distrib, mul_div_mul_left, c0, n]
  refine ((v783589.w180934 (m.κ → ℂ) ℂ _ (w641148 B) (v381367 (by simpa [v811181, v405338.ι] using l.2.2.2.2)) (P.v224196 (w641148 B) (k := 1)) (fun _ u => ∃ p q s, w547025 U θ' θ (p, q) ∧
    ¬ s = 0 ∧ (∀ i, u.1 i = s * ∏ k, p (f' i k)) ∧ (∏ k, q (f J k) = 0 → u.2 = 0) ∧ (¬ ∏ k, q (f J k) = 0 → u.2 * ∏ k, q (f J k) = ∏ k, q (f I k)))
      ?_ () _ _ ?_).2 ((Set.countable_singleton (T.ev ξ (b I) / T.ev ξ (b J))).mono ?_)).1
  · generalize w547025 U θ' θ = G at g
    have : w219439 (w407511 B) r 0 := ⟨l.1⟩
    have : w219439 (w407511 B) r' 0 := ⟨l.2.1⟩
    have : w219439 (w407511 B) a 0 := ⟨l.2.2.1⟩
    have : w219439 (w407511 B) a' 0 := ⟨l.2.2.2.1⟩
    have : w219439 (w407511 B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2⟩
    have := (w673381.v376620 (s := w407511 B) g).comp
    exact w078961 B
  · obtain ⟨s, n, w⟩ := v' ξ
    exact ⟨_, _, s, ⟨_, p ξ, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (w i).trans (by rw [one_smul]),
      fun z => (k ξ 1 one_ne_zero).trans (div_eq_zero_iff.2 (.inr z)), fun z => (eq_div_iff z).1 (k ξ 1 one_ne_zero)⟩
  rintro d ⟨_, _, s, ⟨y, o, t', t, n', n, ⟨⟩⟩, s0, q, z, z'⟩
  obtain ⟨x, w⟩ := w592866 y o
  obtain ⟨c, c0, w'⟩ := v' x
  obtain ⟨u, e⟩ : ∃ u : ℂˣ, w594299 m ξ = w594299 m (u • x) := ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0),
    _root_.funext fun i => (q i).trans (Eq.trans (by
      rw [show T.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
      simp [Finset.prod_mul_distrib, mul_assoc]) (w395293 _ x i).symm)⟩
  replace e : ∀ I, T.ev ξ (b I) = T.ev (u • x) (b I) := fun I => by
    obtain ⟨P, i⟩ := (aeval m.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (fx I)))
    rw [← i, comp_aeval_apply, comp_aeval_apply]; exact congrArg (aeval · P) e
  rw [Set.mem_singleton_iff, e, e, k _ t n, w]
  exact (em _).elim (fun y => (z y).trans (div_eq_zero_iff.2 (.inr y)).symm) fun y => (eq_div_iff y).2 (z' y)
theorem w955569 {n : ℕ} (B : w524132 R) : w599178 R (1 : w427199 n ℚ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  exacts [Int.cast_one (R := ℚ) ▸ w511838 (by exact_mod_cast P.v224196 B (k := 1)) (P.v224196 B), w031921 (P.v224196 B)]
end w399838.M.w404568
namespace w581521.v132643.B
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 MvPolynomial w581521.w701186 w399838 w399838.w693945
open w933418 (w940399 v159054 w277309 v083616 v921748 w151962 w605271 w488775 w467740 v836415)
theorem w415273 {F : ℕ → ℕ} (g : w265480 F) (fl : w581521.F.w249175) (w456816 : w968467) (w208129 : w329567) (w747348 : w992922) (fr : w021657) (ta : w193571) {S : w911996} (nm : w451509 F S) (w845117 : M.w930257 F S)
    (hk : M.w342847 F S) (sp : M.w337583 F) (sr : M.w830746 F) (w853816 : M.w273120 F) (w951289 : M.w017648 F) : M.w363655 (w733626 F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩
  obtain ⟨B, -, ⟨p0, t0, w702372⟩, ms, d, h⟩ := I.sz
  have is := I.is
  have w166225 : w399838.v080436 3 R := ⟨three_pos, dvd_rfl, K.P.v224196 B.1⟩
  have e : ∀ x, o.pr x = v749107 (D' := D) o 1 x := fun x => (w221738 _).symm
  obtain ⟨T', o', q⟩ := w845117 D R 2 (fun _ => D) (fun _ => 1) ![3, M] two_pos (K.P.v224196 B.1) B
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, B, w166225⟩, ⟨d, h⟩, B, p0, t0, w702372⟩)
  obtain ⟨m₃, I₃⟩ : ∃ m, w399838.M.w231743 (F R) o' 1 (S.C D) 3 m := q 0
  obtain ⟨m', I'⟩ : ∃ m, w399838.M.w231743 (F R) o' 1 (S.C D) M m := q 1
  have w779923 := nm.w779923 D D 1 0 M 3 R B B ⟨p0, t0, w702372⟩ w166225 (w399838.M.w404568.w955569 B.1) (fun _ => w060607.w031921 (K.P.v224196 B.1)) ⟨fun x => by simp,
    ⟨by simp [ad], eq_bot_iff.2 (Submodule.span_le.2 (by
      rintro _ ⟨x, -, x', b, rfl⟩
      obtain rfl : x' = 0 := (show D.v804134 0 ≤ ⊥ from sInf_le ⟨fun _ _ _ t => t ▸ mulVec_zero _, zero_mem _⟩) b
      exact mulVec_zero _))⟩, fun y k => by rwa [add_zero, show w343542 1 *ᵥ y = y from w221738 y]⟩
  have w648733 := (hk _ _ _ _ _ _ _ _ I₃).1 _ _ _ m' 1 1 I' (w399838.M.w404568.w955569 I'.sz.1.1) (by rw [map_one])
  have cm := (hk _ _ _ _ _ _ _ _ I).2
  obtain ⟨⟨w080042, ⟨w, w247127, -, w579066, w187560, -, w850106⟩, -⟩, i₃, i', s₃, s'⟩ := And.intro (nm.nm D 3 R B w166225) (And.intro I₃.is (And.intro I'.is
    (And.intro I₃.sz.2.2.2.1 I'.sz.2.2.2.1)))
  clear I I₃ I' q
  generalize S.C D = C at *
  obtain ⟨A', l', w517423, al⟩ := (w747348 T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := w065231 w456816 h i₃
  obtain ⟨A₃, l₃⟩ := w807546 (D' := D) o 1 3
  have := w456816 T D D o 1 C M m 3 w ⟨d, h⟩ p0 t0 is three_pos dvd_rfl ⟨w579066, fun j f => ⟨w850106 j f, fun ⟨P, a, b⟩ =>
    w964983.v715206.w212795 fl (w240050.K.w029398 w187560 a) b⟩⟩ A₃ l₃
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 w579066
  obtain ⟨a, w986238⟩ := Nat.exists_eq_add_one.2 T.kpos
  have a1 := (w986238.ge.trans ms.1.2.2.2.2.1).trans (g.m768693 R)
  rw [w986238] at this
  obtain ⟨b₀, s, q, -⟩ := this
  have ne := fun x => Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (w296547 (o := o) h x))
  have v₀ : ∀ x, w772616 (fun I => T.ev x (b₀ I)) (C.θ 3 (v749107 o 1 x)) := fun x => ⟨s x, ((q fun _ => (ne x).choose).2.2 x).1, fun I => ((q I).2.2 x).2⟩
  have fx := fun I γ k => (q I).2.1 γ ((l₃ γ).2 (((is.w499190 γ).1 k).imp fun _ => And.imp_left fun s => w234091.w912113 t0 s))
  obtain ⟨ξ, w507285⟩ := (w853816 T m R ms.1).2.1
  obtain ⟨r1, a', a2, f', v'⟩ := w399838.M.w404568.v958399 is (ms.1.2.1.trans (g.m768693 R))
  have B' : w524132 (F R) := B.1.trans (g.m768693 R)
  obtain ⟨c, c0, w942729⟩ := w951289 T m _ (ms.1.up (v381367 (v381367 (g.m768693 R)))) _ b₀ ξ _ (v381367 (v381367 w247127)) (v381367 (by simpa using w857491 (j := 0) B' w080042 a1)) w507285 (fun I => ⟨fx I, (q I).1,
    w399838.M.w404568.w704927 B' (f := id) (π := o.pr) w719578 (fun y k => ⟨o.sec y, fun u => ((o.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o.sc y k).1⟩) fx
      (fun x => by simp only [add_zero]; exact v₀ x) v' w779923 ⟨w080042, r1, a1, a2, ms.1.2.1.trans (g.m768693 R)⟩ ξ I⟩)
    fun x => let ⟨l, n⟩ := ne x; ⟨_, ((v₀ x).v164908 l).2 n⟩
  obtain ⟨b, dg, vr, w942729⟩ : ∃ b : (Fin (a + 1) → Fin (C.r 3)) → T.R, (∀ I, T.v593690 (w + 1) (b I) ∧ True) ∧ (∀ x, w772616 (fun I => T.ev x (b I)) (C.θ 3 (v749107 o 1 x))) ∧
      ∀ I, w399838.M.w467740 m (F (F (F R))) (b I) := ⟨fun I => c • b₀ I, fun I => ⟨by simpa [Algebra.smul_def] using w288762 (w185959 c) (q I).1, trivial⟩,
    fun x => let ⟨s, n, e⟩ := v₀ x; ⟨c * s, mul_ne_zero (fun z => c0 (Subtype.ext z)) n, fun I => (map_smul _ _ _).trans
      ((congrArg (c.1 * ·) (e I)).trans (mul_assoc _ _ _).symm)⟩, fun I => (w942729 I).up (g.mono ((w400815.trans_le (w743159 (by omega))).trans (g.le _)))⟩
  simp only [w243304.w956790, e, Set.mem_setOf_eq]
  refine ⟨fun y k s => (cm y k s).imp fun _ => And.imp_right (·.up (g.w382937 1)), fun p hp z V lt _ => ?_⟩
  have w113447 := sp T m R ms p hp ((g.w382937 1).trans_lt z) V lt
  have w726247 := sp T' m₃ _ s₃ p hp ((g.w382937 2).trans_lt z) V lt
  have un := w399838.M.w404568.w981867 (ms.1.up ((g.m768693 _).trans ((g.m768693 _).trans (g.m768693 _)))) w942729 (fun x => let ⟨l, n⟩ := ne x; ⟨_, ((vr x).v164908 l).2 n⟩) p hp
    ((((w743159 (by omega)).trans (g.le _)).trans (g.w382937 4)).trans_lt z) V lt
  have iso := ((sr T' m₃ _ (s₃.1.up (g.m768693 _))).1 m' 1 (s'.1.up (g.m768693 _)) w648733).2.2.2 p hp ((g.w382937 3).trans_lt z) V lt
  have nd := al p hp (w399838.M.w336578 g R D.n p0 B.2.1.1 w702372 B.1 p hp ((g.w382937 1).trans_lt z) V lt)
  replace c₃ := c₃ p ⟨V, lt⟩ w726247
  have c : w145145 o 1 C m ⟨V, lt⟩ w b := ⟨⟨d, h⟩, w597279 h p0 t0 is w456816, w113447, fun I => ⟨(dg I).1, un.1 I⟩, vr, un.2, fun x => by
    obtain ⟨x', r⟩ := w814263 h o' (w296547 (o := o) h x)
    rw [w759521 h p0 t0 is, ← r, ← w759521 h p0 t0 i', ← c₃.w583643]
    exact exists_congr fun t => by simpa only [one_smul] using iso.2 (t • x')⟩
  refine ⟨w113447, fun x => (c.w583643 x).symm, fun k P hP x r ⟨i, s⟩ => ?_, ?_, fun N j A co l w368920 => ?_⟩
  · obtain ⟨j, f, w674330, w399631, w514551, w532452⟩ := c.w955998 w208129 three_pos dvd_rfl (w298596 hP i) (S := D.w499190 M) is.w499190 (fun _ s => w234091.w912113 t0 s)
      ⟨w113447, m.op.1, le_rfl, c.w958002 ta⟩ r s
    exact ⟨j, f, w674330, w399631, w514551, fun x' r t u => ⟨i, w532452 x' r t u⟩⟩
  · rintro rfl
    obtain ⟨_, _, z⟩ := w065231 w456816 h is
    exact ⟨v040221 (z p _ w113447) w208129 ta is.w499190, fun _ _ => w794109 (z p _ w113447)⟩
  have n0 : 0 < N := Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using co)
  have p1 := Nat.mul_pos p0 n0
  replace l : w463245 o 1 (v836415 ⟨V, lt⟩ D (M * N) j) A := fun g => by simpa only [Matrix.one_mul, Matrix.mul_one] using l g
  have le := w611582 is.w499190 (Dvd.intro _ rfl) l
  obtain ⟨w674330, w399631, w514551⟩ := c.v401834 w208129 fr ta p0 t0 is.w499190 p1 (Dvd.intro _ rfl) l w368920
  obtain ⟨w630743, w367541, -⟩ := c₃.v401834 w208129 fr ta three_pos dvd_rfl i₃.w499190 p0 t0 (w227643 l') (ta _ _ _ _ w726247 _ w517423 nd)
  refine ⟨fun y y' s => ⟨?_, fun γ k s => w399631 y γ (w367541 y γ k (w514551 _ _ s)).1 s⟩, c.w497300 p1 (t0.mul_right _) w208129 l le w368920, fun i F w236842 x =>
    c.w955998 w208129 (Nat.mul_pos three_pos n0) (Dvd.intro _ rfl) w236842 l (fun _ s => w234091.w912113 (mul_dvd_mul_right t0 N) s.1)
      ⟨w113447, (c.v121055 p1 l).2.1, le, w368920⟩⟩
  obtain ⟨γ, k, s⟩ := w630743 _ _ s
  obtain ⟨γ', k', s⟩ := w674330 _ _ s
  exact ⟨γ' * γ, mul_mem (w234091.w912113 t0 k') k, (v286093.w963817 γ' γ y).symm ▸ s⟩

end w581521.v132643.B
