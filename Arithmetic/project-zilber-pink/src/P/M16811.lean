import P.M88921
import P.M92253

set_option autoImplicit false
noncomputable section
namespace w581521.v132643.B
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 MvPolynomial w581521.w701186
open w581521.w934757 (w176056)
open w581521.v974137.T (w626910)
open w933418 (w940399 v159054 w277309 v083616 v921748 w151962 w605271 w488775 w467740 v836415)
variable {T : w534253} {D D' : w063846} {o : w057085 T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.v410370} {m : T.w558391} {x x' : T.X}
  {d M N a j p w : ℕ} {A : Subgroup T.G} {v : v921748 p} {i : Fin (C.r 3)} {y y' : w295602 D'.n ℝ} {F : w295602 D'.n ℝ → ℂ} {V : ValuationSubring ℂ}

theorem w200466 {ι : Type} [Fintype ι] (b : ι → T.R) (fx : ∀ I, b I ∈ T.v062926 m.Γ) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    w274932 fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.w300491 V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose N hN using fun c : m.χ => m.w570589 m.op.1 _ (Set.range_subset_iff.2 fx) (w409063 _).one_mem
    (fun x q => let ⟨I, z⟩ := n x; absurd (q _ ⟨I, rfl⟩) z) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine w770691 (w283471 (w858985 fun I => w104249 m (fx I)) (w858985 fun c => w858985 fun I => w009661 m (a c I))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => by_contra fun q => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x)] at this
  have s := fun I => m.w082776 (T.ev x : T.R →+* ℂ) V (m.w321603 z) (j ⟨c, k⟩ I)
  exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => by_contra fun r => q ⟨I, (w957699 (s I) (m.w321603 z _ (i I))
    ((w626910 V (mul_mem (s I) (m.w321603 z _ (i I)))).2 r)).2⟩).ne this
theorem w240573 (sp : w536639) (m : T.w558391) : w274932 fun p V => v169275.w161820 m V p :=
  let ⟨K, π, s, d, k⟩ := sp T m; w770691 (k K le_rfl d.1).2 fun _ _ hp _ g => ⟨hp, K, π, s, d, g⟩
theorem w373013 {f} (k : f ∈ m.A V ⊤) (dg : T.v593690 j f) :
    ∃ P : MvPolynomial m.κ V, P.IsHomogeneous j ∧ ∀ x, T.ev x f = aeval (fun i => T.ev x (m.z i)) P := by
  classical
  obtain ⟨P, e⟩ := m.w349825 (S := (aeval (R := V) fun i x => T.ev x (m.z i)).range.toSubring.comap (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))
    (fun c q => ⟨.C ⟨c, q⟩, (aeval_C _ _).trans (_root_.funext fun x => ((T.ev x).commutes c).symm)⟩) (fun i => ⟨X i, aeval_X _ _⟩) k
  have q : ∀ x c (r : V), aeval (fun i => T.ev x (m.z i)) (monomial c r) = r * T.ev x (m.v454453 c) := fun x c r => by
    simp [aeval_monomial, w558391.v454453, Finsupp.prod]
  refine ⟨_, homogeneousComponent_isHomogeneous j P, fun x => (w784172 (a := fun c : P.support => (P.coeff c).1) (b := fun c => m.v454453 c) dg
    (fun x => ?_) x).trans ?_⟩
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x (m.v454453 c)]
    simp only [← q, ← map_sum, ← P.as_sum]
    exact (congrFun e x).symm.trans (w242124 _ P x)
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x ((T.w868153 (m.v454453 c)).coeff j), homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [w929262 (m.w037928 c), Polynomial.coeff_monomial, q]
    split_ifs <;> simp
theorem w298596 {h : MvPolynomial _ v.V} (k : h.IsHomogeneous j) (i) : w488775 v C 3 i fun y => aeval (fun j => C.θ 3 y j / C.θ 3 y i) h :=
  ⟨fun y q => (aeval_algebraMap_apply ℂ (fun l => (⟨_, q.2.2.1 l⟩ : v.V)) h).symm.subst (motive := (· ∈ v.V)) (Subtype.prop _),
    fun y _ n => ⟨j, _, X i ^ j, k.map (algebraMap _ ℂ), isHomogeneous_X_pow i j, by simp [n], fun y _ n => by
      simp only [map_pow, eval_X, ← w176056 k, div_mul_cancel₀ _ n, eval_map, ← aeval_def]⟩⟩
namespace w145145
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : w145145 o α C m v w b) (w208129 : w329567)
include c
theorem w958002 (ta : w193571) : m.w862183 v.V m.Γ := ta T m _ p c.w113447 _ ⟨m.op.1, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩
  (by rw [Subgroup.relIndex_self]; exact c.w113447.1.not_dvd_one)
theorem w775817 (q : w467740 v C N j y y') : ∃ x x', v749107 o α x = y ∧ v749107 o α x' = y' :=
  let ⟨_, s, t, _⟩ := q; let ⟨x, e, _⟩ := c.w901199 s; let ⟨x', e', _⟩ := c.w901199 t; ⟨x, x', e, e'⟩
include w208129
theorem w955998 (p0 : 0 < N) (t0 : 3 ∣ N) (w236842 : w488775 v C N i F) {S} (l : w463245 o α S A) (s : ∀ γ ∈ S, γ ∈ D'.w499190 N) (e : v080436 m v.V p A)
    (k : m.w300491 v.V x) (q : w151962 v C i (v749107 o α x) ∧ v.V.valuation (F (v749107 o α x)) = 1) : ∃ j, ∃ f ∈ m.B v.V A, T.v593690 j f ∧
      v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.w300491 v.V x' → m.v542217 w340002 x' → v.V.valuation (T.ev x' f) = 1 →
        w151962 v C i (v749107 o α x') ∧ v.V.valuation (F (v749107 o α x')) = 1 :=
  let ⟨j, f, w674330, w399631, w514551, w532452⟩ := w172432 w208129 e (c.v688623 p0 t0 w236842 l fun γ r _ => w974903 p0 t0 w236842 (s γ r)) k (c.w126508 k q.1) q.2
  ⟨j, f, w674330, w399631, w514551, fun x' r t u => (w532452 x' r t u).imp_left (c.w730079 r)⟩
theorem v401834 (fr : w021657) (ta : w193571) (p1 : 0 < M) (t1 : 3 ∣ M) (l₀ : w816164 o α M m.Γ) (p0 : 0 < N) (t : M ∣ N)
    (l : w463245 o α (v836415 v D' N j) A) (w368920 : m.w862183 v.V A) : (∀ y y', w467740 v C M 0 y y' → ∃ γ ∈ D'.w499190 M, w467740 v C N j (v089970 γ y) y') ∧
      (∀ y, ∀ γ ∈ D'.w499190 M, w467740 v C N j (v089970 γ y) y → γ ∈ v836415 v D' N j) ∧ ∀ y y', w467740 v C N j y y' → w467740 v C M 0 y y' := by
  have le := w611582 l₀ t l
  have s0 := c.w497300 p1 t1 w208129 (w227643 l₀) le_rfl (c.w958002 ta)
  have s1 := c.w497300 p0 (t1.trans t) w208129 l le w368920
  have op := (c.v121055 p0 l).2.1
  refine ⟨fun y y' q => ?_, fun y γ k q => ?_, fun y y' q => ?_⟩
  · obtain ⟨x, x', rfl, rfl⟩ := c.w775817 q
    obtain ⟨s, s', k⟩ := (s0 _ _).1 q
    obtain ⟨B, r, u⟩ := m.w502688 op
    obtain ⟨g, z, k⟩ := (fr T m _ p c.w113447 B).2 u _ _ k
    exact ((l₀ g).1 z).imp fun γ => And.imp_right fun e => w698027 e x ▸ (s1 _ _).2 ⟨s, s', T.w067924 g s x ▸ w218201 r k⟩
  · obtain ⟨-, x, -, rfl⟩ := c.w775817 q
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o k
    obtain ⟨s, s', q⟩ := (s1 _ _).1 (w698027 r x ▸ q)
    have z := (l₀ g).2 ⟨γ, k, r⟩
    obtain ⟨n, u⟩ := w663301 q.1
    have w674330 := w811219 q (m.w152723 le (m.w643224 _ n))
    have u' := w139877 w674330 u
    have e : (s' * s⁻¹).1 = (T.ev (s • g • x) (m.z n))⁻¹ * T.ev (s' • x) (m.z n) := by
      rw [eq_inv_mul_iff_mul_eq₀ (w004220 u), w395293, w395293, w952881 (m.w053239 n) z, mul_right_comm, ← Units.val_mul, mul_comm s', mul_inv_cancel_left]
    have := w005797 q (t := s' * s⁻¹) (t' := 1) (by
      rw [e, Units.val_one, ← inv_mul_cancel₀ (w004220 u')]; exact mul_mem (w347764 w674330 u) (w864300 w674330.2.1)) (by simp only [e, map_mul, map_inv₀, u, u']; simp)
    rw [mul_smul, inv_smul_smul, one_smul, ← T.w067924] at this
    obtain ⟨γ', w399631, w514551⟩ := (l g).1 ((fr T m _ p c.w113447 A).1 op le w368920 g z _ this)
    exact w080466 c.hk.choose_spec (w514551.symm.trans r) ▸ w399631
  · obtain ⟨x, x', rfl, rfl⟩ := c.w775817 q
    exact (s0 _ _).2 (((s1 _ _).1 q).imp fun _ => Exists.imp fun _ => w218201 le)
end w145145
section
variable {e : m.κ ≃ (Fin (a + 1) → Fin (C.r 3))} (c : w145145 o α C m v 0 fun I => m.z (e.symm I))
include c
theorem w225675 (q : w151962 v C i y) : ∃ x, v749107 o α x = y ∧ m.w300491 v.V x ∧ ∀ I, T.ev x (m.z (e.symm I)) = ∏ l, C.θ 3 y (I l) / C.θ 3 y i := by
  obtain ⟨x, rfl, k⟩ := c.w901199 q
  have u := c.w126508 k q
  exact ⟨(Units.mk0 _ (w004220 u))⁻¹ • x, w199244 _ _, k.v791575 (by simp [u]), fun I => by
    rw [w395293, (c.vr x).eq q.2.1 I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (w004220 u)]⟩
theorem v040221 (w208129 : w329567) (ta : w193571) (l : w816164 o α 3 m.Γ) (y y') : w467740 v C 3 0 y y' ↔ ∃ i, w151962 v C i y ∧ w151962 v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1 := by
  refine ⟨Exists.imp fun i q => ⟨q.1, q.2.1, fun j => ?_⟩, fun ⟨i, q, q', r⟩ => ?_⟩
  · have w236842 := w298596 (v := v) (isHomogeneous_X _ j) i
    simpa only [aeval_X] using q.2.2 _ (by rwa [pow_zero, mul_one]) fun γ k _ => w974903 three_pos dvd_rfl w236842 k.1
  obtain ⟨x, s, k, z⟩ := w225675 c q
  obtain ⟨x', s', k', z'⟩ := w225675 c q'
  obtain ⟨-, _, _, _, -, g⟩ := c.w113447
  refine s ▸ s' ▸ c.w679049 three_pos dvd_rfl w208129 (w227643 l) le_rfl (c.w958002 ta) ⟨k, k', fun f t => (m.w349825 (S := (w779472 v.V).comap (w855738 x x'))
    (fun a u => ?_) (e.symm.surjective.forall.2 fun I => ?_) (g.v308409 (m.w708764.1 t).1 (m.w708764.1 t).2)).2.2⟩ <;>
      change (T.ev x _, T.ev x' _) ∈ w779472 v.V
  · rw [AlgHom.commutes, AlgHom.commutes]; exact w864300 u
  · rw [z, z', prod_mk_prod]
    exact prod_mem fun _ _ => ⟨q.2.2.1 _, q'.2.2.1 _, r _⟩
theorem w794109 {f} (k : f ∈ m.A v.V ⊤) (dg : T.v593690 j f) : ∃ k h, IsHomogeneous h k ∧ ∀ x, m.w300491 v.V x →
    (w933418.w265173 v C h (v749107 o α x) ↔ v.V.valuation (T.ev x f) = 1) := by
  obtain ⟨P, w674330, w399631⟩ := w373013 k dg
  obtain ⟨Q, w630743, w367541⟩ := w972854 v.V (w674330.rename_isHomogeneous (f := e))
  refine ⟨_, Q, w630743, fun x r => ?_⟩
  have := fun i (q : w151962 v C i (v749107 o α x)) => congrArg v.V.valuation (w367541 (fun l => _ / _) _ _ ((c.vr x).eq q.2.1))
  simp only [aeval_rename, Function.comp_def, e.symm_apply_apply, ← w399631, map_mul, map_pow] at this
  exact ⟨fun ⟨i, q, u⟩ => by rw [this i q, u, c.w126508 r q, one_pow, one_mul], fun u => (c.w512543 r).imp fun i q => ⟨q, by
    rw [← u, this i q, c.w126508 r q, one_pow, mul_one]⟩⟩
end
theorem w159904 (w109143 : w810138.F.w410957) (w059456 : w581521.F.w406020) (w858088 : w581521.F.w600746) (w456816 : w968467) (w208129 : w329567) (w845117 : w930257) (sp : w536639) (sr : w830746) (w747348 : w992922)
    (fr : w021657) (ta : w193571) : w243304.w363655 := by
  intro D C M T o m p0 t0 is
  obtain ⟨d, h⟩ := w578897 D
  have e : ∀ x, o.pr x = v749107 (D' := D) o 1 x := fun x => (w221738 _).symm
  obtain ⟨T', o', q⟩ := w845117 D 2 (fun _ => D) (fun _ => C) (fun _ => 1) ![3, M] two_pos
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, three_pos, dvd_rfl⟩, ⟨d, h⟩, p0, t0⟩)
  obtain ⟨m₃, i₃⟩ : ∃ m, Is o' 1 C 3 m := q 0
  obtain ⟨m', i'⟩ : ∃ m, Is o' 1 C M m := q 1
  obtain ⟨A', l', w517423, -⟩ := (w747348 T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := w065231 w456816 h i₃
  obtain ⟨A₃, l₃⟩ := w807546 (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := w597279 h p0 t0 is w456816 3 A₃ three_pos dvd_rfl l₃
  simp only [w243304.w956790, e, Set.mem_setOf_eq]
  refine ⟨fun y k => w798962 h p0 t0 is k.1 (w234091.v747052.w183156 w109143 w059456 w858088 C p0 t0 k), w770691 (w283471 (w283471 (w240573 sp m) (w240573 sp m₃))
    (w283471 (w200466 (m := m) b (fun I g k => (dg I).2 g ((l₃ g).2 (((is.w499190 g).1 k).imp fun _ => And.imp_left fun s => w234091.w912113 t0 s)))
      fun x => let ⟨l, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (w296547 (o := o) h x)); ⟨_, ((vr x).v164908 l).2 n⟩)
      (w283471 ((sr T' m₃ m').1 1) (Q := fun p _ => ¬ p ∣ A'.relIndex m₃.Γ) ⟨_, Nat.pos_of_ne_zero (m₃.op.2 _ w517423.op), fun _ _ k _ _ => k⟩)))
    fun p V hp _ ⟨⟨w113447, w726247⟩, un, iso, nd⟩ lt => ?_⟩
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
