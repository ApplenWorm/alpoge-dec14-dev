import P.M04946
import P.M35742

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w643057
open Matrix w581521.w933418 w128585 IsLocalRing
open w704916 (w911734)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {l N p M : ℕ} {H : w692049.w555103 s.N l} {v : v921748 p}
  {y y' : w295602 D.n ℝ} {a b : W.F}
theorem w007417 {z z' : v.V} : residue v.V z = residue v.V z' ↔ v.V.valuation (z - z' : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]; rfl
theorem w231730 : residue v.V p = 0 := (residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2 v.lt)
variable (W v) in
def w625294 (m : y ∈ D.X) (m' : y' ∈ D.X) : Subring W.F where
  carrier := {a | ∃ z z' : v.V, W.w820043 y a z ∧ W.w820043 y' a z' ∧ residue v.V z = residue v.V z'}
  one_mem' := ⟨1, 1, w328476 m, w328476 m', rfl⟩
  zero_mem' := ⟨0, 0, w558381 m, w558381 m', rfl⟩
  neg_mem' := fun ⟨z, z', a, b, c⟩ => ⟨-z, -z', a.v480196, b.v480196, by rw [map_neg, map_neg, c]⟩
  mul_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z * w, z' * w', a.mul a', b.mul b', by rw [map_mul, map_mul, c, c']⟩
  add_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z + w, z' + w', a.add a', b.add b', by rw [map_add, map_add, c, c']⟩
theorem w643039 {F : Type} [Field F] {U : Subring F} {x : F} (i : IsIntegral U x) (m : x⁻¹ ∈ U) : x ∈ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact zero_mem _
  obtain ⟨f, w097175, z⟩ := i
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, w097175.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_neg_eq] at z
  refine (congrArg (· ∈ U) (mul_right_cancel₀ (pow_ne_zero f.natDegree x0) ?_)).mpr (neg_mem (sum_mem (t := Finset.range f.natDegree)
    fun i _ => mul_mem (f.coeff i).2 (pow_mem m (f.natDegree - (i + 1)))))
  rw [neg_mul, Finset.sum_mul]
  refine (congrArg (x * ·) z.symm).trans ?_
  beta_reduce
  rw [mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i a => ?_)
  rw [inv_pow, pow_sub₀ _ x0 (Finset.mem_range.1 a), mul_inv, inv_inv, mul_assoc, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ x0),
    one_mul, pow_succ', mul_left_comm]
  rfl
variable (A : W.w706838 H N) {m : y ∈ D.X} {m' : y' ∈ D.X}
include A
theorem w860669 (h : a ∈ w625294 W v m m') (n : a ≠ 0) (i : a⁻¹ ∈ W.w503246 y v.V.toSubring) : a⁻¹ ∈ w625294 W v m m' := by
  obtain ⟨z, z', e, e', c⟩ := h
  obtain ⟨w, u, f⟩ := (w529505 m).1 i
  have o : z * ⟨w, u⟩ = 1 := Subtype.ext ((e.mul f).v584265 ((mul_inv_cancel₀ n).symm ▸ w328476 m))
  have r := (residue_ne_zero_iff_isUnit z).2 (.of_mul_eq_one _ o)
  obtain ⟨w', o'⟩ := ((residue_ne_zero_iff_isUnit z').1 (c ▸ r)).exists_right_inv
  have o₁ : (z' : ℂ) * w' = 1 := congrArg Subtype.val o'
  exact ⟨⟨w, u⟩, w', f, eq_inv_of_mul_eq_one_right o₁ ▸ A.v308409 e' (left_ne_zero_of_mul_eq_one o₁),
    mul_left_cancel₀ r (by rw [← map_mul, o, c, ← map_mul, o'])⟩
theorem w671392 : w220534 W.F v.V.toSubring ≤ w625294 W v m m' := w647731 fun c u => ⟨⟨_, u⟩, ⟨_, u⟩, A.w688498 m c, A.w688498 m' c, rfl⟩
theorem w857333 (V : W.w022746 N v) {j S} (L : W.v031281 v.V M j S) {ε : S →+* v.V} (t : W.w300491 y (w427383 v ε)) (h : w467740 v C M 0 y y') :
    S ≤ w625294 W v m m' := by
  obtain ⟨i, c, c', q⟩ := h
  obtain ⟨lv, sl, h, h1, h0, h2, h3⟩ := L.w955998
  have c₀ := A.v157470 (ε := ε.comp (Subring.inclusion L.le)) (t.v163401 L.le)
  have w174531 := ((A.reg y m i).1 c.2.1).1
  have k : W.B v.V.toSubring M i ≤ w625294 W v m m' := fun b u => by
    obtain ⟨g, g1, g2⟩ := V.w222038 M i lv b u
    refine ⟨⟨_, g1.1 y c⟩, ⟨_, g1.1 y' c'⟩, g2 y m c.2.1, g2 y' m' c'.2.1, w007417.2 (q g (by simpa using g1) fun γ w x n z => ?_)⟩
    have e := A.w444696 w.1 u.1 (g2 x n z)
    have f := (((A.val 1 _ (w316940 w.1) i i).2 x n).2 z).1
    rw [A.w423858 (w912113 lv.2 w.1), div_self w174531, w149260] at f
    exact (g2 _ e.1 fun o => by simpa [o] using f.v584265 (w328476 n)).v584265 e
  have fb := A.w723442 lv.2 (w706542 (O := v.V.toSubring) (i := i) (W.i j))
  have w085608 : W.f i (W.i j) ≠ 0 := div_ne_zero (A.w096560 j) w174531
  have k₀ : W.B v.V.toSubring M (W.i j) ≤ w625294 W v m m' := fun b u => w141192 fb w085608 k (w860669 A (k fb) w085608 ((w529505 m).2
    ⟨_, c₀.2.2.1 i, (congrArg (W.w820043 y · _) (inv_div (W.ζ 1 (W.i j)) (W.ζ 1 i))).mpr (A.w674406 m c₀.2.1 i)⟩)) ((w683317 u.2 i).imp fun n w => ⟨mul_mem (pow_mem fb.1 n) u.1, w⟩)
  have hb : h ∈ W.B v.V.toSubring M (W.i j) := ⟨h1, (h3 1 (one_mem _)).elim fun n w => .of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w :)⟩
  have w161593 : w625294 W v m m' ≤ W.w503246 y v.V.toSubring := fun _ ⟨z, _, e, _⟩ => (w529505 m).2 ⟨_, z.2, e⟩
  exact fun b u => w141192 hb h0 k₀ (w860669 A (k₀ hb) h0 (w643039 (w079515 (sup_le (fun x w => (w529505 m).2 ⟨_, (ε ⟨x, w⟩).2, t ⟨x, w⟩⟩)
    ((w671392 A).trans w161593)) h2) ((inv_inv h).symm ▸ w161593 (k₀ hb)))) ((h3 b u).elim fun n w => ⟨_, mul_mem (pow_mem h1 _) (sl u), w⟩)
theorem w133211 (V : W.w022746 N v) {j S} (L : W.v031281 v.V M j S) (c : M.Coprime p) (h : S ≤ w625294 W v m m') : w467740 v C M 0 y y' := by
  have k := sup_le (L.le.trans h) (L.full.trans (sup_le h (w671392 A)))
  choose z z' e e' q using k
  obtain ⟨ε, t⟩ := w051149 v fun x w => ⟨_, (z w).2, e w⟩
  obtain ⟨ε', t'⟩ := w051149 v fun x w => ⟨_, (z' w).2, e' w⟩
  refine ⟨_, A.v157470 (ε := ε.comp (Subring.inclusion le_sup_left)) (t.v163401 _), A.v157470 (ε := ε'.comp (Subring.inclusion le_sup_left)) (t'.v163401 _),
    fun f u _ => ?_⟩
  obtain ⟨n, a, b, w⟩ := V.w265926 M j f L.w955998.1 c (by simpa using u)
  have := w007417.1 (show residue v.V (∑ i, a i * ε (b i)) = residue v.V (∑ i, a i * ε' (b i)) by
    simp only [map_sum, map_mul, fun x => show ε x = z x.2 from Subtype.ext ((t x).v584265 (e x.2)),
      fun x => show ε' x = z' x.2 from Subtype.ext ((t' x).v584265 (e' x.2)), q])
  rw [w y _ t, w y' _ t']
  simpa using this
omit A

theorem w058604 (de : w951829) (w337609 : w877933) (cl : w942839) (he : w594407) (pt : v441779) (co : w911734) : w516009 := by
  intro D C s K W l H N A p _ v V M R _ δ R' _ ι c
  obtain ⟨-, _, -, w368920, ex, w287158, un⟩ := (cl p _ _ _ Fact.out δ.w779923).2 _ ι c
  obtain ⟨d, a₀, b⟩ := v929462 δ de co A
  choose d' hd using fun i => w287158 (d i)
  have dt : ∀ i j, d' i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun i j =>
    (hd i _).trans ((congrArg ι (b.du.1 i j)).trans (by simp [apply_ite ι]))
  have cn := fun i => (b.cn ι (d' i) (ι ∘ a₀ i)).2 (by simp only [dt]; simp)
  obtain ⟨-, w456038, w475049⟩ := co s _ _ _ _ (A.w368920 δ.j).2.1 (w805030 (ι.comp δ.φ) (A.w368920 δ.j).2.2.1) _ (w884072 ι δ.iso.1)
  have w042049 := fun ε => (pt D C s K W l H N A δ.j).2.2 v.V M δ.S ε δ.w797567
  have hs := c.2.1.toIsHausdorff
  refine ⟨⟨R', c.2.1, c.1, _, w368920, d', dt, _, fun i j => congrFun (w456038 _ _ _ _ (cn i) (cn j) fun r => sub_eq_zero.1 (DFunLike.congr_fun
      (un R' (((d' i).toLinearMap ∘ₗ (d' j).toLinearMap - (d' j).toLinearMap ∘ₗ (d' i).toLinearMap).toAddMonoidHom) hs fun r => by
        simp [hd, b.du.2 i j]) r)), w475049 d' _ cn
      ((congrArg (fun m : w427199 s.m R' => IsUnit m.det) (Matrix.ext dt : (of fun i j => d' i (ι (δ.φ ((W.P δ.j).t j)))) = 1)).mpr (by simp)),
    fun x y E => δ.w588642 (x.comp ι) y ∧ E = δ.g.map (w427383 v (x.comp ι)) * W.E δ.j y, fun x x' y E ⟨t, _⟩ e => ?_, ?_, ?_⟩,
    .refl _, c, fun i => ⟨rfl, cn i⟩, fun _ _ _ => Iff.rfl⟩
  · haveI := (w427383 v x).charZero
    haveI : CharZero W.F := algebraRat.charZero _
    refine ((w042049 _).1 fun r z u => (congrArg Subtype.val (e _ fun i => w084031 _ ?_)).trans ((t r).v584265 (u ▸ A.w688498 t.v509008 z))).imp
      fun y' t' => ⟨_, t', rfl⟩
    exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom δ.S.subtype_injective).1 (u ▸ (((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2
      (Algebra.IsAlgebraic.isAlgebraic z)).algHom (algebraMap w340002 W.F).toIntAlgHom) :)).algHom (ι.comp δ.lam).toIntAlgHom
  · rintro x y _ ⟨t, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr δ.j y ((w427383 v (x.comp ι)).comp δ.φ) fun r => t ⟨r, δ.w797567.le r.2⟩
    refine ⟨⟨_, A.v157470 (ε := (x.comp ι).comp δ.φ) (t.v163401 δ.w797567.le)⟩, (f1 _ (v187437 (w427383 v (x.comp ι)) δ.iso)).1, fun y' E' => ⟨fun ⟨t', e⟩ =>
      (((w042049 _).2 y y' t).1 t').imp fun γ u => ⟨u.1, u.2, by rw [e, u.2, Matrix.mul_assoc, f2 γ (w912113 δ.w797567.w955998.1.2 u.1)]⟩,
      fun ⟨γ, u, e, e'⟩ => ⟨((w042049 _).2 y y' t).2 ⟨γ, u, e⟩, ?_⟩⟩⟩
    rw [← f2 γ (w912113 δ.w797567.w955998.1.2 u), ← e, ← Matrix.mul_assoc] at e'
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) e'
    simpa only [Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.w619373 γ).1, Matrix.mul_one]
      using this
  · rintro x y _ ⟨t, -⟩ y'
    refine ⟨fun h => ?_, fun ⟨x', ⟨⟨_, t', _⟩, q⟩, _⟩ => w133211 A (m := t.v509008) (m' := t'.v509008) V δ.w797567 δ.w073250 fun r u =>
      ⟨_, _, t ⟨r, u⟩, t' ⟨r, u⟩, w007417.2 (q _)⟩⟩
    choose z z' e e' q using w857333 A (m := t.v509008) (m' := h.choose_spec.2.1.1) V δ.w797567 (ε := (x.comp ι).comp δ.lam) t h
    obtain ⟨ε, t'⟩ := w051149 v fun x w => ⟨_, (z' w).2, e' w⟩
    obtain ⟨x₀, ⟨rfl, r⟩, u⟩ := (he _ _ _ (w704127.w368920 w337609 A δ).2.1).1 v.V ε ((residue v.V).comp (x.comp ι)) (RingHom.ext fun r =>
      (congrArg _ (Subtype.ext ((t r).v584265 (e r.2)))).trans ((q r.2).trans (congrArg _ (Subtype.ext ((e' r.2).v584265 (t' r))))))
    obtain ⟨x', rfl, u'⟩ := ex _ x₀ V.pr.2.2.1
    refine ⟨x', ⟨⟨_, t', rfl⟩, fun f => w007417.1 ?_⟩, fun x'' ⟨⟨_, t'', _⟩, q⟩ => u' _ (u _ ⟨RingHom.ext fun r =>
      Subtype.ext ((t'' r).v584265 (t' r)), RingHom.ext fun r => (w007417.2 (q _)).symm⟩)⟩
    obtain ⟨f₀, w, o⟩ := c.2.2.1 f
    rw [eq_add_of_sub_eq o]
    simp only [map_add, map_mul, map_natCast x, map_natCast x', w231730, zero_mul]
    exact congrArg _ (DFunLike.congr_fun r f₀).symm

end w581521.w167885.w643057
