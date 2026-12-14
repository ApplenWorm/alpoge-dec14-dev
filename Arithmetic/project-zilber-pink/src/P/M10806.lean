import P.M94735

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open w581521.w397618 IsLocalRing Finset
open w581521.w397618.w534253 hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w w' : ValuationSubring Ω} {N f f' p : ℕ} {x y : Ω}
theorem w495902 (d : w943908 K L N) (e : ∀ a ∈ K, a ∈ w ↔ a ∈ w') (n : ¬ ∀ y ∈ L, y ∈ w ↔ y ∈ w') {x : Fin f → Ω} {x' : Fin f' → Ω}
    (h : v658437 K L w x) (h' : v658437 K L w' x') : f + f' ≤ N := by
  simpa using w379032 Ω K L N d 2 ![w, w'] ![f, f'] (Fin.cons x (Fin.cons x' finZeroElim))
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ _ => id, fun a b => (e a b).1⟩,
      Fin.forall_fin_two.2 ⟨fun a b => (e a b).2, fun _ _ => id⟩⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun a => absurd a n⟩,
      Fin.forall_fin_two.2 ⟨fun a => absurd (fun y b => (a y b).symm) n, fun _ => rfl⟩⟩) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem w472821 (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ L) (hw : x ∈ w) (a : ∃ a ∈ K, w.valuation (x ^ p - a) < 1)
    (b : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) : v658437 K L w fun i : Fin p => x ^ i.1 := by
  obtain ⟨a, a1, a2⟩ := a
  refine ⟨fun i => ⟨pow_mem hx _, pow_mem hw _⟩, fun c c1 c2 i => ?_⟩
  simpa using w502878 hp h hw a1 a2 b (c := fun i => if h : i < p then c ⟨i, h⟩ else 0)
    (fun i => by by_cases e : i < p <;> simp [e, c1]) (by simpa [w942729, sum_range] using c2) i i.2
theorem w524362 (hy : y ∈ L) (hw : y ∈ w) (b : ∀ a ∈ K, 1 ≤ w.valuation (y - a)) : v658437 K L w ![1, y] := by
  refine ⟨Fin.forall_fin_two.2 ⟨⟨one_mem _, one_mem _⟩, hy, hw⟩, fun c c1 c2 => ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at c2
  have k := w891295 (c1 1).2 fun u => (b _ (div_mem (neg_mem (c1 0).1) (c1 1).1)).not_gt (lt_of_eq_of_lt (congrArg _ (by
    have := (w626910.1 u).1
    field_simp
    ring)) (small c2 (w626910.1 u).2.2))
  exact Fin.forall_fin_two.2 ⟨by simpa using w.valuation.map_sub_lt c2 (small k hw), k⟩
end

variable {T : w534253} {m m' : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {w w' : ValuationSubring T.Ω} {κ : Type} [Field κ]
  {r : m.A V ⊤ →+* κ}
theorem w397363 (R : w583508 r) {L : Type} [Field L] (χ : m.A V ⊤ →+* L) (h : ∀ a, χ a = 0 ↔ a ∈ m.v657442 V ⊤) :
    ∃ e : κ →+* L, ∀ a, e (r a) = χ a := by
  choose a a' z q using w348245 R
  have n : ∀ {a}, r a ≠ 0 → χ a ≠ 0 := fun z e => z ((R.1 _).2 ((h _).1 e))
  have k : ∀ y b b', r b' ≠ 0 → y * r b' = r b → χ (a y) / χ (a' y) = χ b / χ b' := fun y b b' z' e => by
    rw [div_eq_div_iff (n (z y)) (n z'), ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, h, ← R.1, map_sub, map_mul, map_mul, ← q, ← e]
    ring
  have w456038 : ∀ b, χ (a (r b)) / χ (a' (r b)) = χ b := fun b => (k _ b 1 (by simp) (by simp)).trans (by simp)
  refine ⟨⟨⟨⟨fun y => χ (a y) / χ (a' y), by simpa only [map_one] using w456038 1⟩, fun x y => ?_⟩, by simpa only [map_zero] using w456038 0,
    fun x y => ?_⟩, w456038⟩
  · exact (k _ (a x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_mul, ← q]; ring)).trans (by
      simp only [map_mul, div_mul_div_comm])
  · exact (k _ (a x * a' y + a' x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_add, map_mul, ← q]; ring)).trans (by
      simp only [map_add, map_mul, div_add_div _ _ (n (z x)) (n (z y))])
theorem v772921 (u' : m.v878938 V w') {y : T.Ω} (h : ∃ a b : m.A V ⊤, b ∉ m.v657442 V ⊤ ∧ y * T.ι b.1 = T.ι a.1) : y ∈ w' :=
  h.elim fun a ⟨_, q⟩ => v058612 (u'.v791575 q.1) (by rw [mul_comm, q.2]; exact (u' a).1)
theorem w272119 (t : w340002) : w435135 V fun K _ => ∀ u, v990159 T t ∈ w925012 T K u := ⟨.adjoin ℚ {t.1}, IntermediateField.adjoin.finiteDimensional
  (mem_algebraicClosure_iff.1 t.2).isIntegral, fun _ l _ _ _ _ _ _ _ => Subfield.subset_closure
    ⟨_, .inl ⟨t, ⟨trivial, l (IntermediateField.mem_adjoin_simple_self _ _)⟩, rfl⟩, rfl⟩⟩
theorem w768543 (Φ : T.R ≃ₐ[w340002] T.R) {u : Set T.R} (h : ∀ i, Φ (m.z i) ∈ u) (a : m.A V ⊤) : T.ι (Φ a.1) ∈ w925012 T ⊤ u :=
  m.w349825 (S := (w925012 T ⊤ u).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R))) (fun c _ => Subfield.subset_closure
    ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, (Φ.commutes c).symm⟩, rfl⟩) (fun i => w389526 (h i)) a.2

theorem v432864 (G : w161820 m V p) {y : T.R} (h : T.v593690 1 y) : ∃ (N : ℕ) (c : ℕ → m.A V ⊤), (∀ i, T.v593690 (N - i) (c i).1) ∧
    (∃ i ≤ N, c i ∉ m.v657442 V ⊤) ∧ ∑ i ∈ range (N + 1), (c i).1 * y ^ i = 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨P, a, b, c⟩ := m.v294300 y
  choose d t t1 t2 using fun i => g.v046139 (w890897 (c i).1 (P.natDegree - i))
  obtain ⟨j, w271445, w630743⟩ := v563462 V (fun i : Fin (P.natDegree + 1) => (d i).1) ⟨.last _, fun z => by
    simpa [show d P.natDegree = 0 from Subtype.ext z, a.coeff_natDegree] using t2 P.natDegree⟩
  have e : ∀ i, algebraMap w340002 T.R (d i / d j) * (t i).1 = algebraMap w340002 T.R (d j)⁻¹ * (T.w868153 (P.coeff i)).coeff (P.natDegree - i) :=
    fun i => by rw [t2, Algebra.smul_def, div_eq_inv_mul, map_mul, mul_assoc]
  refine ⟨P.natDegree, fun i => if h : i < P.natDegree + 1 then ⟨_, m.w320738 (c := d i / d j) (w630743 ⟨i, h⟩)⟩ * t i else 0, fun i => ?_,
    ⟨j, j.is_le, by
      have := t1 j
      rw [← one_mul (t j)] at this
      simp only [j.2, dif_pos, div_self (show d j ≠ 0 from fun z => w271445 (congrArg _ z)), map_one]
      exact this⟩, ?_⟩
  · simp only
    split_ifs
    · simpa [← e] using w288762 (w185959 (d j)⁻¹) (w279595 (P.coeff i) (P.natDegree - i))
    · exact fun s x => by simp
  have := congrArg (fun f => algebraMap w340002 T.R (d j)⁻¹ * (T.w868153 f).coeff P.natDegree) b
  simp only [Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, w929262 h, Polynomial.monomial_pow, Polynomial.finsetSum_coeff,
    mul_sum, one_mul, map_zero, Polynomial.coeff_zero, mul_zero] at this
  refine (sum_congr rfl fun i k => ?_).trans this
  simp only [dif_pos (mem_range.1 k)]
  rw [Subring.coe_mul, e, mul_assoc, ← Polynomial.coeff_mul_monomial,
    Nat.sub_add_cancel (mem_range_succ_iff.1 k)]

theorem w683356 (le : w681056) (ins : w569763) {s g Φ s' Φ' x'} (c : w230289 m m' V p s g Φ) (c' : w230289 m' m V p s' g⁻¹ Φ')
    (h' : w812906 m' m V s' g⁻¹ x') (u' : m'.v878938 V (w601501 Φ w)) (z : ∃ i, w.valuation (T.ι (m.z i)) = 1) :
    (w435135 V fun K π => ∀ y ∈ w925012 T K (.range m.z ∪ w476996 m' Φ), y ∈ w → ∃ a ∈ w925012 T K (.range m.z), w.valuation (y - a) ≤ w.valuation (v990159 T π)) ∧
    (w435135 V fun K π => w943908 (w925012 T K (w476996 m' Φ)) (w925012 T K (w476996 m' Φ ∪ .range m.z)) (p + 1) ∧ ∀ w, m'.v878938 V (w601501 Φ w) →
      w322545 (w925012 T K (w476996 m' Φ)) w (v990159 T π) ∧ ∀ y ∈ w925012 T K (w476996 m' Φ), y ∈ w → ∃ a b : m'.A V ⊤, b ∉ m'.v657442 V ⊤ ∧ y * T.ι (Φ b.1) = T.ι (Φ a.1)) ∧
    ∀ w', m'.v878938 V (w601501 Φ w') → (∃ i, w'.valuation (T.ι (m.z i)) = 1) → ∀ y ∈ w925012 T ⊤ (.range m.z ∪ w476996 m' Φ), y ∈ w → y ∈ w' := by
  obtain ⟨-, G, G', -⟩ := c.w113447
  have p1 := G.1.one_lt
  obtain ⟨u, w425014⟩ := (ins T m m' V p s g Φ c).2.1 w u' z
  refine ⟨?_, (and_iff_left_of_imp fun H w' v' z' y a => ?_).2 (w360901 (le.2 T m' V p G' _ (w737418 (m' := m) g⁻¹) (w476996 m Φ.symm) (by
    rintro _ ⟨i, rfl⟩ γ q; exact w995280 (w815030 c.pb.1) q (m.w053239 i)) (Set.finite_range _)) fun K π ⟨d, q⟩ => ⟨?_, fun w u => ⟨?_, fun y a b => ?_⟩⟩)⟩
  · obtain ⟨w₂, v, z₂⟩ := (ins T m' m V p s' g⁻¹ Φ' c').2.2 x' h'
    let t : w340002 := ⟨_, inv_mem (mul_mem c'.pb.2.1 c.pb.2.1)⟩
    have e : ∀ j, T.ι (Φ'.symm (m'.z j)) = v990159 T t * T.ι (Φ (m'.z j)) := fun j => (congrArg _ (w652441 fun x => by
      rw [map_mul, w815030 c'.pb.1, c.pb.1, inv_inv, w165163, w165163, AlgHom.commutes, show algebraMap w340002 ℂ t = (s'.1 * s.1)⁻¹ from rfl,
        Units.val_inv_eq_inv_val]
      field_simp)).trans (map_mul _ _ _)
    have t1 : w.valuation (v990159 T t) < 1 := (u.w246155 t).2 (by
      have a := c.pb.2.2
      have b := c'.pb.2.2
      rw [map_mul, map_pow] at a b
      rw [show t.1 = (s'.1 * s.1)⁻¹ from rfl, map_inv₀, map_mul, mul_inv, inv_eq_of_mul_eq_one_right a, inv_eq_of_mul_eq_one_right b,
        ← pow_add]
      exact pow_lt_one₀ zero_le (w991681 G) (by have := T.kpos; omega))
    refine w360901 (w150951 (w150951 (w150951 (w272119 (T := T) t) w425014) ((ins T m' m V p s' g⁻¹ Φ' c').2.1 w₂ v z₂).2) (le.2 T m V p G _ (w737418 (m' := m') g)
      (w476996 m' Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact w995280 c.pb.1 q (m'.w053239 i)) (Set.finite_range _)))
      fun K π ⟨⟨⟨w975244, r1⟩, r2⟩, d, q⟩ y a b => by_contra fun n => ?_
    rw [← w379065 (Φ := Φ') (w := w₂)] at r2
    obtain ⟨-, w080042, j, w773159⟩ := w045893 (ex Φ'.symm) r2
    simp only [w880139, Set.image_union, ← Set.range_comp, Function.comp_def, w923091, Φ'.symm_apply_apply] at w080042 w773159
    have w482496 := v.int ((ins T m' m V p s' g⁻¹ Φ' c').1 j)
    have w229205 : T.ι (Φ'.symm (m'.z j)) ∈ w925012 T K (.range m.z ∪ w476996 m' Φ) := e j ▸ mul_mem (w975244 _) (w389526 (.inr ⟨j, rfl⟩))
    obtain ⟨x0, -, x1⟩ := w626910.1 ((w389279 w482496).antisymm (sub_zero (T.ι _) ▸ w773159 0 (zero_mem _)))
    have l := c'.le
    rw [inv_inv, w899098] at l
    have := w495902 d (fun a b => ⟨fun k => v772921 v ((q w u).2 a b k), fun k => v772921 u ((q _ v).2 a b k)⟩)
      (fun k => (v599491.1 (e j ▸ small t1 (w613064.1 (u' (w470140 m' V j)).1))).elim x0 fun n => n ((k _ (inv_mem w229205)).2 x1))
      (w524362 a b fun a' k => not_lt.1 fun l => n ⟨a', k, r1.1 _ (Set.union_comm _ _ ▸ sub_mem a (d.1 k)) l⟩)
      (w472821 G.1 (v752736 G v) w229205 w482496 (w080042 _ (w389526 (.inr ⟨j, rfl⟩)) w482496) w773159)
    omega
  · obtain ⟨v, ra'⟩ := (ins T m m' V p s g Φ c).2.1 w' v' z'
    obtain ⟨K, π, ⟨⟨d, q⟩, ⟨-, r1, i, r2⟩, -, w080042, j, w773159⟩, w437723⟩ := le.1 T V p _ G.1 (w991681 G) (w150951 H (w150951 w425014 ra')) 1 _ _
      fun _ => Set.union_comm _ _ ▸ a
    have w412269 : ∀ {w w'}, m'.v878938 V (w601501 Φ w) → m'.v878938 V (w601501 Φ w') → ∀ a ∈ w925012 T K (w476996 m' Φ), a ∈ w → a ∈ w' := fun u v a b k =>
      ((q _ u).2 a b k).elim fun a₁ ⟨b₁, e⟩ => v058612 ((w389279 (w613064.1 (v b₁).1)).eq_of_not_lt (mt (w512988.symm.trans (v b₁).2).1 e.1))
        (by rw [mul_comm, e.2]; exact w613064.1 (v a₁).1)
    have w982633 := fun i => w389526 (K := K) (u := w476996 m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    refine (not_not.1 (fun n => ?_ : ¬ ¬ ∀ y ∈ w925012 T K _, y ∈ w ↔ y ∈ w') y (w437723 0)).1
    have := w495902 d (fun a b => ⟨w412269 u' v' a b, w412269 v' u' a b⟩) n (w472821 G.1 (v752736 G u) (w982633 i) (u (w470140 m V i)).1 (r1 _ (w982633 i) (u (w470140 m V i)).1) r2)
      (w472821 G.1 (v752736 G v) (w982633 j) (v (w470140 m V j)).1 (w080042 _ (w982633 j) (v (w470140 m V j)).1) w773159)
    omega
  · simpa only [w880139, Set.image_union, ← Set.range_comp, Function.comp_def, Φ.apply_symm_apply] using
      w504205 (ex Φ) (w946431 d c.le)
  · simpa only [w880139, w738233, ← Set.range_comp, Function.comp_def] using w505741 (ex Φ) (q _ u).1
  · rw [w476996, ← Function.comp_def, Set.range_comp, ← w880139] at a
    obtain ⟨y, a, rfl⟩ := a
    exact ((q _ u).2 y a b).imp fun a₁ => .imp fun b₁ => .imp_right fun e => by rw [← w923091, ← w923091, ← e, map_mul]; rfl

theorem v662648 (w733006 : w211167) (le : w681056) (ins : w569763) (w510753 : w672629) : w682469 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' s g Φ s' Φ' x x' c c' h h'
  obtain ⟨int, w399631, w514551⟩ := ins T m m' V p s g Φ c
  obtain ⟨w, u', z⟩ := w514551 x h
  obtain ⟨u, w425014⟩ := w399631 w u' z
  obtain ⟨f1, f2, w207706⟩ := w683356 le ins c c' h' u' z
  let ρ : m.A V ⊤ →+* w := (T.ι.comp (m.A V ⊤).subtype).codRestrict w fun a => (u a).1
  let ρ' : m'.A V ⊤ →+* w := ((T.ι.comp (Φ : T.R →+* T.R)).comp (m'.A V ⊤).subtype).codRestrict w fun a => w613064.1 (u' a).1
  obtain ⟨e, he⟩ := w397363 R ((residue w).comp ρ) fun a => (w768150 _).trans (u a).2
  obtain ⟨e', w681963⟩ := w397363 R' ((residue w).comp ρ') fun a => (w768150 _).trans (w512988.symm.trans (u' a).2)
  have cg : ∀ {y : w} {a : T.Ω} (l : w.valuation (y - a) < 1), ∃ a' : w, a'.1 = a ∧ residue w a' = residue w y := fun {y a} l =>
    ⟨y - ⟨_, w424625 l⟩, by simp, by rw [map_sub, (w768150 ⟨_, w424625 l⟩).2 l, sub_zero]⟩
  have w807418 : ∀ {m : T.w558391} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {ρ : m.A V ⊤ →+* w} {e : κ →+* ResidueField w}, w583508 r →
      (∀ a, e (r a) = residue w (ρ a)) → (∀ y : w, (∃ a b, b ∉ m.v657442 V ⊤ ∧ y.1 * ρ b = ρ a) → ∃ b, e b = residue w y) ∧
      ∀ L : Subfield T.Ω, (∀ a, (ρ a).1 ∈ L) → ∀ b, ∃ y : w, y.1 ∈ L ∧ residue w y = e b := fun {m κ _ r ρ e} R he =>
    ⟨fun y ⟨a, b, n, q⟩ => ⟨r a / r b, by
      rw [map_div₀, div_eq_iff ((map_ne_zero e).2 (mt (R.1 b).1 n)), he, he, ← map_mul]; exact congrArg _ (Subtype.ext q.symm)⟩,
    fun L l b => by
      obtain ⟨a, a', n, q⟩ := w348245 R b
      have n' := (map_ne_zero e).2 n
      obtain ⟨u0, -, u⟩ := w626910.1 ((w389279 (ρ a').2).eq_of_not_lt (mt (w768150 _).2 (he a' ▸ n')))
      refine ⟨ρ a * ⟨_, u⟩, mul_mem (l a) (inv_mem (l a')), mul_right_cancel₀ n' ?_⟩
      rw [← map_mul, q, he, he, ← map_mul]
      exact congrArg _ (Subtype.ext (inv_mul_cancel_right₀ u0 _))⟩
  have w274299 := w768543 Φ (m := m') (V := V) (u := .range m.z ∪ w476996 m' Φ) fun i => .inr ⟨i, rfl⟩
  have w855950 := w768543 .refl (V := V) (u := w476996 m' Φ ∪ .range m.z) fun i => .inr ⟨i, rfl⟩
  choose φ₀ h₀ using fun b => show ∃ b₀, e b₀ = e' b by
    obtain ⟨y, a, q⟩ := (w807418 R' w681963).2 _ w274299 b
    obtain ⟨K, π, ⟨k, -, l⟩, w437723⟩ := le.1 T V p _ G.1 (w991681 G) (w150951 f1 (le.2 T m V p G _ m.op.1 ∅ (by simp) (by simp))) 1 _ _ fun _ => a
    obtain ⟨_, a1, a2⟩ := k y (w437723 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (a2.trans_lt (l w u).1.2.2.1)
    exact q ▸ a3 ▸ (w807418 R he).1 a ((l w u).2 a a1 a.2)
  let φ : κ' →+* κ := ⟨⟨⟨φ₀, e.injective (by simp [h₀])⟩, fun a b => e.injective (by simp [h₀])⟩, e.injective (by simp [h₀]),
    fun a b => e.injective (by simp [h₀])⟩
  replace h₀ : ∀ b, e (φ b) = e' b := h₀
  clear_value φ
  have w031609 : ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1 := fun a' a b => by
    rw [← e.injective.eq_iff, map_mul, h₀, he, he, w681963, ← sub_eq_zero, map_sub, map_mul]
    have := w768150 (ρ' a' * ρ b - ρ a)
    rwa [map_sub, map_mul] at this
  have lv := fun (y : T.Ω) a => le.1 T V p _ G.1 (w991681 G) (w150951 f2 w425014) 1 (fun _ => w476996 m' Φ ∪ .range m.z) (fun _ => y) fun _ => a
  obtain ⟨i, hi⟩ : ∃ i, ∀ b, φ b ≠ r (w470140 m V i) := by
    by_contra! H
    choose b hb using H
    choose y w223984 y2 using fun i => (w807418 R' w681963).2 _ (w768543 Φ (u := w476996 m' Φ) fun i => ⟨i, rfl⟩) (b i)
    obtain ⟨K, π, ⟨-, -, i, k⟩, w437723⟩ := le.1 T V p _ G.1 (w991681 G) w425014 _ _ _ fun i => w223984 ((Fintype.equivFin _).symm i)
    refine (k (y i) (by simpa using w437723 (Fintype.equivFin _ i))).not_gt ((w768150 (ρ (w470140 m V i) - y i)).1 ?_)
    rw [map_sub, y2, ← h₀, hb, he]
    exact sub_self _
  have cs : ∀ (c : w340002) k, φ (r' ⟨_, m'.w320738 (c := c) k⟩) = r ⟨_, m.w320738 k⟩ := fun c k =>
    (mul_one _).symm.trans (map_one r ▸ (w031609 _ _ 1).2 (by simp))
  refine ⟨φ, c.pb.1, ⟨w, u, u', w031609⟩, ⟨fun j => ?_, ⟨le_top, fun k => r (w470140 m V i) ^ k.1, fun b _ => ?_⟩, Set.Subset.antisymm ?_ ?_⟩,
    ⟨fun b => ?_, fun n => (n _).elim hi⟩, int, fun γ a γ' a' Ξ x I τ ξ ⟨k, ⟨c₀, hc, k₀⟩, t⟩ k' b' => ?_⟩
  · obtain ⟨N, d, d1, ⟨i, d2⟩, d3⟩ := v432864 G (y := Φ (m'.z j)) fun t x => by
      simp only [c.pb.1 _, T.w067924, smul_comm s t]; exact m'.w617143 j t _
    refine w946508 R G d d1 ⟨i, d2.1, mt (R.1 _).1 d2.2⟩ (e.injective ?_)
    simp only [map_sum, map_mul, map_pow, h₀, he, w681963, RingHom.comp_apply, map_zero]
    simp only [← map_pow, ← map_mul, ← map_sum]
    exact (congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (.trans (sum_congr rfl fun _ _ => by
      simp only [map_mul, map_pow]; rfl) ((map_sum T.ι _ _).symm.trans ((congrArg T.ι d3).trans (map_zero _))))))).trans (map_zero _)
  · obtain ⟨y, a, q⟩ := (w807418 R he).2 _ w855950 b
    obtain ⟨K, π, ⟨⟨d, l⟩, -, k, -⟩, w437723⟩ := lv y a
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero G.1.ne_zero
    have w982633 := w389526 (K := K) (u := w476996 m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    obtain ⟨a, a1, a2⟩ := k _ w982633 (ρ (w470140 m V i)).2
    obtain ⟨d, d1, d2⟩ := ((w178375 G.1 d (l w u').1 (v752736 G u) ⟨w982633, (ρ (w470140 m V i)).2⟩ a1 a2 fun a a1 => not_lt.1 fun n => by
      obtain ⟨a, rfl, a3⟩ := cg (y := ρ (w470140 m V i)) n
      obtain ⟨b, q⟩ := (w807418 R' w681963).1 a ((l w u').2 a a1 a.2)
      exact hi b (e.injective (by rw [h₀, q, a3, he]; rfl))).2 y (w437723 0) y.2).2
    choose t ht using fun k => (w807418 R' w681963).1 ⟨_, (d1 k).2⟩ ((l w u').2 _ (d1 k).1 (d1 k).2)
    obtain ⟨a, a3, w560602⟩ := cg d2
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => ⟨φ (t k), _, rfl⟩, e.injective ?_⟩
    simp only [Subfield.smul_def, smul_eq_mul, map_sum, map_mul, map_pow, h₀, ht, he, ← q, ← w560602, RingHom.comp_apply]
    simp only [← map_pow (residue w), ← map_mul, ← map_sum]
    exact congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (by rw [a3, w942729, sum_range]; rfl)))
  · rintro _ ⟨_, ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, k, rfl⟩, (cs c k.1).symm⟩
  · rintro _ ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨c, k, rfl⟩, rfl⟩, cs c k.1⟩
  · obtain ⟨y, a, q⟩ := (w807418 R he).2 _ w855950 b
    obtain ⟨K, π, ⟨⟨-, l⟩, -, k, -⟩, w437723⟩ := lv y a
    obtain ⟨_, a1, a2⟩ := k _ (w437723 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (y := y ^ p) a2
    exact ((w807418 R' w681963).1 a ((l w u').2 a a1 a.2)).imp fun b' q' => e.injective (by rw [h₀, q', a3, map_pow, map_pow, q])
  have fx : ∀ f : m.A V ⊤, T.ρ γ⁻¹ f = f := fun f => m.w887954 f.2 _ (inv_mem a)
  have ev : ∀ f, T.ev (γ • x) f = T.ev x (T.ρ γ⁻¹ f) := fun f => by rw [w001073, inv_inv]
  have e1 : Ξ b' = T.ρ γ⁻¹ (Φ b') := w652441 fun x => by
    rw [ξ, w001073, c.pb.1, inv_inv, ← T.w231077 γ' _ (s • g • γ • x), m'.w887954 b'.2 _ a', T.w067924, mul_smul, mul_smul]
  have key : ∀ f, T.ι f ∈ w925012 T ⊤ (.range m.z ∪ w476996 m' Φ) → T.ι f ∈ w → w387077 V (τ (T.ρ γ⁻¹ f)) := fun f b₁ b₂ =>
    w510753 T m m' V p s g Φ c int f b₁ (fun w' v' z' => ⟨(w399631 w' v' z').1, w207706 w' v' z' _ b₁ b₂, (w683356 le ins c c' h' v' z').1⟩) (γ • x) I
      (τ.comp (T.ρ γ⁻¹)) ⟨k.smul a, ⟨c₀, hc, by rwa [ev, fx ⟨_, w705612 G c₀ I⟩]⟩, fun f => (t.1 _).trans (ev f).symm, fun b =>
        (congrArg τ (fx (w470140 m V _))).trans ((t.2 b).trans (by rw [ev, show T.ρ γ⁻¹ (m.z (I b)) = m.z (I b) from fx (w470140 m V _)]))⟩
      (by simpa [T.w067924, mul_smul] using k'.smul (inv_mem a'))
  refine ⟨e1 ▸ key _ (w274299 b') (ρ' b').2, fun a b q => ?_⟩
  rw [e1, ← fx a, ← fx b, ← map_mul, ← map_sub]
  have L1 : T.ι (Φ b' * b - a) ∈ w925012 T ⊤ (.range m.z ∪ w476996 m' Φ) := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem (w274299 b') (Set.union_comm _ _ ▸ w855950 b)) (Set.union_comm _ _ ▸ w855950 a)
  rw [w031609] at q
  generalize Φ b' * b - a = F at q L1
  obtain ⟨t, ht⟩ := (w733006 T m V p G).2.2 w u (T.ι F)
  obtain rfl | t0 := eq_or_ne t 0
  · obtain rfl : F = 0 := by simpa [w608327] using ht
    exact fun μ => by simp
  have e2 : T.ι (algebraMap w340002 T.R t⁻¹ * F) = T.ι F / v990159 T t := by rw [map_mul, ← RingHom.comp_apply, map_inv₀, div_eq_inv_mul]; rfl
  have := key _ (by
    rw [map_mul]; exact mul_mem (Subfield.subset_closure ⟨_, .inl ⟨_, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) L1) (e2 ▸ w269440 ht.le)
  rw [← Algebra.smul_def, map_smul, map_smul] at this
  intro μ
  simpa [Algebra.smul_def, w033049, t0] using small ((u.w246155 t).1 (ht ▸ q)) (this μ)

end w581521.v169275.P
