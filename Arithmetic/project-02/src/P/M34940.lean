import P.M34305

noncomputable section
namespace w439130.v240138.w926867
open w563048.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem w427623 {R : Subring K} {p q : K[X]} (hp : ∀ n, p.coeff n ∈ R) (hq : ∀ n, q.coeff n ∈ R) :
    ∀ n, (p * q).coeff n ∈ R := fun n => by
  rw [coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hp _) (hq _)

theorem w117325 {R : Subring K} {ι : Type} (s : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ s, ∀ n, (p i).coeff n ∈ R) : ∀ n, (∏ i ∈ s, p i).coeff n ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact w427623 (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

theorem w135107 {R : Subring K} {a : K} (ha : a ∈ R) : ∀ n, (X - Polynomial.C a).coeff n ∈ R := by
  intro n
  rw [coeff_sub, coeff_X, coeff_C]
  split_ifs
  all_goals first
    | exact R.sub_mem R.one_mem ha
    | exact R.sub_mem R.one_mem R.zero_mem
    | exact R.sub_mem R.zero_mem ha
    | exact R.sub_mem R.zero_mem R.zero_mem

theorem w962282 {R : Subring K} {G : K[X][Y]} (hG : ∀ i j, (G.coeff i).coeff j ∈ R) :
    ∀ i j, ((derivative G).coeff i).coeff j ∈ R := fun i j => by
  rw [coeff_derivative, show ((i : K[X]) + 1) = Polynomial.C ((i : K) + 1) by simp, coeff_mul_C]
  exact R.mul_mem (hG _ _) (R.add_mem (natCast_mem R _) R.one_mem)

variable [IsAlgClosed K] [CharZero K] [w523590 K L]

theorem w887238 (h : w044286) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    {Q : Fin m → v921748 K L} (ν : w984841 W f Q) (hν : ν.w021741) (d : Derivation K L L) (C : w385141 K L)
    (hd : d ≠ 0) (hC : w714403 d C) (k : ℕ) (η : L) (hη : w153433 W d k (C + ∑ j, v749107 (Q j)) f η)
    (B : PowerBasis K⟮f⟯ L) (D : K[X]) (hz : B.gen ∈ w163803 W.toSubring f) (w102958 : ∀ n, D.coeff n ∈ W)
    (w575570 : W.valuation D.leadingCoeff = 1)
    (w404953 : aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)) :
    ∃ (c : w289150 K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧ c.h = Polynomial.C p ∧ c.w115927 W ⊤ ∧
      c.w767388 W.toSubring Q ∧ w883243 (c.ring W.toSubring) (η / c.v222264 Q d ^ k) := by
  classical
  have hf := ν.tr
  have := w275895 hf
  have hc := h.closure K L W hW f hf
  have hb := h.basic K L W hW
  have w713276 := hc.2.1
  have w148024 := hc.2.2.2.1
  have w377287 := hc.2.2.2.2.1
  have w632953 := hb.2.2.1
  clear hc hb
  obtain ⟨G, w723505, w325820, w309902⟩ := w955756 h W hW hf hz
  have hQ := v638967 h W hW ν hν
  have hu0 : D.leadingCoeff ≠ 0 := fun e => by simp [e] at w575570
  have w738766 : D.leadingCoeff⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, w575570, inv_one])
  obtain ⟨p, w218842⟩ : ∃ p : K[X], p = Polynomial.C D.leadingCoeff⁻¹ * D *
      ∏ j, (X - Polynomial.C ((Q j).ev f)) := ⟨_, rfl⟩
  have w527694 : p.Monic := by
    rw [w218842]
    refine Monic.mul ?_ (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hu0)
  have hpW : ∀ n, p.coeff n ∈ W.toSubring := by
    rw [w218842]
    refine w427623 (w427623 (fun n => ?_) fun n => w102958 n)
      (w117325 _ _ fun j _ => w135107 (hQ j).2)
    rw [coeff_C]
    split_ifs
    exacts [w738766, W.zero_mem]
  let c : w289150 K L m := ⟨f, B.gen, G, Polynomial.C p, none⟩
  have hh : c.val c.h = aeval f p := w329660 c p
  have w240453 : aeval f p ≠ 0 := fun e => hf ⟨p, w527694.ne_zero, e⟩
  have w958788 : aeval f p = algebraMap K L D.leadingCoeff⁻¹ * aeval f D *
      ∏ j, (f - algebraMap K L ((Q j).ev f)) := by
    simp [w218842, map_prod]
  have hP0 : ∏ j, (f - algebraMap K L ((Q j).ev f)) ≠ 0 := fun e => w240453 (by rw [w958788, e, mul_zero])
  have hD0 : aeval f D ≠ 0 := fun e => w240453 (by rw [w958788, e, mul_zero, zero_mul])
  have hu' : algebraMap K L D.leadingCoeff⁻¹ ≠ 0 := by simpa using hu0
  have w362727 : ∀ R : Subring K, (aeval f p)⁻¹ ∈ c.ring R := fun R => by
    rw [← hh]
    exact w551681 (by simp)
  have w219030 : ∀ R : Subring K, W.toSubring ≤ R → (aeval f D)⁻¹ ∈ c.ring R := fun R hR => by
    have e : (aeval f D)⁻¹ = algebraMap K L D.leadingCoeff⁻¹ * (∏ j, (f - algebraMap K L ((Q j).ev f))) *
        (aeval f p)⁻¹ := by
      rw [w958788]
      field_simp
      rw [div_self (by simpa using hu0)]
    rw [e]
    refine Subring.mul_mem _ (Subring.mul_mem _ (w394308 (hR w738766)) (Subring.prod_mem _ fun j _ =>
      Subring.sub_mem _ (w551681 (Set.mem_insert _ _)) (w394308 (hR (hQ j).2)))) (w362727 R)
  have w462571 : ∀ i : ℕ, B.gen ^ i ∈ w163803 W.toSubring f := fun i => Subring.pow_mem _ hz i
  have w970608 : ∀ y, y ∈ w163803 W.toSubring f → y ∈ w163803 (⊤ : Subring K) f := fun y hy => ((w377287 y).1 hy).1
  have hdisc : ∀ R : Subring K, W.toSubring ≤ R →
      ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)⁻¹ ∈ c.ring R := fun R hR => w404953 ▸ w219030 R hR
  have w529945 : ∀ R : Subring K, W.toSubring ≤ R → ∀ y,
      (∀ i : Fin B.dim, ((Algebra.trace K⟮f⟯ L (y * B.gen ^ (i : ℕ)) : K⟮f⟯) : L) ∈ gen R {f}) →
        y ∈ c.ring R := fun R hR y hy =>
    w800777 B R c rfl rfl (hdisc R hR) (fun i j => w095858 hR le_rfl
      (v729879 h W hW hf (Subring.mul_mem _ (w462571 _) (w462571 _)))) hy
  have w862675 : ∀ y ∈ w163803 W.toSubring f, y ∈ c.ring W.toSubring := fun y hy =>
    w529945 _ le_rfl y fun i => v729879 h W hW hf (Subring.mul_mem _ hy (w462571 _))
  have w851683 : ∀ y ∈ w163803 (⊤ : Subring K) f, y ∈ c.ring ⊤ := fun y hy =>
    w529945 _ le_top y fun i => w705193 h hf (Subring.mul_mem _ hy (w970608 _ (w462571 _)))
  have w521226 : c.val (derivative G) = aeval B.gen (derivative (minpoly K⟮f⟯ B.gen)) := by
    rw [v994837, ← Polynomial.derivative_map, w309902, Polynomial.derivative_map, eval_map_algebraMap]
  have hg'inv : ∀ R : Subring K, W.toSubring ≤ R → (c.val (derivative G))⁻¹ ∈ c.ring R :=
    fun R hR => w529945 R hR _ fun i => by
      rw [w521226, w031763 B i]
      split_ifs
      · simp
      · simp
  have w162739 : c.val (derivative G) ∈ c.ring W.toSubring := w510790 c (w962282 w325820)
  have w568271 : c.val (derivative G) ≠ 0 := by
    rw [w521226]
    exact (Algebra.IsSeparable.isSeparable K⟮f⟯ B.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have w432456 : c.val c.G = 0 := by
    change c.val G = 0
    rw [v994837]
    change (G.map (aeval f).toRingHom).eval B.gen = 0
    rw [w309902, eval_map_algebraMap, minpoly.aeval]
  have hpV : ∀ V ∈ w037300 W f, aeval f p ∈ V.V := fun V hV => ((w632953 V).2.2.2 f hV).2 p |>.2 hpW
  have w107972 : ∀ x : L, (∀ V ∈ w037300 W f, x ∈ V.V) →
      (∀ P : v921748 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 x ≤ 1) → x ∈ c.ring W.toSubring := by
    intro x hxV hxP
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Subring.zero_mem _
    obtain ⟨S, hS⟩ : ∃ S : Finset (v921748 K L), ∀ P : v921748 K L, P.1 (aeval f p) ≠ 1 → P ∈ S :=
      ⟨(v926655 w240453).toFinset, fun P hP =>
        (Set.Finite.mem_toFinset _).2 (show P ∈ {P : v921748 K L | P.1 (aeval f p) ≠ 1} from hP)⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.v121985 x).toNat := ⟨_, rfl⟩
    have hy : aeval f p ^ n * x ∈ w163803 W.toSubring f := by
      refine (w377287 _).2 ⟨(w148024 _).2 fun P hP => ?_, fun V hV =>
        Subring.mul_mem _ (Subring.pow_mem _ (hpV V hV) _) (hxV V hV)⟩
      by_cases hP1 : P.1 (aeval f p) = 1
      · rw [map_mul, map_pow, hP1, one_pow, one_mul]
        exact hxP P hP hP1
      · have hpP : P.1 (aeval f p) < 1 := lt_of_le_of_ne (w814209 P hP p) hP1
        have h1 : 0 < P.v121985 (aeval f p) := (P.v456744 w240453).2 hpP
        have h2 : (-P.v121985 x).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.v121985 x).toNat) (hS P hP1)
        rw [← P.w866371, P.v232594 (pow_ne_zero _ w240453) hx0, ← zpow_natCast, P.w674486]
        have h3 : ((-P.v121985 x).toNat : ℤ) ≤ n := by exact_mod_cast h2
        have h4 : -P.v121985 x ≤ ((-P.v121985 x).toNat : ℤ) := Int.self_le_toNat _
        nlinarith
    have e : x = aeval f p ^ n * x * ((aeval f p)⁻¹) ^ n := by
      rw [mul_comm (aeval f p ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ w240453, one_pow, mul_one]
    rw [e]
    exact Subring.mul_mem _ (w862675 _ hy) (Subring.pow_mem _ (w362727 _) _)
  have hreg : ∀ P : v921748 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → ∀ y ∈ c.ring ⊤, P.1 y ≤ 1 := by
    intro P hP hP1 y hy
    have hle : c.ring ⊤ ≤ P.1.valuationSubring.toSubring := by
      refine w199476.2 ⟨fun a _ => w425345 P a, fun y hy => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hP
      · exact (w148024 _).1 (w970608 _ hz) P hP
      · change P.1 (c.val c.h)⁻¹ ≤ 1
        rw [hh, map_inv₀, hP1, inv_one]
    exact hle hy
  have w918322 : d f ≠ 0 := w823926 hd hf
  have w352964 : ∀ P : v921748 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (d f) = P.1 (d P.u) := by
    intro P hP hP1
    obtain ⟨w, hw, hw1⟩ := w648498 h hf P hP
    have w959680 := w979136 c d w918322 w432456 w568271 (hg'inv ⊤ le_top) w (w851683 w hw)
    have e : d w = d w / d f * d f := (div_mul_cancel₀ _ w918322).symm
    have h1 : P.1 (d w) ≤ P.1 (d f) := by
      rw [e, map_mul]
      exact mul_le_of_le_one_left' (hreg P hP hP1 _ w959680)
    have h2 := (w985506 hd P hw1).2
    exact le_antisymm (w910817 d P hP) (h2 ▸ h1)
  have hoff : ∀ j, (Q j).1 (aeval f p) < 1 := by
    intro j
    rw [w958788, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul, map_mul]
    have h1 := (Q j).w350113 (hQ j).1
    have h2 : (Q j).1 (∏ i ∈ Finset.univ.erase j, (f - algebraMap K L ((Q i).ev f))) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun i _ => (Q j).1.map_sub_le (hQ j).1 (w425345 _ _)
    have h3 : (Q j).1 (algebraMap K L D.leadingCoeff⁻¹) * (Q j).1 (aeval f D) ≤ 1 :=
      mul_le_one' (w425345 _ _) (w814209 _ (hQ j).1 D)
    exact ((mul_le_of_le_one_left' h3).trans (mul_le_of_le_one_right' h2)).trans_lt h1
  obtain ⟨w105420, hV0⟩ := w713276
  have w841507 : η / d f ^ k ≠ 0 := fun e => by simpa [e] using hη.1 w105420 hV0
  have w458178 : η ≠ 0 := fun e => w841507 (by rw [e, zero_div])
  have w316646 : ∀ V ∈ w037300 W f, η / d f ^ k ∈ V.V ∧ (η / d f ^ k)⁻¹ ∈ V.V := fun V hV =>
    ⟨(V.V.valuation_le_one_iff _).1 (hη.1 V hV).le,
      (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hη.1 V hV, inv_one])⟩
  have w764290 : ∀ P : v921748 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (η / d f ^ k) = 1 := by
    intro P hP hP1
    have hPQ : ∀ j, Q j ≠ P := fun j e => (hoff j).ne (e ▸ hP1)
    have ho : P.v121985 η = k * P.v121985 (d P.u) := by
      rw [hη.2 P hP]
      simp [hPQ, hC P]
    have w641150 : P.v121985 (d f) = P.v121985 (d P.u) := by simp [v921748.v121985, w352964 P hP hP1]
    have e : η = η / d f ^ k * d f ^ (k : ℤ) := by
      rw [zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ w918322)]
    have w687105 : P.v121985 (η / d f ^ k) = 0 := by
      have := congrArg P.v121985 e
      rw [P.v232594 w841507 (zpow_ne_zero _ w918322), P.w674486, w641150, ho] at this
      linarith
    rw [P.w719894 w841507, w687105, neg_zero, WithZero.exp_zero]
  have w639214 : η / d f ^ k ∈ c.ring W.toSubring := w107972 _ (fun V hV => (w316646 V hV).1)
    fun P hP hP1 => (w764290 P hP hP1).le
  have w049054 : (η / d f ^ k)⁻¹ ∈ c.ring W.toSubring := w107972 _ (fun V hV => (w316646 V hV).2)
    fun P hP hP1 => by rw [map_inv₀, w764290 P hP hP1, inv_one]
  have w463900 : c.v222264 Q d = d f / c.val (derivative G) := by
    simp [w289150.v222264, w289150.v294300, c]
  have e : η / c.v222264 Q d ^ k = η / d f ^ k * c.val (derivative G) ^ k := by
    rw [w463900, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  have w795580 : G.natDegree = finrank K⟮f⟯ L := by
    have h1 : (G.map (aeval f).toRingHom).natDegree = G.natDegree :=
      natDegree_map_eq_of_injective (transcendental_iff_injective.1 hf) G
    rw [← h1, w309902, natDegree_map, B.natDegree_minpoly, B.finrank]
  have htop : K⟮f, B.gen⟯ = ⊤ := by
    have h1 : K⟮f⟯⟮B.gen⟯ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin K⟮f⟯ {B.gen} := by rw [B.adjoin_gen_eq_top]; trivial
      exact IntermediateField.algebra_adjoin_le_adjoin _ _ hx
    rw [← adjoin_simple_adjoin_simple, h1, IntermediateField.restrictScalars_top]
  refine ⟨c, p, rfl, w527694, rfl, ⟨hz, fun y hy => w862675 y hy, fun _ _ => trivial⟩, ?_, ?_⟩
  · refine ⟨hf, w723505, w795580, w432456, htop, fun i j => ⟨w325820 i j, ?_⟩, hh ▸ w240453,
      ⟨derivative G, Set.mem_insert_of_mem _ (Set.mem_insert _ _), w568271, w162739, hg'inv _ le_rfl⟩,
      fun j _ => Or.inr (hh ▸ hoff j),
      fun j hj => absurd hj (by simp [c])⟩
    change ((Polynomial.C p).coeff i).coeff j ∈ W.toSubring
    rw [coeff_C]
    split_ifs
    exacts [hpW j, W.zero_mem]
  · rw [e]
    refine ⟨mul_ne_zero w841507 (pow_ne_zero _ w568271), Subring.mul_mem _ w639214 (Subring.pow_mem _ w162739 _), ?_⟩
    rw [mul_inv, ← inv_pow]
    exact Subring.mul_mem _ w049054 (Subring.pow_mem _ (hg'inv _ le_rfl) _)

end w439130.v240138.w926867
