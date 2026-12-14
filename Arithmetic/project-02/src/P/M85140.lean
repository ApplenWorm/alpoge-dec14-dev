import P.M54676
import P.M32220

noncomputable section

namespace w439130.w902588

open scoped NNReal Classical

section Dense
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w267866.v607117 (hB : v696127 L t) (b : w267866 L t) {s s' : ℝ≥0} (h : s < s') :
    ∃ c : Ω, c ≠ 0 ∧ s < b.1 c ∧ b.1 c < s' := by
  obtain ⟨c0, hc0, hlt⟩ := b.v004010
  have hr0 : b.1 c0 ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hlr : 0 < w553964 (b.1 c0) := (w607921 hr0).mpr hlt
  have hs' : 0 < s' := lt_of_le_of_lt zero_le h
  have hs1 : 0 < max s (s' / 2) := lt_of_lt_of_le (half_pos hs') (le_max_right _ _)
  have w497691 : max s (s' / 2) < s' := max_lt h (half_lt_self hs')
  have hlg : w553964 s' < w553964 (max s (s' / 2)) :=
    not_le.mp fun hh => absurd ((w240364 hs1.ne' hs'.ne').mp hh) (not_le.mpr w497691)
  obtain ⟨q, w094685, w423175⟩ := exists_rat_btwn (div_lt_div_of_pos_right hlg hlr)
  rw [div_lt_iff₀ hlr] at w094685
  rw [lt_div_iff₀ hlr] at w423175
  obtain ⟨ξ, hξ⟩ := hB.v263823 (c0 ^ q.num) q.den_pos
  have w218222 : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow q.den_pos.ne'] at hξ
    exact zpow_ne_zero _ hc0 hξ.symm
  have w961853 : b.1 ξ ≠ 0 := (Valuation.ne_zero_iff _).mpr w218222
  have key : w553964 (b.1 ξ) = q * w553964 (b.1 c0) := by
    have e := congrArg (fun y => w553964 (b.1 y)) hξ
    simp only [map_pow, map_zpow₀, w814998, w129929] at e
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
    linarith
  refine ⟨ξ, w218222, ?_, ?_⟩
  · refine lt_of_le_of_lt (le_max_left s (s' / 2)) ?_
    by_contra hh
    push_neg at hh
    have := (w240364 hs1.ne' w961853).mpr hh
    linarith
  · by_contra hh
    push_neg at hh
    have := (w240364 w961853 hs'.ne').mpr hh
    linarith

end Dense

theorem w939607 {α : Type} (f : α → α) (s : Finset α) (hs : ∀ a ∈ s, f a ∈ s) (hf : ∀ a ∈ s, f (f a) = a)
    (w713276 : ∀ a ∈ s, f a ≠ a) (p : α → Prop) (hp : ∀ a ∈ s, p a ∨ p (f a)) :
    ∃ t ⊆ s, (∀ a ∈ s, a ∈ t ↔ f a ∉ t) ∧ (∀ a ∈ t, p a) ∧ 2 * t.card = s.card := by
  letI : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have key : ∀ a ∈ s, a ∈ s.filter (fun a => p a ∧ (p (f a) → a < f a)) ↔
      f a ∉ s.filter (fun a => p a ∧ (p (f a) → a < f a)) := by
    intro a ha
    have w741467 := hs a ha
    have h1 : a ≠ f a := (w713276 a ha).symm
    have w881442 := lt_trichotomy a (f a)
    have w829096 : a < f a → ¬ f a < a := fun h2 => lt_asymm h2
    have hpa := hp a ha
    simp only [Finset.mem_filter, hf a ha, ha, w741467, true_and]
    tauto
  refine ⟨s.filter (fun a => p a ∧ (p (f a) → a < f a)), Finset.filter_subset _ _, key,
    fun a ha => (Finset.mem_filter.mp ha).2.1, ?_⟩
  set t := s.filter (fun a => p a ∧ (p (f a) → a < f a)) with ht
  have w082701 : t ⊆ s := Finset.filter_subset _ _
  have w361782 : s \ t = t.image f := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxt⟩
      refine ⟨f x, ?_, hf x hx⟩
      by_contra h
      exact hxt ((key x hx).mpr h)
    · rintro ⟨a, hat, rfl⟩
      exact ⟨hs a (w082701 hat), (key a (w082701 hat)).mp hat⟩
  have hinj : Set.InjOn f t := fun a ha a' ha' h => by
    rw [← hf a (w082701 ha), ← hf a' (w082701 ha'), h]
  have hc := Finset.card_sdiff_add_card_eq_card w082701
  rw [w361782, Finset.card_image_of_injOn hinj] at hc
  omega

namespace w549286
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} {z : F}

theorem w995748 (h : w549286 b w z) : w z = 1 := by
  have := (h 0).2
  simp only [map_zero, sub_zero] at this
  rw [this]
  exact max_eq_left zero_le

theorem w214752 (h : w549286 b w z) (c : Ω) : w (algebraMap Ω F c) = b c := (h c).1

theorem w567911 (h : w549286 b w z) (c : Ω) (f : F) : w (c • f) = b c * w f := by
  rw [Algebra.smul_def, map_mul, h.w214752]

theorem v915263 (h : w549286 b w z) : z ≠ 0 := by
  intro hz
  have := h.w995748
  rw [hz, map_zero] at this
  exact zero_ne_one this

theorem v308409 (h : w549286 b w z) : w549286 b w z⁻¹ := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have hz := h.v915263
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, sub_zero, map_inv₀, h.w995748, inv_one]
    exact (max_eq_left zero_le).symm
  · have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
    have e : z⁻¹ - algebraMap Ω F c = -(algebraMap Ω F c) * (z - algebraMap Ω F c⁻¹) * z⁻¹ := by
      rw [map_inv₀]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀ w z, h.w995748, inv_one, mul_one, (h c).1, (h c⁻¹).2,
      mul_max_of_nonneg _ _ zero_le, mul_one, map_inv₀, mul_inv_cancel₀ hbc, max_comm]

theorem v106221 (h : w549286 b w z) {e : Ω} (he : b e = 1) : w549286 b w (e • z) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact zero_ne_one he
  intro c
  refine ⟨(h c).1, ?_⟩
  have hm : e * (c / e) = c := by field_simp
  have eq : e • z - algebraMap Ω F c = e • (z - algebraMap Ω F (c / e)) := by
    rw [smul_sub, Algebra.smul_def e (algebraMap Ω F (c / e)), ← map_mul, hm]
  rw [eq, h.w567911, he, one_mul, (h _).2, map_div₀, he, div_one]

theorem v886026 (h : w549286 b w z) {z' : F} (hz : w (z' - z) < 1) : w549286 b w z' := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have e : z' - algebraMap Ω F c = (z - algebraMap Ω F c) + (z' - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left, (h c).2]
  rw [(h c).2]
  exact lt_of_lt_of_le hz (le_max_left _ _)

theorem w576592 {x : F} {c : Ω} (hc : c ≠ 0) (h : w549286 b w (x / algebraMap Ω F c)) (ξ : Ω) :
    w (x - algebraMap Ω F ξ) = max (b c) (b ξ) := by
  have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  have e : x - algebraMap Ω F ξ =
      algebraMap Ω F c * (x / algebraMap Ω F c - algebraMap Ω F (ξ / c)) := by
    rw [map_div₀]
    field_simp
  rw [e, map_mul, (h c).1, (h _).2, mul_max_of_nonneg _ _ zero_le, mul_one, map_div₀]
  congr 1
  field_simp

end w549286

namespace w753444
variable {L : Type} [Field L] (S : w753444 L)

theorem v659030 : ∑ i, S.val i = S.v259673.card := by
  unfold w753444.val
  exact (Finset.card_eq_sum_card_fiberwise fun β _ => Finset.mem_univ β.1).symm

theorem w153700 {N : Type} [AddCommMonoid N] (g : S.w931005 → N) :
    ∑ β ∈ S.v259673, g (S.w224517 β) = ∑ β ∈ S.v259673, g β :=
  Finset.sum_nbij' S.w224517 S.w224517 (fun _ h => S.w093545.mpr h) (fun _ h => S.w093545.mpr h)
    (fun β _ => S.w460929 β) (fun β _ => S.w460929 β) (fun _ _ => rfl)

theorem w231806 (E : ∀ i, v211053 L (S.K i)) (T : Finset S.w931005)
    (hT : ∀ i P, E i P ≠ 0 → (⟨i, P⟩ : S.w931005) ∈ T) :
    ∑ i, (E i).v957260 = ∑ β ∈ T, E β.1 β.2 := by
  have h1 : ∀ i, (E i).v957260 = ∑ P ∈ T.preimage (Sigma.mk i) sigma_mk_injective.injOn, E i P := by
    intro i
    unfold v211053.v957260
    refine Finsupp.sum_of_support_subset _ ?_ _ fun _ _ => rfl
    intro P hP
    rw [Finset.mem_preimage]
    exact hT i P (Finsupp.mem_support_iff.mp hP)
  have hT' : T = Finset.univ.sigma fun i => T.preimage (Sigma.mk i) sigma_mk_injective.injOn := by
    ext ⟨i, P⟩
    simp
  rw [hT', Finset.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => h1 i

end w753444

namespace w289150
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : w753444 L} (M : w289150 Ω F S)

def v892529 (β : S.w931005) (D : v211053 Ω F) : ℤ := D.sum fun x k => if M.sp x = β then k else 0

theorem v069591 {β : S.w931005} {D : v211053 Ω F} (h : ∀ x ∈ D.support, M.sp x ≠ β) : M.v892529 β D = 0 :=
  Finset.sum_eq_zero fun x hx => if_neg (h x hx)

theorem w349237 (D : v211053 Ω F) (T : Finset S.w931005) (hT : ∀ x ∈ D.support, M.sp x ∈ T) :
    D.v957260 = ∑ β ∈ T, M.v892529 β D := by
  unfold v892529 v211053.v957260 Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq, if_pos (hT x hx)]

theorem w923945 (D : v211053 Ω F) (β : S.w931005) :
    ∑ᶠ (x) (_ : M.Over x β), D x = M.v892529 β D + if β ∈ S.v259673 then M.v892529 (S.w224517 β) D else 0 := by
  have e : (fun x => ∑ᶠ (_ : M.Over x β), D x) = fun x => if M.Over x β then D x else 0 :=
    funext fun x => finsum_eq_if
  have hsub : (Function.support fun x => if M.Over x β then D x else 0) ⊆ ↑D.support := by
    intro x hx
    rw [Function.mem_support] at hx
    split_ifs at hx with h
    · exact Finsupp.mem_support_iff.mpr hx
    · exact absurd rfl hx
  rw [e, finsum_eq_sum_of_support_subset _ hsub]
  unfold v892529 Finsupp.sum
  split_ifs with hn
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have w713276 : S.w224517 β ≠ β := S.w842525.mp hn
    unfold Over
    by_cases h1 : M.sp x = β
    · simp [h1, Ne.symm w713276]
    · by_cases h2 : M.sp x = S.w224517 β <;> simp [h1, h2, w713276]
  · have ho : S.w224517 β = β := S.w104225.mp hn
    rw [add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : M.sp x = β <;> simp [Over, h1, ho]

theorem w483589 (E : v211053 Ω F) (i : S.ι) (P : w877358 L (S.K i)) : M.push E i P = M.v892529 ⟨i, P⟩ E := by
  have hfin : (Function.support fun P : w877358 L (S.K i) =>
      E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0).Finite := by
    apply Set.Finite.subset (Set.Finite.preimage sigma_mk_injective.injOn (E.support.image M.sp).finite_toSet)
    intro P hP
    rw [Function.mem_support] at hP
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ E.support, M.sp x = ⟨i, P⟩ := by
      by_contra hno
      push_neg at hno
      exact hP (Finset.sum_eq_zero fun x hx => if_neg (hno x hx))
    simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨x, hx, hxe⟩
  unfold push
  rw [v211053.w436091 _ hfin P]
  rfl

theorem w234658 (i : S.ι) : M.push 0 i = 0 := by
  ext P
  rw [M.w483589]
  simp [v892529]

theorem w911506 (E : v211053 Ω F) : ∑ i, (M.push E i).v957260 = E.v957260 := by
  rw [S.w231806 (M.push E) (E.support.image M.sp) ?_,
    M.w349237 E _ fun x hx => Finset.mem_image_of_mem _ hx]
  · exact Finset.sum_congr rfl fun β _ => M.w483589 E β.1 β.2
  · intro i P hP
    rw [M.w483589] at hP
    by_contra hno
    exact hP (M.v069591 fun x hx h => hno (h ▸ Finset.mem_image_of_mem _ hx))

variable [w030724 Ω F]

theorem w382377 (hC : w325526) (β : S.w931005) : M.w361913 β 1 = 0 := by
  have := M.w252282 hC β (one_ne_zero (α := Ω))
  rwa [map_one] at this

theorem w803170 (hC : w325526) (β : S.w931005) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, g i ≠ 0) : M.w361913 β (∏ i ∈ s, g i) = ∑ i ∈ s, M.w361913 β (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using M.w382377 hC β
  | insert j s hj ih =>
    have hg' : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, M.w341299 hC β (hg j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hg'), ih hg']

theorem w883569 (hC : w325526) (β : S.w931005) {α N : Type} [Zero N] (f : α →₀ N) (g : α → N → F)
    (hg : ∀ a ∈ f.support, g a (f a) ≠ 0) : M.w361913 β (f.prod g) = f.sum fun a m => M.w361913 β (g a m) :=
  M.w803170 hC β _ _ hg

end w289150

theorem v619529.w737106 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v a = 1 := by
  have e : a = 1 + (a - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left v (by rwa [map_one]), map_one]

theorem v619529.w680621 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v (a⁻¹ - 1) < 1 := by
  have h1 := v619529.w737106 v h
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact zero_ne_one h1
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]
  exact h

theorem v619529.w776799 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a a' : K} (h : v (a - 1) < 1)
    (h' : v (a' - 1) < 1) : v (a * a' - 1) < 1 := by
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt v ?_ h'
  rw [map_mul, v619529.w737106 v h', mul_one]
  exact h

section w370042
variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (P : w877358 k F)

theorem w877358.w990165 (hC : w325526) {a : F} (h : P.v494659 1 (a - 1)) : P.v121985 a = 0 := by
  by_cases w350689 : a - 1 = 0
  · rw [sub_eq_zero.mp w350689]
    exact P.v976526 hC.w633397
  · have h1 : 1 ≤ P.v121985 (a - 1) := (P.w428718 w350689).mp h
    have e : a = 1 + (a - 1) := by ring
    rw [e, P.w762136 hC one_ne_zero (by rw [P.v976526 hC.w633397]; omega), P.v976526 hC.w633397]

theorem w877358.w777748 (hC : w325526) {a : F} (h : P.v494659 1 (a - 1)) : a ≠ 0 := by
  rintro rfl
  rcases h with h | h
  · simp at h
  · rw [zero_sub, P.v755959 hC.w633397, P.v976526 hC.w633397] at h
    omega

theorem w877358.w842322 (hC : w325526) {a : F} (h : P.v494659 1 (a - 1)) : P.v494659 1 (a⁻¹ - 1) := by
  have h0 := P.w990165 hC h
  have ha := P.w777748 hC h
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e]
  simpa using P.w058150 hC.w633397 (P.w621548 hC.w633397 h) (P.w981085 hC ha h0)

theorem w877358.w287378 (hC : w325526) {a a' : F} (h : P.v494659 1 (a - 1)) (h' : P.v494659 1 (a' - 1)) :
    P.v494659 1 (a * a' - 1) := by
  have h0 : P.v494659 0 a' := Or.inr (P.w990165 hC h').symm.le
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  exact hC.w252861 k F P 1 _ _ (by simpa using P.w058150 hC.w633397 h h0) h'

end w370042

namespace w289150
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
variable {S : w753444 L} {M : w289150 Ω F S} {b : Valuation Ω ℝ≥0} {β : S.w931005} {u u' : F}

theorem One.v915263 (h : M.One b β u) : u ≠ 0 := by
  intro hu
  have := (h.2 β (Set.mem_insert _ _)).1
  rw [hu, map_zero] at this
  exact zero_ne_one this

theorem One.w218358 (h : M.One b β u) : M.v (S.w224517 β).1 u = 1 :=
  (h.2 (S.w224517 β) (Set.mem_insert_of_mem _ rfl)).1

theorem One.w228450 (h : M.One b β u) : u ∈ M.v129527 β :=
  ⟨fun x hx => Or.inr (h.1 x hx).1.symm.le, (h.2 β (Set.mem_insert _ _)).1.le, h.w218358.le⟩

theorem One.w619717 (hC : w325526) (h : M.One b β u) : u⁻¹ ∈ M.v129527 β := by
  have hu := h.v915263
  refine ⟨fun x hx => Or.inr ?_, ?_, ?_⟩
  · rw [x.w926864 hC.w633397 hu, (h.1 x hx).1, neg_zero]
  · rw [map_inv₀, (h.2 β (Set.mem_insert _ _)).1, inv_one]
  · rw [map_inv₀, h.w218358, inv_one]

theorem w790408 (hC : w325526) (hV : w398337 b M.tow815563) (β : S.w931005) : M.One b β 1 := by
  refine ⟨fun x _ => ⟨x.v976526 hC.w633397, ?_⟩, fun β' _ => ⟨map_one _, ?_⟩⟩
  · rw [x.v511997 hC, sub_self, map_zero]
    exact zero_lt_one
  · rw [hV.w668737, sub_self]
    exact Or.inl rfl

theorem One.v308409 (hC : w325526) (hV : w398337 b M.tow815563) (h : M.One b β u) : M.One b β u⁻¹ := by
  have hu := h.v915263
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    refine ⟨by rw [x.w926864 hC.w633397 hu, h0, neg_zero], ?_⟩
    rw [x.v122144 hC hu h0]
    exact v619529.w680621 b h1
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    refine ⟨by rw [map_inv₀, h0, inv_one], ?_⟩
    rw [hV.w675989 h0]
    exact β'.2.w842322 hC h1

theorem One.mul (hC : w325526) (hV : w398337 b M.tow815563) (h : M.One b β u) (h' : M.One b β u') :
    M.One b β (u * u') := by
  have hu := h.v915263
  have hu' := h'.v915263
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    obtain ⟨w918091, w860464⟩ := h'.1 x hx
    refine ⟨by rw [hC.w633397 Ω F x u u' hu hu', h0, w918091, add_zero], ?_⟩
    rw [x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (Or.inr h0.symm.le) (Or.inr w918091.symm.le)]
    exact v619529.w776799 b h1 w860464
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    obtain ⟨w918091, w860464⟩ := h'.2 β' hβ'
    refine ⟨by rw [map_mul, h0, w918091, mul_one], ?_⟩
    rw [hV.w574632 β'.1 u u' h0.le w918091.le]
    exact β'.2.w287378 hC h1 w860464

theorem w009106 : M.One b (S.w224517 β) u ↔ M.One b β u := by
  unfold One
  simp only [M.w506214, S.w460929]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun β' hβ' => h2 β' ?_⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ' ⊢ <;> tauto

theorem One.w864849 (hC : w325526) (h : M.One b β u) (w : Valuation F ℝ≥0)
    (hw : ∀ a ∈ M.v129527 β, w a ≤ 1) : w u = 1 := by
  have h1 := hw u h.w228450
  have h2 := hw _ (h.w619717 hC)
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w (u * u⁻¹) := by rw [mul_inv_cancel₀ h.v915263, map_one]
    _ = w u * w u⁻¹ := map_mul _ _ _
    _ ≤ w u * 1 := by gcongr
    _ = w u := mul_one _

end w289150

section w170950
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
variable {S : w753444 L} {X : Frame Ω F}

theorem w887255.w901253 {b : Valuation Ω ℝ≥0} {M : w289150 Ω F S} (h : w887255 X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1) {β : S.w931005} {a : F} (ha : a ∈ M.v129527 β) :
    β.2.val (M.red β.1 a) = (S.w224517 β).2.val (M.red (S.w224517 β).1 a) := by
  obtain ⟨x, hx⟩ := h.w571671 β
  have h1 := (h.value β a ha).2 x hx
  have h2 := (h.value (S.w224517 β) a (by rw [M.w873980]; exact ha)).2 x (M.w506214.mpr hx)
  by_contra w713276
  have hb1 := hb _ (sub_ne_zero.mpr w713276)
  have e : algebraMap L Ω (β.2.val (M.red β.1 a) - (S.w224517 β).2.val (M.red (S.w224517 β).1 a)) =
      (x.val a - algebraMap L Ω ((S.w224517 β).2.val (M.red (S.w224517 β).1 a))) +
        -(x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) := by
    rw [map_sub]
    ring
  rw [e] at hb1
  have hlt := Valuation.map_add_lt b h2 (by rw [Valuation.map_neg]; exact h1)
  rw [hb1] at hlt
  exact lt_irrefl _ hlt

theorem w887255.w294382 {b : Valuation Ω ℝ≥0} {M : w289150 Ω F S} (h : w887255 X b M) (i : S.ι)
    {a : F} (ha : a ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ M.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := h.group i a
  have hva : M.v i a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hva hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  rw [h.tow398337.w098248, hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem w887255.w083653 {b : Valuation Ω ℝ≥0} {M : w289150 Ω F S} (h : w887255 X b M)
    {a : F} (ha : a ≠ 0) (s : S.ι → F) (hs : ∃ j, s j ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ Finset.univ.sup (fun i => M.v i (c • a * s i)) = 1 := by
  obtain ⟨j, hj⟩ := hs
  haveI := S.pos
  obtain ⟨i0, -, w802658⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.v i (a * s i)
  have hj' : M.v j (a * s j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero ha hj)
  have hpos : M.v i0 (a * s i0) ≠ 0 := by
    intro h0
    apply hj'
    refine le_antisymm ?_ zero_le
    have hle := Finset.le_sup (f := fun i => M.v i (a * s i)) (Finset.mem_univ j)
    rw [w802658] at hle
    exact hle.trans h0.le
  obtain ⟨c, hc⟩ := h.group i0 (a * s i0)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hpos hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  have e : (fun i => M.v i (c⁻¹ • a * s i)) = fun i => b c⁻¹ * M.v i (a * s i) := by
    funext i
    rw [smul_mul_assoc, h.tow398337.w098248]
  rw [e, ← NNReal.mul_finset_sup, w802658]
  beta_reduce
  rw [hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem w887255.w832886 {t : Ω} (hC : w325526) (hR : w476863 L t) {b : w267866 L t} {M : w289150 Ω F S}
    (h : w887255 X b.1 M) (i : S.ι) (P : w877358 L (S.K i)) {a : F} {c c' : Ω}
    (hc : M.v i (c • a) = 1) (hc' : M.v i (c' • a) = 1) :
    P.v121985 (M.red i (c • a)) = P.v121985 (M.red i (c' • a)) := by
  have hV := h.tow398337
  have hf : M.v i (c • a) ≤ 1 := hc.le
  have w456038 := hc
  have w475049 := hc'
  rw [hV.w098248] at w456038 w475049
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at w456038
    exact zero_ne_one w456038
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hva : M.v i a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at w456038
    exact zero_ne_one w456038
  have w917417 : b.1 c = b.1 c' := mul_right_cancel₀ hva (w456038.trans w475049.symm)
  have hbe : b.1 (c' / c) = 1 := by rw [map_div₀, ← w917417, div_self hbc]
  obtain ⟨e0, he0⟩ := hR.residue b (c' / c) hbe.le
  have w786401 : e0 ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hbe] at he0
    exact lt_irrefl _ he0
  have w387345 : c' • a = (c' / c) • (c • a) := by rw [smul_smul, div_mul_cancel₀ c' hc0]
  rw [w387345, Algebra.smul_def (c' / c), hV.w574632 i _ _ (by rw [hV.ext, hbe]) hf,
    hV.w692426 (b.v179990 e0) he0, P.w107207 hC.w633397 hC.w041664 w786401]

end w170950

end w439130.w902588
