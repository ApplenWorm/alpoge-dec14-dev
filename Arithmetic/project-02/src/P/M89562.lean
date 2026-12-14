import P.M90111

noncomputable section
namespace w439130.v240138.w126350
open w563048.V Module IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

abbrev w229605 (c : w590459 W f) : Type := (V : ↥(w037300 W f)) → ↥(w169090 (c.E V.1))

theorem w289394 {V : v005280 L W} (b : v782116 L W) (e : b.1 = V) : ∃ P, b = ⟨V, P⟩ := by
  subst e
  exact ⟨b.2, rfl⟩

theorem v815630 (c : w590459 W f) {b : v782116 L W} (hb : b.1 ∈ w037300 W f) {z : b.1.v760515}
    (hz : z ∈ w169090 (c.E b.1)) : b.2.1 (z / b.1.v040221 (c.t (b.v807956 f))) ≤ 1 := by
  have t0 : b.1.v040221 (c.t (b.v807956 f)) ≠ 0 := b.1.w341591.2 (c.unit b hb)
  have hz' : b.2.1 z ≤ WithZero.exp (c.E b.1 b.2) := w459524.1 hz b.2
  rw [c.closed b hb, v921748.v121985, neg_neg, WithZero.exp_log ((map_ne_zero _).2 t0)] at hz'
  rw [map_div₀]
  exact div_le_one_of_le₀ hz' zero_le

theorem w558381 {V : v005280 L W} (P : v921748 (ResidueField W) V.v760515) : P.ev 0 = 0 := P.w362701 (by simp)

variable [IsAlgClosed (ResidueField W)] [∀ V : v005280 L W, w523590 (ResidueField W) V.v760515]

theorem w615984 {V : v005280 L W} (P : v921748 (ResidueField W) V.v760515) {z : V.v760515} (hz : P.1 z ≤ 1)
    (a : ResidueField W) : P.ev (algebraMap _ _ a * z) = a * P.ev z := by
  rw [P.w254328 (w425345 P a) hz, P.w362701 (a := a) (by simp)]

theorem w451655 (c : w590459 W f) {b : v782116 L W} (hb : b.1 ∈ w037300 W f) (z z' : ↥(w169090 (c.E b.1))) :
    b.2.ev (((z + z' : ↥(w169090 (c.E b.1))) : b.1.v760515) / b.1.v040221 (c.t (b.v807956 f))) =
      b.2.ev ((z : b.1.v760515) / b.1.v040221 (c.t (b.v807956 f))) + b.2.ev ((z' : b.1.v760515) / b.1.v040221 (c.t (b.v807956 f))) := by
  rw [Submodule.coe_add, add_div]
  exact b.2.w265443 (v815630 c hb z.2) (v815630 c hb z'.2)

theorem w703575 (c : w590459 W f) {b : v782116 L W} (hb : b.1 ∈ w037300 W f) (a : ResidueField W)
    (z : ↥(w169090 (c.E b.1))) : b.2.ev (((a • z : ↥(w169090 (c.E b.1))) : b.1.v760515) / b.1.v040221 (c.t (b.v807956 f))) =
      a * b.2.ev ((z : b.1.v760515) / b.1.v040221 (c.t (b.v807956 f))) := by
  rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc]
  exact w615984 _ (v815630 c hb z.2) a

def w294026 (c : w590459 W f) {b : v782116 L W} (hb : b.1 ∈ w037300 W f) :
    ↥(w169090 (c.E b.1)) →ₗ[ResidueField W] ResidueField W where
  toFun z := b.2.ev ((z : b.1.v760515) / b.1.v040221 (c.t (b.v807956 f)))
  map_add' z z' := w451655 c hb z z'
  map_smul' a z := w703575 c hb a z

def w114991 (c : w590459 W f) (N : Finset (v782116 L W)) (hN : ∀ b ∈ N, b.1 ∈ w037300 W f) :
    w229605 c →ₗ[ResidueField W] (↥N → ResidueField W) :=
  LinearMap.pi fun b : ↥N => (w294026 c (hN _ b.2)).comp (LinearMap.proj (⟨b.1.1, hN _ b.2⟩ : ↥(w037300 W f)))

theorem w114573 (c : w590459 W f) (N : Finset (v782116 L W)) (hN : ∀ b ∈ N, b.1 ∈ w037300 W f) (y : w229605 c)
    (b : ↥N) : w114991 c N hN y b = b.1.2.ev ((y ⟨b.1.1, hN _ b.2⟩ : b.1.1.v760515) / b.1.1.v040221 (c.t (b.1.v807956 f))) :=
  rfl

variable [CharZero (ResidueField W)]

theorem w328476 (w513829 : w090445) (c : w590459 W f) (N : Finset (v782116 L W)) (hN : ∀ b ∈ N, b.1 ∈ w037300 W f)
    (V : v005280 L W) (hV : V ∈ w037300 W f)
    (hd : 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (w573381 : ∀ b : ↥N, b.1.1 ≠ V → v b = 0) :
    v ∈ LinearMap.range (w114991 c N hN) := by
  let w211167 : Finset (v921748 (ResidueField W) V.v760515) := N.preimage (fun P => (⟨V, P⟩ : v782116 L W))
    (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have w788802 : ∀ P, P ∈ w211167 ↔ (⟨V, P⟩ : v782116 L W) ∈ N := fun P => Finset.mem_preimage
  let a : v921748 (ResidueField W) V.v760515 → ResidueField W := fun P =>
    if hP : P ∈ w211167 then v ⟨⟨V, P⟩, (w788802 P).1 hP⟩ else 0
  let tt : v921748 (ResidueField W) V.v760515 → V.v760515 := fun P => V.v040221 (c.t (v782116.v807956 ⟨V, P⟩ f))
  let α : v921748 (ResidueField W) V.v760515 → V.v760515 := fun P => if P ∈ w211167 then algebraMap _ _ (a P) * tt P else 0
  let E' : w385141 (ResidueField W) V.v760515 := c.E V - ∑ P ∈ w211167, v749107 P
  have w167635 : ∀ P ∈ w211167, c.E V P - 1 ≥ E' P := by
    intro P hP
    have : (v749107 P) P ≤ (∑ P' ∈ w211167, v749107 P') P := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.single_le_sum (f := fun P' => (v749107 P') P)
        (fun P' _ => Finsupp.single_nonneg.2 zero_le_one P) hP
    rw [Finsupp.single_eq_same] at this
    simp only [E', Finsupp.sub_apply]
    omega
  have w894626 : E' ≤ c.E V := sub_le_self _ (Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 zero_le_one)
  have hcard : w211167.card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : v782116 L W))
      (fun P hP => Finset.mem_filter.2 ⟨(w788802 P).1 hP, rfl⟩) (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have w795580 : 2 * (w236986 (ResidueField W) V.v760515 : ℤ) - 1 ≤ E'.degree := by
    simp only [E', map_sub, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : V.g = w236986 (ResidueField W) V.v760515 := rfl
    omega
  have w846707 : ∀ P, tt P ≠ 0 := fun P => V.w341591.2 (c.unit ⟨V, P⟩ hV)
  have w005232 : ∀ P, c.E V P = -P.v121985 (tt P) := fun P => c.closed ⟨V, P⟩ hV
  have hα : α ∈ w691908 (c.E V) := by
    intro P
    by_cases hP : P ∈ w211167
    · simp only [α, hP, ite_true]
      rw [w005232 P, v921748.v121985, neg_neg, WithZero.exp_log ((map_ne_zero _).2 (w846707 P)), map_mul]
      exact mul_le_of_le_one_left' (w425345 P _)
    · simp only [α, hP, ite_false, map_zero]
      exact zero_le
  obtain ⟨x, hx, hxE⟩ := (w513829 (ResidueField W) V.v760515).2 (c.E V) E' w894626 w795580 α hα
  refine ⟨Pi.single ⟨V, hV⟩ ⟨x, hx⟩, funext ?_⟩
  rintro ⟨w277002, hb⟩
  rw [w114573]
  by_cases e : w277002.1 = V
  · obtain ⟨P, rfl⟩ := w289394 w277002 e
    have hP : P ∈ w211167 := (w788802 P).2 hb
    change P.ev (((Pi.single (M := fun V : ↥(w037300 W f) => ↥(w169090 (c.E V.1))) ⟨V, hV⟩ ⟨x, hx⟩ ⟨V, hV⟩ :
      ↥(w169090 (c.E V))) : V.v760515) / tt P) = v ⟨⟨V, P⟩, hb⟩
    rw [Pi.single_eq_same]
    change P.ev (x / tt P) = v ⟨⟨V, P⟩, hb⟩
    have hva : a P = v ⟨⟨V, P⟩, hb⟩ := dite_eq_left hP
    rw [← hva]
    apply v921748.w362701
    have h1 : P.1 (α P - x) ≤ WithZero.exp (E' P) := hxE P
    simp only [α, hP, ite_true] at h1
    set z := algebraMap (ResidueField W) V.v760515 (a P) * tt P - x with hz
    have e2 : x / tt P - algebraMap (ResidueField W) V.v760515 (a P) = -(z / tt P) := by
      rw [hz]
      field_simp [w846707 P]
      ring
    rw [e2, Valuation.map_neg]
    by_cases z0 : z = 0
    · rw [z0, zero_div, map_zero]
      exact zero_lt_one
    · rw [P.w719894 z0, WithZero.exp_le_exp] at h1
      have h2 := w167635 P hP
      rw [w005232 P] at h2
      rw [← v921748.v456744 _ (div_ne_zero z0 (w846707 P)), div_eq_mul_inv, v921748.v232594 _ z0 (inv_ne_zero (w846707 P)),
        ← zpow_neg_one, v921748.w674486]
      linarith
  · rw [w573381 ⟨w277002, hb⟩ e, Pi.single_eq_of_ne (fun h => e (congrArg Subtype.val h))]
    simp only [ZeroMemClass.coe_zero, zero_div]
    exact w558381 _

theorem w272922 (w513829 : w090445) (c : w590459 W f) (N : Finset (v782116 L W)) (hN : ∀ b ∈ N, b.1 ∈ w037300 W f)
    [Fintype ↥(w037300 W f)] (G : Set (v005280 L W))
    (hG : ∀ V ∈ w037300 W f, V ∈ G → 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (w573381 : ∀ b : ↥N, b.1.1 ∉ G → v b = 0) :
    v ∈ LinearMap.range (w114991 c N hN) := by
  have e : v = ∑ V : ↥(w037300 W f), fun b : ↥N => if b.1.1 = V.1 then v b else 0 := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨b.1.1, hN _ b.2⟩ : ↥(w037300 W f))]
    · simp
    · intro V _ w713276
      have : ¬ b.1.1 = V.1 := fun e => w713276 (Subtype.ext e.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  refine Submodule.sum_mem _ fun V _ => ?_
  by_cases w048310 : V.1 ∈ G
  · exact w328476 w513829 c N hN V.1 V.2 (hG _ V.2 w048310) _ (fun b hb => by simp [hb])
  · have : (fun b : ↥N => if b.1.1 = V.1 then v b else 0) = 0 := by
      funext b
      split_ifs with hb
      · exact w573381 b (hb ▸ w048310)
      · rfl
    rw [this]
    exact Submodule.zero_mem _

end w439130.v240138.w126350
