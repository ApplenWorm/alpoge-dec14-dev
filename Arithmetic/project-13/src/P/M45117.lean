import P.M89280
import P.M19092
import P.M77512

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803
open w439130.E (v936915 w931289 w932892 w060389 w395727 v949032 w403694 w635305 w155230 w667539)
open w439130.E.w816080 (v987712)

namespace w932280

variable {𝒜 : Type}

def w074871 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → v936915) (t : Finset 𝒜) : 𝒜 → v936915 :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem w232231 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → v936915) : w074871 f Z ∅ = Z := by
  funext α ω
  simp [w074871]

theorem w835045 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → v936915) :
    w074871 f Z Finset.univ = v987712 (fun v => v + f v) Z := by
  funext α ω
  simp [w074871, v987712]

theorem w816905 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (w029106 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → v936915) (t : Finset 𝒜) (ω : w131897) {β : 𝒜} (hβ : β ∉ s) : w074871 f Z t β ω = Z β ω := by
  simp [w074871, w029106 _ β hβ]

theorem w795162 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (w596599 : ∀ α, DependsOn (fun v => f v α) sᶜ) (w029106 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → v936915) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    w074871 f Z (insert a t) = Function.update (w074871 f Z t) a
      (fun ω => w074871 f Z t a ω + f (fun β => w074871 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => w074871 f Z t β ω) a = f (fun β => Z β ω) a :=
    w596599 a fun β hβ => w816905 w029106 Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [w074871, ha]
  · simp [w074871, h]

theorem w816082 {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (w596599 : ∀ α, DependsOn (fun v => f v α) sᶜ) (w029106 : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (w596599 a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [w029106 v a ha, w029106 w a ha]

theorem w234122 [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : w155230) {Z : 𝒜 → v936915} {z : 𝒜 → ℝ} {x : ℝ}
    (w512847 : w931289 Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (w596599 : ∀ α, DependsOn (fun v => f v α) sᶜ) (w029106 : ∀ v, ∀ α ∉ s, f v α = 0)
    (w046396 : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : w931289 (w074871 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [w232231] using w512847
  | insert a t ha ih =>
    have h := hAdd (w074871 f Z t) z _ ih a (fun v => f v a)
      (w816082 w596599 w029106 a) (Real.exp (z a - x)) fun v w573381 => w046396 v w573381 a
    rw [← w795162 w596599 w029106 Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem w205747 {p : ℕ} (hp : 0 < p) {w794754 : ℝ} (h : Real.log p ≤ w794754) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * w794754) := by
  have h1 : (p : ℝ) ≤ Real.exp w794754 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem w590359 [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end w932280

open w932280 in
theorem w295218 : w619251 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, w208019, w597254, -, -, -, -, -, -, -, -, -, -, -,
    -, -, w188876⟩ := w439130.E.w730737
  intro 𝒜 _ _ Z z x w512847
  refine ⟨fun {A} {n} S hx => ?_, fun s f w596599 w029106 w046396 => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := w208019 Z z 0 w512847 (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : v949032 Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.w794754 - x)) := by
      unfold v949032 at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact w590359 hx (w205747 hp (S.hP P hP).2 n)
    exact w597254 _ Z _ w512847.1 hR'
  · obtain ⟨g, hg⟩ := w188876 Z _ z 0 _ w512847 (w234122 hAdd w512847 w596599 w029106 w046396 Finset.univ)
    refine ⟨g, ?_⟩
    rw [w835045] at hg
    unfold w932892 at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end w439130.w906888.w682013

end

end

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803
open w439130.E (v008408)
open w439130.E.w816080 (v987712)

namespace w148753

private theorem w560288 {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem w677733 (z₁ : ℝ) :
    (w631431 z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [w631431, w420807 (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem w047970 (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have w575353 := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have w228715 : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast w575353
  have w047157 : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg w228715]; linarith

theorem w439731 (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    w514042 (((w631431 z₁).prod (w631431 (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (w631431 z) ≤
      8 * Real.exp (-x) := by
  set p := w631431 (z - Real.log u)
  set q := w631431 z₁ with hq
  have hu1 : 1 ≤ u := hu
  have w020529 : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := w772196 (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with w800729
  set w293067 : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set w246440 : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = w246440 ∘ w293067 ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, w800729]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (w293067 ∘ sh)).map w246440 := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log w020529]
    exact Real.exp_le_exp.2 (by linarith)
  have w400209 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := w560288 h₂
  have w238992 : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log w020529]
    exact w560288 h₁
  have w303042 : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans w400209
  have w354342 : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log w020529]
  have hA : w514042 ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := w985434 p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v w573381 => ?_
    · rw [hq, w677733, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at w573381
      refine (w966531 _ _).trans ?_
      rw [w354342, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := w047970 v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have w807126 : (p.prod q).map w293067 = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      w514042 ((p.prod q).map (w293067 ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← w807126]
    exact (w095889 _ _ w293067).trans hA
  have := w440103 z hu1
  have hC : w514042 (p.prod (q.map fun y => y % (u : ℤ))) (w061728 z u) ≤ 2 * Real.exp (-x) := by
    refine (w030967 _ _ _ _).trans ?_
    rw [w883264, zero_add]
    refine (w790946 z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : w514042 ((w061728 z u).map w246440) (w631431 z) ≤ 2 * Real.exp (-x) := by
    refine (w929085 z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (w095889 _ _ w246440).trans ((w460993 _ _ _).trans (add_le_add hB hC))
  have := w460993 (((p.prod q).map (w293067 ∘ sh)).map w246440) ((w061728 z u).map w246440) (w631431 z)
  linarith

theorem w447444 {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => w631431 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((w631431 (z₁ α)).prod (w631431 (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => w631431 (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => w631431 (z₁ α)).prod
        (Measure.pi fun α => w631431 (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [w594725.w592048]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => w631431 (z₁ α))
    (fun α => w631431 (z α - Real.log u))).map_eq
  have w694113 := Measure.pi_map_pi (μ := fun α => (w631431 (z₁ α)).prod (w631431 (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← w694113]
  rfl

end w148753

open w148753 in
theorem w136496 : w635650 := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (v008408 Z) := by
    unfold v008408
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).v908891 (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have w451795 : v008408 (v987712 (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (v008408 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold v008408
    rw [Measure.map_map Measurable.of_discrete (w628370 hc.1)]
    rfl
  have h0 := (w095889 _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (w721772 _ (fun α => w631431 (z α))).trans
    (Finset.sum_le_sum fun α _ => w439731 (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← w447444] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [w451795]
  have h2 := w460993 ((v008408 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => w631431 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => w631431 (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end w439130.w906888.w682013

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w395727)

namespace w639872

variable {A : v166225} {n : ℕ} (S : v501792 A n)

theorem w075866 : 0 ≤ S.w894435 := by
  have := S.w727006.nonneg
  unfold v501792.w894435
  positivity

theorem w953202 {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.w682678}
    (hP : P ∈ S.W) (Z : 𝒜 → v936915) {w : σ → 𝒜 → A.v129527} (hw : w999350 P w) (p : ℝ) :
    S.w557519 P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have w167635 : S.v749107 w 0 P E = 0 := by
    have h := (S.cont P hP).w515110.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have w418967 : A.w420401 P 0 = 0 := by
    have h := A.w817772 P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [w167635, w418967, dist_self]

end w639872

open w639872 in
theorem w360583 : w176287 := by
  intro w869096 w351038 _ w389050 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD w926297
  classical
  have hK := w869096 S
  have w220495 : ∀ i, 0 ≤ D i + S.w894435 := fun i =>
    add_nonneg ((A.w285291 (hy i).1).trans (hy i).2.2) (w075866 S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.w894435) ≤ S.w806956 := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => w220495 i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.v011500 (s.card * R) (∑ i ∈ s, (D i + S.w894435)) x ∧
      S.w953472 (m + s.card * S.w456622) fun P => (w999350 P w ∧ ∀ i, S.w557519 P Z w (a i) (y i) (e i) p) ∧
        S.w557519 P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.v159054)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨v166225.w152852.v665726, by simpa using w904492.w327685.v665726, by simp [A.w379477]⟩, ?_⟩
      refine hK.mono w926297 (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using w953202 S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, w287158⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.w392597 :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have w440861 : S.w135607 x := ⟨fx, lx.mono hcard, w287158.trans (hsub s)⟩
      have w313712 : R ≤ S.w392597 :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have w048050 : S.w135607 (y j) := ⟨(hy j).1, (hy j).2.1.mono w313712,
        (hy j).2.2.trans ((le_add_of_nonneg_right (w075866 S)).trans
          ((Finset.single_le_sum (fun i _ => w220495 i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨w335265, -, w592256⟩ := w351038 S x (y j) w440861 w048050
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx w592256) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (w389050 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.v159054 (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end w439130.w906888.w682013

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959

private theorem w484670 (hF : w246908) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : w168457 (s - (N : 𝓞 F)) ≤ w168457 s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, w081924, -⟩ := hF s (-(N : 𝓞 F))
  have w751008 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have w354342 : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (w751008.trans w354342)
  rw [sub_eq_add_neg]
  linarith

private theorem w528489 {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨w747348, w583709⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem w627145 : w307327 := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, w418967⟩ := S.w727006.w482450.red C
  have w942730 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : w212787 g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX w942730)⟩
  have m1 := L.w298296 hfg hg' S.w890138
  have w463900 : ∀ v, w370835 (s - (N v : A.v129527)) ≤ T := fun v =>
    (hF (s - (N v : A.v129527)) 0).2.1.trans ((w484670 hF s (C.le v)).trans hT)
  have w066881 := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.v129527))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (w463900 v)
  have w894543 : S.w953472 0 fun P : A.w682678 => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (w528489 (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and w894543 w066881) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : v608917 P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := w418967 P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end w439130.w906888.w682013

end

end
