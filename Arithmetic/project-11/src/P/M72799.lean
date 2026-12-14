import P.M57609
import P.M91836
import P.M42264
import P.M83421

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380 (w646443 v080436 w344779 w420888 w979351 w207321 w478944 w165243 w957165)
open w357961.w560388.w779380.w611122 (w612514 w235241 w000487
  w947037 w766450 v687374 w864581 w580878)
open w357961.w560388.w846893 (v174850 v973332 v129527 w664217 w935783 v818239 w502878 Lift w189907 w406730 w731930 val)

section w652830
variable {K : Type} [Field K] {N : w322504.{0} K} {B : Type}

private def w745065 (p D : ℕ) (d : B → ℕ) : B → ℕ := fun β => d β / p ^ D

private theorem w913617 {p : ℕ} (hp : 0 < p) (D : ℕ) (d s : B → ℕ) :
    w745065 p D (d + p ^ D • s) = w745065 p D d + s :=
  funext fun β => by
    simp only [w745065, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_mul_div_left _ _ (pow_pos hp D)

open Classical in
private theorem w638966 (p : ℕ) (G : w420888 N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    ((Finsupp.mapDomain (w745065 p D) G.π).sum fun t f => if t ∈ H then f else 0) =
      G.v780494 (w745065 p D ⁻¹' H) := by
  rw [Finsupp.sum_mapDomain_index (h := fun t f => if t ∈ H then f else 0) (fun _ => by simp)
    fun _ _ _ => by split_ifs <;> simp]
  rfl

open Classical in
private theorem w274265 {α M : Type} [AddCommMonoid M] (v : α →₀ M) (a : α) :
    (v.sum fun i f => if i ∈ ({a} : Set α) then f else 0) = v a := by
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem w506252 (p : ℕ) (G : w420888 N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    Finsupp.mapDomain (w745065 p D) G.π t = G.v780494 (w745065 p D ⁻¹' {t}) := by
  rw [← w638966]
  classical
  convert (w274265 _ t).symm

private def w510486 (p : ℕ) (G : w420888 N (B → ℕ)) (D : ℕ) : w420888 N (B → ℕ) where
  π := Finsupp.mapDomain (w745065 p D) G.π
  idem t := by rw [w506252, G.w051792, Set.inter_self]
  w775305 t t' h := by
    rw [w506252, w506252, G.w051792, ← Set.preimage_inter,
      (Set.singleton_inter_eq_empty (a := t) (s := {t'})).2 (by simpa using h), Set.preimage_empty,
      w612514]
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact G.total

private theorem w185015 (p : ℕ) (G : w420888 N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    (w510486 p G D).π t = G.v780494 (w745065 p D ⁻¹' {t}) :=
  w506252 p G D t

private theorem w674783 (p : ℕ) (G : w420888 N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    (w510486 p G D).v121055 H = G.v121055 (w745065 p D ⁻¹' H) := by
  change Sub.v945542 ((w510486 p G D).v780494 H) ⊤ = Sub.v945542 (G.v780494 _) ⊤
  rw [← w638966]
  rfl

private theorem w841902 {ι : Type} {G : w420888 N ι} {S : N.Sub Unit} (h : G.v897839 S)
    (s : Set ι) : S.v945542 (G.v780494 s) ≤ S := by
  classical
  unfold w420888.v780494 Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.v945542 f ≤ S)
    (fun f g hf hg => (Sub.w588601 f g S).trans (sup_le hf hg))
    ((Sub.w661116 S).trans_le bot_le)
    fun i _ => ?_
  dsimp only
  split_ifs
  · exact h i
  · exact (Sub.w661116 S).trans_le bot_le

private theorem w588769 {p D : ℕ} {G : w420888 N (B → ℕ)} {S : N.Sub Unit} (h : G.v897839 S) :
    (w510486 p G D).v897839 S :=
  fun t => by rw [w185015]; exact w841902 h _

private theorem w817334 {p : ℕ} (hp : 0 < p) {G : w420888 N (B → ℕ)} {D : ℕ} {f : N.tov747052.w775052}
    {s : B → ℕ} (h : ∀ d, f * G.π d = G.π (d + p ^ D • s) * f) (t : B → ℕ) :
    f * (w510486 p G D).π t = (w510486 p G D).π (t + s) * f := by
  rw [w185015, w185015]
  set A := w745065 p D ⁻¹' {t}
  have mem : ∀ d, d + p ^ D • s ∈ w745065 p D ⁻¹' {t + s} ↔ d ∈ A := fun d => by
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff, w913617 hp]
    exact add_left_inj s
  have split : G.v780494 A + G.v780494 Aᶜ = 1 := by
    rw [← G.w513361 disjoint_compl_right, Set.union_compl_self, G.w482045]
  calc f * G.v780494 A = G.v780494 (w745065 p D ⁻¹' {t + s}) * f * G.v780494 A :=
        (w235241 G h fun d hd => (mem d).2 hd).symm
    _ = G.v780494 (w745065 p D ⁻¹' {t + s}) * f * (G.v780494 A + G.v780494 Aᶜ) := by
        rw [mul_add, w000487 (s := Aᶜ) G h
          fun d (hd : d ∈ Aᶜ) hd' => hd ((mem d).1 hd'), add_zero]
    _ = _ := by rw [split, mul_one]
end w652830

section Action
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι] {dep : ι → ℕ}

omit [Finite ι] [DecidableEq ι] in
private theorem w419758 (D : ℕ) (d : v973332 dep → ℕ) (β : v973332 dep) :
    w614340 p (w745065 p D d) β ≤ w560388.w779380.w726233 p (w957165 dep) D d β ∧
      w560388.w779380.w726233 p (w957165 dep) D d β ≤ w614340 p (w745065 p D d) β + 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 hp) D
  have hk : (1 : ℝ) ≤ (p : ℝ) ^ β.1.2 := one_le_pow₀ (by exact_mod_cast hp)
  have w532320 : (0 : ℝ) < (p : ℝ) ^ β.1.2 := by linarith
  have e : w560388.w779380.w726233 p (w957165 dep) D d β = d β / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2 := by
    rw [w560388.w779380.w726233, div_div, ← pow_add]
  have lo : ((d β / p ^ D : ℕ) : ℝ) ≤ d β / (p : ℝ) ^ D := by
    rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self (d β) (p ^ D)
  have up : d β ≤ (d β / p ^ D + 1) * p ^ D := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (pow_pos hp D)).le
  have hi : (d β : ℝ) / (p : ℝ) ^ D ≤ (d β / p ^ D : ℕ) + 1 := by
    rw [div_le_iff₀ hq]; exact_mod_cast up
  have one : 1 / (p : ℝ) ^ β.1.2 ≤ 1 := (div_le_one w532320).2 hk
  simp only [w614340, w745065]
  rw [e]
  refine ⟨div_le_div_of_nonneg_right lo w532320.le, ?_⟩
  calc (d β : ℝ) / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2
        ≤ (((d β / p ^ D : ℕ) : ℝ) + 1) / (p : ℝ) ^ β.1.2 :=
        div_le_div_of_nonneg_right hi w532320.le
    _ = ((d β / p ^ D : ℕ) : ℝ) / (p : ℝ) ^ β.1.2 + 1 / (p : ℝ) ^ β.1.2 := add_div _ _ _
    _ ≤ _ := by linarith

omit [Finite ι] [DecidableEq ι] in
private theorem w957178 {D : ℕ} {d : v973332 dep → ℕ} {β : v973332 dep} {y r : ℝ}
    (h : |y - w560388.w779380.w726233 p (w957165 dep) D d β| ≤ r) :
    |y - w614340 p (w745065 p D d) β| ≤ r + 1 := by
  obtain ⟨h₁, h₂⟩ := w419758 (p := p) D d β
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

omit [Finite ι] [DecidableEq ι] in
private theorem w152543 {D : ℕ} {d w : v973332 dep → ℕ} {β : v973332 dep}
    (hw : w β ≤ 2 * p ^ (D + β.1.2)) :
    w560388.w779380.w726233 p (w957165 dep) D (d + w) β ≤
      w560388.w779380.w726233 p (w957165 dep) D d β + 2 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ (D + β.1.2) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have h : (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤ 2 := by
    rw [div_le_iff₀ hq]; exact_mod_cast hw
  have e : w560388.w779380.w726233 p (w957165 dep) D (d + w) β =
      w560388.w779380.w726233 p (w957165 dep) D d β + (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    simp only [w560388.w779380.w726233, Pi.add_apply, Nat.cast_add, add_div]
  linarith

omit [DecidableEq ι] in
private theorem w073283 (P : w478944) (a : v973332 dep → ℝ) (r : ℝ) :
    MeasurableSet {ω : v080436 (v973332 dep) | ∀ β, |P.y ω β - a β| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp P.w880542).sub_const _).abs) measurable_const

variable {N : w322504.{0} (w646443 p)}

omit [Finite ι] in
private theorem w762111 {E : Type} [Ring E] [Algebra (w646443 p) E] {C : v973332 dep → ℕ}
    {t : v174850 C →₀ E} {Q Q' : (v973332 dep → ℕ) → Prop} (h : ∀ w, Q w → Q' w) :
    w189907 p (w646443 p) t Q ≤ w189907 p (w646443 p) t Q' :=
  Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩

omit [Finite ι] in
private theorem w256244 (a : w979351 N (w957165 dep)) {D : ℕ} {s : v174850 dep} {f : N.tov747052.w775052}
    (h : f ∈ w406730 p (w646443 p) D a.T s) (d : v973332 dep → ℕ) :
    f * a.G.π d = a.G.π (d + p ^ D • ⇑s) * f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show w731930 p I = p ^ D • (s : v973332 dep → ℕ) from funext hI]
    exact a.w378219 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

omit [Finite ι] in
private theorem w143363 (a : w979351 N (w957165 dep)) {Q : (v973332 dep → ℕ) → Prop}
    {f : N.tov747052.w775052} (h : f ∈ w189907 p (w646443 p) a.T Q) (H : Set (v973332 dep → ℕ)) :
    (a.G.v121055 H).v945542 f ≤ a.G.v121055 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := v687374 _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact w766450 _ (a.w378219 I) fun d hd => ⟨d, hd, _, hI, rfl⟩

omit [Finite ι] in
private theorem w819103 (a : w979351 N (w957165 dep)) {Q : (v973332 dep → ℕ) → Prop}
    (hQ : ∀ d w, Q w → a.G.π (d + w) = 0) {f : N.tov747052.w775052} (h : f ∈ w189907 p (w646443 p) a.T Q) :
    f = 0 := by
  refine (Submodule.mem_bot (w646443 p)).1 ((Submodule.span_le (p := ⊥)).2 ?_ h)
  rintro _ ⟨I, hI, rfl⟩
  exact (Submodule.mem_bot (w646443 p)).2
    (w947037 a.G fun d => by rw [a.w378219, hQ d _ hI, zero_mul])

variable {Ω : w322504.{0} (w646443 p)} {κ : ℝ} {X : w207321 p Ω (w957165 dep) κ} {P : w478944} {D : ℕ} {η : ℝ}

private theorem w668950 (g : v737608 X P D η) (hp : P.R + P.Δ + 2 < p)
    (I : v174850 (w357961.w560388.w779380.w088082 (w957165 dep))) (β : v973332 dep)
    (hI : p ^ (D + β.1.2 + 1) ≤ w731930 p I β) :
    g.a.T I = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine w947037 g.a.G fun d => ?_
  have zero : g.a.G.π (d + w731930 p I) = 0 := by
    by_contra w713276
    have top := g.L.top _ w713276 β
    have low : (p : ℝ) ^ (D + β.1.2 + 1) ≤ ((d + w731930 p I) β : ℕ) := by
      exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [w560388.w779380.w726233, div_le_iff₀ (pow_pos hp0 _)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (pow_pos hp0 _)
    linarith
  rw [g.a.w378219, zero, zero_mul]

private theorem w952135 (g : v737608 X P D η)
    (hp : Fintype.card (v973332 dep) * (P.R + P.Δ + 2) < p) {f : g.N.tov747052.w775052}
    (h : f ∈ w189907 p (w646443 p) g.a.T fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)) :
    f = 0 := by
  refine w819103 g.a (fun d w hw => ?_) h
  by_contra w713276
  have up : ∑ β, w560388.w779380.w726233 p (w957165 dep) D (d + w) β ≤
      Fintype.card (v973332 dep) * (P.R + P.Δ + 2) := by
    calc ∑ β, w560388.w779380.w726233 p (w957165 dep) D (d + w) β ≤ ∑ _β : v973332 dep, (P.R + P.Δ + 2) :=
          Finset.sum_le_sum fun β _ => g.L.top _ w713276 β
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low : ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤
      ∑ β, w560388.w779380.w726233 p (w957165 dep) D (d + w) β :=
    Finset.sum_le_sum fun β _ => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left (w β) (d β)) (by positivity)
  linarith

private def w204284 (g : v737608 X P D η) :
    v272186 X P η (w510486 p g.a.G D) (w614340 p) 3 where
  lift := g.L.lift
  mono := g.L.mono
  lift_inf := g.L.lift_inf
  w895121 := g.L.w895121
  length := g.L.length
  w582376 S h := w588769 (g.L.w582376 S h)
  top t ht β := by
    classical
    obtain ⟨d, hd, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ht))
    have h := g.L.top d (Finsupp.mem_support_iff.1 hd) β
    linarith [(w419758 (p := p) D d β).1]
  le_lift t := by
    rw [w674783]
    refine g.a.G.v796781 fun d hd => (g.L.le_lift d).trans (g.L.mono (X.C.w872841
      (P.w041753.inter (w073283 P _ _))
      (P.w041753.inter (w073283 P _ _)) (LE.le.eventuallySubset ?_)))
    rintro ω ⟨hg, hy⟩
    refine ⟨hg, fun β => ?_⟩
    have e : w745065 p D d = t := hd
    rw [← e]
    linarith [w957178 (p := p) (hy β)]
  lift_le E hE := by
    rw [w674783]
    refine (g.L.lift_le E hE).trans (g.a.G.w020777 fun d ⟨ω, hω, hy⟩ _ => ⟨ω, hω, fun β => ?_⟩)
    linarith [w957178 (p := p) (hy β)]

private theorem w453973 (g : v737608 X P D η) (z : v973332 dep → ℤ) (T : Finset (v973332 dep))
    {J : g.N.tov747052.w775052}
    (w513829 : J ∈ w189907 p (w646443 p) g.a.T fun w => ∀ β ∈ T, w β ≤ 2 * p ^ (D + β.1.2))
    (t : v973332 dep → ℕ) (c : ℝ) (hc : c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - w614340 p t β)) :
    ((w510486 p g.a.G D).v121055 {t}).v945542 (w165243 g.a.T (w664217 p (w646443 p) z) * J) ≤
      g.L.lift (X.Y z (w344779 T) 0 c) := by
  rw [w674783, Sub.w135733]
  refine ((Sub.w702029 _).monotone_l (w143363 g.a w513829 _)).trans
    (g.a.G.w712659 fun d' ⟨d, hd, w, hw, hd'⟩ => ?_)
  subst hd'
  refine g.move z T (d + w) c (hc.trans (Finset.sum_le_sum fun β hβ => ?_))
  have e : w745065 p D d = t := hd
  have h₁ := w152543 (p := p) (d := d) (hw β hβ)
  have h₂ := (w419758 (p := p) D d β).2
  rw [← e]
  linarith

private theorem v551194 {C : Type} (w : C → ℝ) (a : C →₀ ℕ) :
    Finsupp.weight w a = ∑ γ ∈ a.support, (a γ : ℝ) * w γ := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem w277995 {β : v973332 dep} {s : v174850 dep}
    (w795580 : ∀ l, w935783 p (w502878 {l}) s = w935783 p (w502878 {l}) (Finsupp.single β 1))
    (w173801 : v818239 p (Finsupp.single β 1) < v818239 p s) :
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ w935783 p 1 s = 1 / (p : ℝ) ^ β.1.2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos : ∀ k : ℕ, (0 : ℝ) < (p : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have single : ∀ w : v973332 dep → ℝ, Finsupp.weight w (Finsupp.single β 1) = w β := fun w => by
    simp [Finsupp.weight_apply]
  have ind : ∀ (l l' : ι), 0 ≤ w502878 {l} l' := fun l l' => by
    simp only [w502878]; split_ifs <;> norm_num
  have deg : ∀ l, ∑ γ ∈ s.support, (s γ : ℝ) * (w502878 {l} γ.1.1 / (p : ℝ) ^ γ.1.2) =
      w502878 {l} β.1.1 / (p : ℝ) ^ β.1.2 := fun l => by
    have h := w795580 l
    rwa [w935783, w935783, single, v551194] at h
  have height : (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2 <
      ∑ γ ∈ s.support, (s γ : ℝ) * (γ.1.2 / (p : ℝ) ^ γ.1.2) := by
    rwa [v818239, v818239, single, v551194] at w173801
  have one : ∀ γ ∈ s.support, (1 : ℝ) ≤ s γ := fun γ hγ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hγ)
  have w719260 : ∀ γ ∈ s.support, γ.1.1 = β.1.1 := by
    intro γ hγ
    by_contra w713276
    have h := deg γ.1.1
    have zero : w502878 {γ.1.1} β.1.1 = 0 := by simp [w502878, Ne.symm w713276]
    have le := Finset.single_le_sum
      (f := fun γ' => (s γ' : ℝ) * (w502878 {γ.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2))
      (fun γ' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ind _ _) (pos _).le)) hγ
    have hpos : 0 < (s γ : ℝ) * (w502878 {γ.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2) := by
      simp only [w502878, Finset.mem_singleton, ↓reduceIte]
      exact mul_pos (by linarith [one γ hγ]) (div_pos one_pos (pos _))
    rw [zero, zero_div] at h
    linarith
  refine ⟨fun γ hγ => ⟨w719260 γ hγ, ?_⟩, ?_⟩
  · by_contra hk
    rw [not_lt] at hk
    set f : v973332 dep → ℝ := fun γ' => (s γ' : ℝ) / (p : ℝ) ^ γ'.1.2 with hf
    have nonneg : ∀ γ', 0 ≤ f γ' := fun γ' => div_nonneg (Nat.cast_nonneg _) (pos _).le
    have total : ∑ γ' ∈ s.support, f γ' = 1 / (p : ℝ) ^ β.1.2 := by
      have e : ∀ γ' ∈ s.support,
          (s γ' : ℝ) * (w502878 {β.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2) = f γ' := by
        intro γ' h'
        have one' : w502878 {β.1.1} γ'.1.1 = 1 := by simp [w502878, w719260 γ' h']
        rw [one']
        simp only [hf]
        ring
      have eβ : w502878 {β.1.1} β.1.1 = 1 := by simp [w502878]
      rw [← Finset.sum_congr rfl e, deg, eβ]
    have w641148 : 1 / (p : ℝ) ^ β.1.2 ≤ f γ :=
      (one_div_le_one_div_of_le (pos _) (pow_le_pow_right₀ hp.le hk)).trans
        (div_le_div_of_nonneg_right (one γ hγ) (pos _).le)
    have split := Finset.add_sum_erase s.support f hγ
    have zero : ∀ γ' ∈ s.support.erase γ, f γ' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ => nonneg γ').1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun γ' _ => nonneg γ'))
    have w463882 : f γ = 1 / (p : ℝ) ^ β.1.2 := by
      rw [Finset.sum_eq_zero zero, add_zero] at split; linarith
    have hsum : ∑ γ' ∈ s.support, (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ.1.2 * f γ := by
      rw [← Finset.add_sum_erase _ _ hγ, Finset.sum_eq_zero fun γ' h' => ?_, add_zero]
      · simp only [hf]; ring
      · calc (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ'.1.2 * f γ' := by simp only [hf]; ring
          _ = 0 := by rw [zero γ' h', mul_zero]
    rw [hsum, w463882, mul_one_div] at height
    have : (γ.1.2 : ℝ) ≤ β.1.2 := by exact_mod_cast hk
    exact absurd height (not_lt.2 (div_le_div_of_nonneg_right this (pos _).le))
  · have := Fintype.ofFinite ι
    rw [w580878 w795580 1, w935783, single]
    simp

omit [Finite ι] in
private theorem w886935 [Fintype ι] {E : Type} [Ring E] [Algebra (w646443 p) E]
    {T : v174850 (w357961.w560388.w846893.w088082 dep) →₀ E} {e : (ι → ℤ) → v129527 (w646443 p) dep}
    {ϱ : v129527 (w646443 p) dep →ₐ[w646443 p] E} {ν : v973332 dep → E} (hl : Lift p (w646443 p) D T e ϱ ν) (β : v973332 dep) :
    ∃ r : v174850 dep →₀ E, ϱ (MvPolynomial.X β) = ν β + (r.sum fun _ f => f) ∧
      ∀ s, r s ∈ w406730 p (w646443 p) D T s ∧ (s ∈ r.support →
        (∀ l, w935783 p (w502878 {l}) s = w935783 p (w502878 {l}) (Finsupp.single β 1)) ∧
          v818239 p (Finsupp.single β 1) < v818239 p s) := by
  classical
  have h := hl.lead (Finsupp.single β 1) Finset.univ.toList (Finset.nodup_toList _)
    fun β' => Finset.mem_toList.2 (Finset.mem_univ β')
  have prod :
      (Finset.univ.toList.map fun β' => ν β' ^ (Finsupp.single β 1 : v174850 dep) β').prod = ν β := by
    rw [List.prod_map_eq_pow_single β _ fun β' w713276 _ => by simp [Ne.symm w713276],
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ β)),
      pow_one, Finsupp.single_eq_same, pow_one]
  rw [prod, ← MvPolynomial.X] at h
  obtain ⟨r, hr, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  refine ⟨r, by rw [hsum]; abel, fun s => ⟨SetLike.le_def.1 (iSup_le fun _ => le_rfl) (hr s),
    fun hs => ?_⟩⟩
  by_contra w713276
  exact Finsupp.mem_support_iff.1 hs
    ((Submodule.mem_bot (w646443 p)).1 (SetLike.le_def.1 (iSup_le fun h => (w713276 h).elim) (hr s)))

omit [Finite ι] in
private theorem w139734 (β : v973332 dep) : w344779 {β} = Pi.single β 1 :=
  funext fun γ => by by_cases h : γ = β <;> simp [w344779, h]

end Action

theorem w662427 : w714895 := by
  intro p _ ι _ _ dep
  obtain ⟨π, e, hd, hl⟩ := w357961.w560388.w846893.v118388 p dep (w646443 p)
  refine ⟨π, e, hd, fun Ω κ X P D η hR hp g => ?_⟩
  have cut : ∀ β : v973332 dep, P.R + P.Δ + 2 < p := fun β => by
    have : (1 : ℝ) ≤ Fintype.card (v973332 dep) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β⟩
    nlinarith
  obtain ⟨ϱ, ν, hlift⟩ := hl g.N.tov747052.w775052 D g.a.T g.a.rep fun I β hI =>
    w668950 g (cut β) I β hI
  choose r hr using w886935 hlift
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨{ N := g.N, G := w510486 p g.a.G D, ϱ := ϱ, ν := ν, r := r
            generator := fun β => (hr β).1
            w727026 := fun β t => by
              rw [← Finsupp.single_eq_pi_single]
              exact w817334 hp0 (w256244 g.a (hlift.w870149 β)) t
            w410106 := fun β s t => w817334 hp0 (w256244 g.a ((hr β).2 s).1) t
            w734052 := fun β s hs => w277995 (((hr β).2 s).2 hs).1 (((hr β).2 s).2 hs).2
            commute := fun β β' s s' =>
              ⟨w864581 g.a.rep (hlift.w870149 β) (hlift.w870149 β'),
                w864581 g.a.rep (hlift.w870149 β) ((hr β').2 s').1,
                w864581 g.a.rep ((hr β).2 s).1 ((hr β').2 s').1⟩
            L := w204284 g
            point := fun z T t c hc => ?_
            last := fun β => ?_ }⟩
  · obtain ⟨J, w513829, w032394⟩ := hlift.point z
    rw [sub_eq_zero.1 (w952135 g hp w032394)]
    exact w453973 g _ T (w762111 (fun w hw β _ => hw β) w513829) t c hc
  · obtain ⟨J, w513829, f, w029106, hf⟩ := hlift.top β
    refine ⟨f, w029106, fun t c hc => ?_⟩
    rw [← hf, ← w139734 β]
    refine w453973 g _ {β} (w762111 (fun w hw β' hβ' => ?_) w513829) t c ?_
    · rw [Finset.mem_singleton.1 hβ']; exact hw.1
    · rw [Finset.sum_singleton]; exact hc

end w439130.w873140
