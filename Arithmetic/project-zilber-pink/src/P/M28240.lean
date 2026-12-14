module

public import P.M11961

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w418397)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w352282
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w352282

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l : ℝ}

theorem w134549 (h : w478944 p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) :
    (a : ZMod p) ≠ b := fun e =>
  hab (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le h.w868376)
    (hb.trans_le h.w868376))

private theorem v990159 (h : w478944 p η l) {a b : ℕ} (ha : a < 7 := by norm_num)
    (hb : b < 7 := by norm_num) (hab : a ≠ b := by norm_num) : (a : ZMod p) ≠ b :=
  w134549 h ha hb hab

theorem w296191 (h : w478944 p η l) : (w070878 p).card = 3 := by
  rw [w070878, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3, by exact_mod_cast v990159 h (a := 0) (b := 2),
    by exact_mod_cast v990159 h (a := 0) (b := 3), by exact_mod_cast v990159 h (a := 2) (b := 3), rfl⟩

theorem w243658 (h : w478944 p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ w070878 p := by
  simp only [w070878, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  rintro ⟨x, hx | hx | hx, w273365⟩ <;> subst hx <;> have := OnePoint.coe_injective w273365
  · exact (v990159 h (a := 0) (b := 6)) (by exact_mod_cast this)
  · exact (v990159 h (a := 2) (b := 6)) (by exact_mod_cast this)
  · exact (v990159 h (a := 3) (b := 6)) (by exact_mod_cast this)

theorem w976379 (h : w478944 p η l) : (4 : ZMod p) ≠ 0 := by exact_mod_cast v990159 h (a := 4) (b := 0)

theorem w598981 {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : v954643 p), Finsupp.single b 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ha := DFunLike.congr_fun hst a
  have hb := DFunLike.congr_fun hst b
  simp [h, h.symm] at ha hb
  exact ⟨ha, hb⟩

def v395425 (p : ℕ) (l : ℝ) : ℝ≥0 := ((w070878 p).card : ℝ≥0) * l.toNNReal

omit [Fact p.Prime] in
theorem w952825 (h : w478944 p η l) : (v384309 η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.v596482]) (by linarith [h.w173977]))

omit [Fact p.Prime] in
theorem w018996 (h : w478944 p η l) : (w452652 η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.v596482]) (by linarith [h.w512593]))

theorem w673578 (h : w478944 p η l) : v395425 p l = w452652 η l + v384309 η l := by
  apply NNReal.eq
  rw [NNReal.coe_add, w952825 h, w018996 h, v395425, w296191 h]
  push_cast
  rw [Real.coe_toNNReal _ (by linarith [h.v596482])]
  ring

structure w265261 (p : ℕ) [Fact p.Prime] (η l : ℝ) (w225239 w471001 : ℝ → ℝ≥0) : Prop where
  hp : w485894 p w225239
  hm : w485894 p w471001
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, w471001 μ ≤ v384309 η l ∧ w225239 μ - v384309 η l = v034202 η l μ
  w482450 : ∀ (M : w322504.{0} (w702044 p)) (B : w052702 p M) (d d' : v954643 p),
    LinearIndependent (ZMod p) ![d, d'] → ∀ S : Set ℝ, MeasurableSet S →
      v812354 p (w070878 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (w990774 p d d' v))
          (6 : ZMod p) =
        B.F (S.indicator w225239) (w990774 p d d' (6 : ZMod p)) ⊞₂
          B.F (S.indicator w471001) (w990774 p d d' (2 : ZMod p))

theorem w763846 (h : w478944 p η l) : ∃ w225239 w471001, w265261 p η l w225239 w471001 := by
  obtain ⟨w225239, w471001, hp, hm, w573381, hc⟩ := w055835 h
  exact ⟨w225239, w471001, hp, hm, fun μ hμ => ⟨(w573381 μ hμ).1, (w573381 μ hμ).2.1⟩, hc⟩

theorem w977680 (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * w609296 η l = (S ∩ w247121 η l).indicator γ ∧
      S.indicator γ * (1 - w609296 η l) = (S \ w247121 η l).indicator γ := by
  constructor <;> funext x <;> by_cases hS : x ∈ S <;> by_cases hW : x ∈ w247121 η l <;>
    simp [w609296, hS, hW]

variable {w225239 w471001 : ℝ → ℝ≥0} {S : Set ℝ}

private theorem w910943 (h : w478944 p η l) {μ : ℝ} (hw : μ ∉ w247121 η l) : v034202 η l μ = 0 := by
  by_contra ne
  exact hw ((h.v596775 μ).2.1 (pos_iff_ne_zero.2 ne))

theorem w265261.v585129 (hb : w265261 p η l w225239 w471001) (h : w478944 p η l) (hA : w247121 η l ⊆ S)
    {i : ℕ} (hi : i < j + 1) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    w662315 η l j (v395425 p l) (S.indicator w225239) i μ - v384309 η l =
        w662315 η l j (w452652 η l) (v034202 η l) i μ ∧
      w662315 η l j (v395425 p l) (S.indicator w471001) i μ - v384309 η l =
        w662315 η l j (w452652 η l) 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have h3 : v395425 p l - v384309 η l = w452652 η l := by rw [w673578 h, add_tsub_cancel_right]
  simp only [w662315, Pi.add_apply]
  by_cases hw : μ ∈ w247121 η l
  · have hS : μ ∈ S := hA hw
    have hm0 : w471001 μ - v384309 η l = 0 := tsub_eq_zero_of_le hm
    have o : w609296 η l μ = 1 := by simp [w609296, hw]
    split_ifs <;> simp_all <;> omega
  · have w603763 := w910943 h hw
    have gp : w225239 μ ≤ v384309 η l := by rw [← tsub_eq_zero_iff_le, hp, w603763]
    have ind : ∀ γ : ℝ → ℝ≥0, γ μ ≤ v384309 η l → S.indicator γ μ - v384309 η l = 0 := fun γ hγ =>
      tsub_eq_zero_of_le ((Set.indicator_le_self' (fun _ _ => bot_le) μ).trans hγ)
    have o : w609296 η l μ = 0 := by simp [w609296, hw]
    split_ifs <;> simp [o, ind _ gp, ind _ hm, w603763]

theorem w265261.w002167 (hb : w265261 p η l w225239 w471001) (h : w478944 p η l)
    (hA : w247121 η l ⊆ S) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator w225239 μ * v034202 η l μ : ℝ) = v034202 η l μ * v034202 η l μ + v384309 η l * v034202 η l μ := by
  obtain ⟨-, hp⟩ := hb.val μ hμ
  by_cases hw : μ ∈ w247121 η l
  · have pos : 0 < v034202 η l μ := (h.v596775 μ).2.2 hw
    have e : w225239 μ = v034202 η l μ + v384309 η l := by
      rw [← hp]
      exact (tsub_add_cancel_of_le (tsub_pos_iff_lt.1 (hp ▸ pos)).le).symm
    rw [Set.indicator_of_mem (hA hw), e]
    push_cast
    ring
  · simp [w910943 h hw]

private theorem w507542 {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (c : Prop) [Decidable c] :
    w485894 p (if c then γ else 0) := by
  split_ifs
  exacts [hγ, w485894.const 0]

variable [W.IsDense] (D : v873289 W)

omit [W.IsDense] in
private theorem w593109 (D : v873289 W) {e e' : w131897 → ZMod p} (he : w369767 (v908891 e e')) :
    ∃ g : w328301, ∀ γ, w485894 p γ → ∀ v, D.w173384 γ (w339665 e e' v) =
      g • (D.B (.refl ℕ)).F γ (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) := by
  have hc : w369767 (v908891 (v724479 p 0) (v724479 p 1)) :=
    (w750216 (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2))).comp
      (w546029 (finTwoArrowEquiv (ZMod p)))
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : w205776 g (v724479 p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : w205776 g (v724479 p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, fun γ hγ v => ?_⟩
  have line : v489398 p (.refl ℕ) (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      w339665 (v724479 p 0) (v724479 p 1) v := by
    cases v with
    | infty => exact w037283 _ 1
    | coe s =>
      simp only [w990774, w339665, w964112, w246463, w037283, ZMod.natCast_zmod_val]; rfl
  have ne : w990774 p (Finsupp.single 0 1 : v954643 p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [w990774]
    | coe s => exact fun h => by simpa [w990774] using DFunLike.congr_fun h 0
  rw [D.link _ γ _ hγ ne, line, D.eqv γ hγ g _ (w250976.1 (w418397 hc v).1).1]
  cases v <;> rfl

private theorem w480212 {e e' : w131897 → ZMod p} (c : ZMod p) :
    w339665 e e' (c : OnePoint (ZMod p)) = fun ω => 1 * e ω + c * e' ω :=
  funext fun ω => by simp [w339665]

theorem w265261.w173384 (hb : w265261 p η l w225239 w471001) (hS : MeasurableSet S)
    {e e' : w131897 → ZMod p} (he : w369767 (v908891 e e')) :
    v812354 p (w070878 p) (fun v => D.w173384 (S.indicator fun _ => l.toNNReal) (w339665 e e' v))
        (6 : ZMod p) =
      D.w173384 (S.indicator w225239) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂
        D.w173384 (S.indicator w471001) fun ω => 1 * e ω + 2 * e' ω := by
  have hl : w485894 p (S.indicator fun _ => l.toNNReal) := (w485894.const _).v371112 hS
  obtain ⟨g, hg⟩ := w593109 D he
  have key := hb.w482450 W.M (D.B (.refl ℕ)) _ _
    (w598981 (p := p) (a := 0) (b := 1) (by norm_num)) S hS
  rw [funext (hg _ hl), ← w862898, key, w497732,
    ← hg _ (hb.hp.v371112 hS), ← hg _ (hb.hm.v371112 hS), w480212, w480212]

theorem w265261.v436608 (hb : w265261 p η l w225239 w471001) (h : w478944 p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 X Y)) :
    c • w685730 D η l j X Y ⊞₂
        w551518 D η l j (S.indicator fun _ => l.toNNReal) (w070878 p) X Y (6 : ZMod p) =
      v201174 D η l j c (S.indicator w225239) (v132842 1 6 X Y) ⊞₂ v201174 D η l j c (S.indicator w471001) (v132842 1 2 X Y) := by
  obtain ⟨hX, hY, -⟩ := w250976.1 hE
  have w166854 : w369767 (v908891 (v132842 1 2 X Y) Y) := w500738 one_ne_zero 2 hE
  have eA : v132842 1 6 X Y = v132842 4 1 Y (v132842 1 2 X Y) := funext fun ω => by
    simp only [v132842, Equiv.apply_symm_apply]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hAB : w369767 (v908891 (v132842 1 6 X Y) (v132842 1 2 X Y)) := eA ▸ w500738 (w976379 h) 1 (w160262 w166854)
  obtain ⟨hA, hB, -⟩ := w250976.1 hAB
  have w035321 : w485894 p (1 - w609296 η l) := (w485894.const 1).v121055 (w856684 (p := p) η l).1
  set lo := fun i => if i < j then c • w609296 η l else 0 with hlo
  have low : ∀ i, w485894 p (lo i) := fun i => w507542 ((w856684 η l).smul c) _
  have w568650 : ∀ i, w485894 p (if i < j then w609296 η l else 0) := fun i =>
    w507542 (w856684 η l) _
  have w245986 : c • w685730 D η l j X Y =
      w901719 D (j + 1) lo (v132842 1 6 X Y) ⊞₂ w901719 D (j + 1) lo (v132842 1 2 X Y) := by
    rw [w685730, w744239, w540388 j.le_succ (fun _ => w856684 η l) hX,
      w540388 j.le_succ (fun _ => w856684 η l) hY, w658576,
      ← (w625531 (D := D) w568650 w568650 c hX).2.1, ← (w625531 (D := D) w568650 w568650 c hY).2.1]
    have e : (c • fun i => if i < j then w609296 η l else 0) = lo :=
      funext fun i => by by_cases hi : i < j <;> simp [hlo, hi]
    rw [e, eA, w561969 D low low (fun _ _ _ => le_rfl) (w160262 w166854) (w976379 h) 1,
      w661912 (w901719 D (j + 1) lo Y),
      w561969 D low low (fun _ _ _ => le_rfl) hE one_ne_zero 2]
  have q0 : ∀ {γ}, w485894 p γ → ∀ i, w485894 p (if i = 0 then γ * (1 - w609296 η l) else 0) :=
    fun hγ _ => w507542 (hγ.mul w035321) _
  have w868977 : ∀ {γ}, w485894 p γ → ∀ i, w485894 p (if i = j then γ * w609296 η l else 0) :=
    fun hγ _ => w507542 (hγ.mul (w856684 η l)) _
  have e : ∀ γ, w662315 η l j c γ = lo + ((fun i => if i = 0 then γ * (1 - w609296 η l) else 0) +
      fun i => if i = j then γ * w609296 η l else 0) := fun _ => add_assoc _ _ _
  have hp := hb.hp.v371112 hS
  have hm := hb.hm.v371112 hS
  have d : ∀ (c' : ZMod p) i, i < j + 1 →
      (fun ω => 1 * (w117678 p i ∘ X) ω + c' * (w117678 p i ∘ Y) ω) = w117678 p i ∘ v132842 1 c' X Y :=
    fun c' i hi => (w531014 1 c' X Y hi).symm
  rw [v201174, v201174, e, e, (w543219 D (δ := _ + _) (δ' := _ + _) low low (fun i => (q0 hp i).add (w868977 hp i))
      (fun i => (q0 hm i).add (w868977 hm i)) hAB).1, (w543219 D (q0 hp) (q0 hm) (w868977 hp) (w868977 hm) hAB).1,
    w245494 D j.succ_pos _ hA, w245494 D j.succ_pos _ hB,
    w245494 D j.lt_succ_self _ hA, w245494 D j.lt_succ_self _ hB, w245986, w551518,
    (w977680 S _).1, (w977680 S _).2,
    hb.w173384 D (S := S \ w247121 η l) (hS.diff measurableSet_Ioo) (w143573 hE j.succ_pos),
    hb.w173384 D (S := S ∩ w247121 η l) (hS.inter measurableSet_Ioo) (w143573 hE j.lt_succ_self),
    d 6 0 j.succ_pos,
    d 2 0 j.succ_pos, d 6 j j.lt_succ_self, d 2 j j.lt_succ_self,
    (w977680 S w225239).1, (w977680 S w225239).2, (w977680 S w471001).1,
    (w977680 S w471001).2]

end w357961.w534253.w357961.w080701.w352282
