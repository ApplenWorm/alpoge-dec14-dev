module

public import P.M42762

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w352282
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l : ℝ}

theorem w134549 (h : w478944 p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) : (a : ZMod p) ≠ b := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (ha.trans_le h.w868376), ZMod.val_cast_of_lt (hb.trans_le h.w868376)] at this
  exact hab this
theorem w296191 (h : w478944 p η l) : (w070878 p).card = 3 := by
  have h₁ : (0 : ZMod p) ≠ 2 := by exact_mod_cast w134549 h (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h₂ : (0 : ZMod p) ≠ 3 := by exact_mod_cast w134549 h (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h₃ : (2 : ZMod p) ≠ 3 := by exact_mod_cast w134549 h (a := 2) (b := 3) (by omega) (by omega) (by omega)
  rw [w070878, Finset.card_map, Finset.card_eq_three]
  exact ⟨0, 2, 3, h₁, h₂, h₃, rfl⟩
theorem w243658 (h : w478944 p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ w070878 p := by
  have h₁ : (6 : ZMod p) ≠ 0 := by exact_mod_cast w134549 h (a := 6) (b := 0) (by omega) (by omega) (by omega)
  have h₂ : (6 : ZMod p) ≠ 2 := by exact_mod_cast w134549 h (a := 6) (b := 2) (by omega) (by omega) (by omega)
  have h₃ : (6 : ZMod p) ≠ 3 := by exact_mod_cast w134549 h (a := 6) (b := 3) (by omega) (by omega) (by omega)
  simp [w070878, h₁, h₂, h₃]
theorem w976379 (h : w478944 p η l) : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast w134549 h (a := 4) (b := 0) (by omega) (by omega) (by omega)
theorem w598981 {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : v954643 p), Finsupp.single b 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  exact ⟨by simpa [h, h.symm] using DFunLike.congr_fun e a, by simpa [h, h.symm] using DFunLike.congr_fun e b⟩

def v395425 (p : ℕ) (l : ℝ) : ℝ≥0 := ((w070878 p).card : ℝ≥0) * l.toNNReal
omit [Fact p.Prime] in
theorem w952825 (h : w478944 p η l) : (v384309 η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.w079641]) (by linarith [h.w173977]))
omit [Fact p.Prime] in
theorem w018996 (h : w478944 p η l) : (w452652 η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.w079641]) (by linarith [h.w512593]))
theorem w673578 (h : w478944 p η l) : v395425 p l = w452652 η l + v384309 η l := by
  refine NNReal.eq ?_
  rw [v395425, w296191 h, NNReal.coe_add, w952825 h, w018996 h, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [h.w079641])]
  push_cast
  ring

structure w265261 (p : ℕ) [Fact p.Prime] (η l : ℝ) (w225239 w471001 : ℝ → ℝ≥0) : Prop where
  hp : w485894 p w225239
  hm : w485894 p w471001
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, w471001 μ ≤ v384309 η l ∧ w225239 μ - v384309 η l = v034202 η l μ
  w482450 : ∀ (M : w322504.{0} (w702044 p)) (B : w052702 p M) (d d' : v954643 p), LinearIndependent (ZMod p) ![d, d'] →
    ∀ S : Set ℝ, MeasurableSet S →
      v812354 p (w070878 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (w990774 p d d' v)) (6 : ZMod p) =
        B.F (S.indicator w225239) (w990774 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator w471001) (w990774 p d d' (2 : ZMod p))
theorem w763846 (h : w478944 p η l) : ∃ w225239 w471001, w265261 p η l w225239 w471001 :=
  let ⟨w225239, w471001, hp, hm, val, w482450⟩ := w055835 h
  ⟨w225239, w471001, hp, hm, fun μ hμ => ⟨(val μ hμ).1, (val μ hμ).2.1⟩, w482450⟩

theorem w977680 (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * w609296 η l = (S ∩ w247121 η l).indicator γ ∧
      S.indicator γ * (1 - w609296 η l) = (S \ w247121 η l).indicator γ := by
  constructor <;> funext μ <;> by_cases h₁ : μ ∈ S <;> by_cases h₂ : μ ∈ w247121 η l <;> simp [w609296, h₁, h₂]

variable {w225239 w471001 : ℝ → ℝ≥0} {S : Set ℝ}
theorem w265261.v585129 (hb : w265261 p η l w225239 w471001) (h : w478944 p η l) (hA : w247121 η l ⊆ S) {i : ℕ} (hi : i < j + 1) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    w662315 η l j (v395425 p l) (S.indicator w225239) i μ - v384309 η l = w662315 η l j (w452652 η l) (v034202 η l) i μ ∧
      w662315 η l j (v395425 p l) (S.indicator w471001) i μ - v384309 η l = w662315 η l j (w452652 η l) 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have v₃ := tsub_eq_zero_of_le v₁
  rw [w673578 h]
  by_cases hw : μ ∈ w247121 η l
  · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
    · simp [w662315, w609296, ite_apply, hw, hA hw, v₂, v₃]
    · simp [w662315, w609296, ite_apply, hw, lt, lt.ne]
  · have z : v034202 η l μ = 0 := by simpa [hw] using (h.v596775 μ).2
    rw [z] at v₂
    by_cases hS : μ ∈ S <;> by_cases  i₀ : i = 0 <;> simp [w662315, w609296, ite_apply, hw, hS, i₀, z, v₂, v₃]

theorem w265261.w002167 (hb : w265261 p η l w225239 w471001) (h : w478944 p η l) (hA : w247121 η l ⊆ S) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator w225239 μ * v034202 η l μ : ℝ) = v034202 η l μ * v034202 η l μ + v384309 η l * v034202 η l μ := by
  rcases (zero_le (a := v034202 η l μ)).eq_or_lt with z | pos
  · simp [← z]
  · have v := (hb.val μ hμ).2
    have le : v384309 η l ≤ w225239 μ := (tsub_pos_iff_lt.1 (v ▸ pos)).le
    rw [Set.indicator_of_mem (hA ((h.v596775 μ).2.1 pos)), ← add_mul, ← NNReal.coe_add, ← tsub_add_cancel_of_le le, v]

variable [W.IsDense] (D : v873289 W)
theorem w265261.w173384 (hb : w265261 p η l w225239 w471001) (hS : MeasurableSet S) {e e' : w131897 → ZMod p} (he : w369767 (v908891 e e')) :
    v812354 p (w070878 p) (fun v => D.w173384 (S.indicator fun _ => l.toNNReal) (w339665 e e' v)) (6 : ZMod p) =
      D.w173384 (S.indicator w225239) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂ D.w173384 (S.indicator w471001) fun ω => 1 * e ω + 2 * e' ω := by
  obtain ⟨Z, -, i⟩ := w264918 Unit (w037973 he).1
  obtain ⟨B, hB, -⟩ := (w037973 he).w503276 i.symm
  obtain ⟨B', -, link, -⟩ := D.w361818 (w037973 he) hB
  have line : ∀ γ, w485894 p γ → ∀ v,
      B'.F γ (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = D.w173384 γ (w339665 e e' v) := fun γ hγ v => by
    cases v with
    | infty =>
      refine (link γ (Finsupp.single 1 1) hγ (by simp) (Finsupp.support_single_subset.trans (by simp))).trans ?_
      simp [w339665]
    | coe s =>
      refine (link γ (Finsupp.single 0 1 + s • Finsupp.single 1 1) hγ (fun e => by simpa using DFunLike.congr_fun e 0)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp)))))).trans ?_
      simp [w339665]
  have := hb.w482450 _ B' _ _ (w598981 zero_ne_one) S hS
  simp only [line _ ((w485894.const _).v371112 hS), line _ (hb.hp.v371112 hS), line _ (hb.hm.v371112 hS)] at this
  simpa [w339665] using this

theorem w265261.v436608 (hb : w265261 p η l w225239 w471001) (h : w478944 p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 X Y)) :
    c • w685730 D η l j X Y ⊞₂ w551518 D η l j (S.indicator fun _ => l.toNNReal) (w070878 p) X Y (6 : ZMod p) =
      v201174 D η l j c (S.indicator w225239) (v132842 1 6 X Y) ⊞₂ v201174 D η l j c (S.indicator w471001) (v132842 1 2 X Y) := by
  have hw : MeasurableSet (w247121 η l) := measurableSet_Ioo
  have w871664 := w500738 one_ne_zero 6 hE
  have e : v132842 (-4) 1 Y (v132842 1 6 X Y) = v132842 1 2 X Y := funext fun ω => by
    simp only [v132842, Equiv.apply_symm_apply]
    congr 1
    module
  have w318793 := w500738 (neg_ne_zero.2 (w976379 h)) 1 (w160262 w871664)
  rw [e] at w318793
  have w918499 := w160262 w318793
  obtain ⟨u, u', -⟩ := w250976.1 w918499
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then w609296 η l else 0
  have hω : ∀ i, w485894 p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [w856684 η l, w485894.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, w485894 p a → ∀ i, w485894 p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, w485894.const 0]
  have w740982 : ∀ a : ℝ → ℝ≥0, w662315 η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - w609296 η l) else 0) + fun i => if i = j then a * w609296 η l else 0) := fun a => by
    funext i
    rw [w662315, add_assoc]
    simp [ω]
  have V : w685730 D η l j X Y = w901719 D (j + 1) ω (v132842 1 6 X Y) ⊞₂ w901719 D (j + 1) ω (v132842 1 2 X Y) := by
    rw [w685730, w744239, w540388 j.le_succ (fun _ => w856684 η l) (w250976.1 hE).1,
      w540388 j.le_succ (fun _ => w856684 η l) (w250976.1 hE).2.1,
      ← w561969 D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, w661912, w661912 (w901719 D _ ω (v132842 1 6 X Y)),
      ← e, w561969 D hω hω (fun _ _ _ => le_rfl) (w160262 w871664) (neg_ne_zero.2 (w976379 h)) 1]
  have p₁ := hb.hp.v371112 (hS.diff hw)
  have p₂ := hb.hm.v371112 (hS.diff hw)
  have p₃ := hb.hp.v371112 (hS.inter hw)
  have p₄ := hb.hm.v371112 (hS.inter hw)
  have hc : ∀ i, w485894 p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, w485894 p (γ i)) → (∀ i, w485894 p (δ i)) → ∀ i, w485894 p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [v201174, v201174, w740982, w740982]
  simp only [w977680]
  rw [(w543219 D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) w918499).1,
    (w543219 D (one p₁) (one p₂) (one p₃) (one p₄) w918499).1,
    (w625531 hω hω c u).2.1, (w625531 hω hω c u').2.1, ← w658576, ← V,
    w245494 D j.succ_pos _ u, w245494 D j.succ_pos _ u', w245494 D j.lt_succ_self _ u,
    w245494 D j.lt_succ_self _ u', w551518, (w977680 _ _).1, (w977680 _ _).2,
    hb.w173384 D (hS.diff hw) (w143573 hE j.succ_pos), hb.w173384 D (hS.inter hw) (w143573 hE j.lt_succ_self),
    w531014 _ _ _ _ j.succ_pos, w531014 _ _ _ _ j.succ_pos, w531014 _ _ _ _ j.lt_succ_self, w531014 _ _ _ _ j.lt_succ_self]
  rfl

end w357961.w080701.w352282
