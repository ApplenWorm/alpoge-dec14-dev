module

public import P.M97063
public import P.M24769

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace w357961

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem v042732 [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) := by
  unfold smul
  congr!
theorem v981480 {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp only [smul, v501117, w744018, v834731]
theorem v113715 (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun _ hy =>
  let ⟨_, hx, e⟩ := v981480.1 hy
  e ▸ S.1.smul_mem q hx
theorem v255199 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q := v732127 _ S S'
theorem v498937 (S : M.Sub ι) : S.smul 1 = S := by classical rw [v042732, one_smul, v117787]
theorem v591520 (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p := by
  classical simp only [v042732, v708928, Matrix.smul_mul, Matrix.one_mul, smul_smul]
theorem w751629 (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t := by
  classical simp only [v042732, v708928, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
theorem w931887 (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.w530411 B).smul q = (S.smul q).w530411 (B.smul q) := by
  classical
  rw [v042732, v042732, v042732, ← w264154, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
theorem v228564 (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine w998530 fun y => ?_
  simp only [v981480, v998217]
  refine ⟨fun ⟨x, hx, e⟩ i => ⟨_, hx i, e ▸ rfl⟩, fun h => ?_⟩
  choose x hx e using h
  exact ⟨fun i => x i (), hx, funext fun i => congrFun (e i) ()⟩
theorem w918297 [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ v663963 (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.v663963 t).smul q = S.smul q ⊓ (B.smul q).v663963 t := by
  refine w998530 fun y => ?_
  simp only [v981480, v695908, v205885]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, _, hx', (map_smul _ _ _).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, b, hb, e⟩
    have : v089970 M.W t x - b ∈ (⊥ : M.Sub κ).1 := h ▸ v695908.2
      ⟨Submodule.sub_mem_sup ⟨x, hx, rfl⟩ hb, v205885.2 (v860310.2 (by
        rw [w744018, v834731, smul_sub, e, map_smul, sub_self]))⟩
    exact ⟨x, ⟨hx, sub_eq_zero.1 (v860310.1 this) ▸ hb⟩, rfl⟩
theorem w455950 {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => v041526.2
    ⟨_, v981480.2 ⟨_, S.1.smul_mem a hx, rfl⟩, _, v981480.2 ⟨_, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end v747052.Sub

namespace v556251
open v747052.Sub
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem w808648 (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.w944867 _ S hS
theorem w679642 (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.w857491 t (S.smul q) = (T.w857491 t S).smul q := w956639 t _ hS

variable (T q t) in
structure w633124 (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.w857491 t S

namespace w633124
theorem w857491 (h : T.w633124 q t S) (s : ℝ) : T.w633124 q t (T.w857491 s S) :=
  ⟨T.w647272 s S h.mem, by rw [← w679642 s q h.mem, h.eq, ← w571527 _ _ h.mem, ← w571527 _ _ h.mem, add_comm]⟩
theorem v479243 (h : T.w633124 q t S) (h' : T.w633124 q t S') : T.w633124 q t (S ⊔ S') :=
  ⟨(T.C ι).sup_mem h.mem h'.mem, by rw [v255199, h.eq, h'.eq, w268126 t h.mem h'.mem]⟩
theorem map (h : T.w633124 q t S) (g : Matrix κ ι ℤ) : T.w633124 q t (S.map g) :=
  ⟨T.w944867 g S h.mem, by rw [w751629, h.eq, w956639 t g h.mem]⟩
theorem w530411 (h : T.w633124 q t S) {B : T.Sub κ} (h' : T.w633124 q t B) : T.w633124 q t (S.w530411 B) :=
  ⟨T.w576429 S h.mem B h'.mem, by rw [w931887, h.eq, h'.eq, w309448 t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.w633124 q t U) (ι : Type) [Fintype ι] : T.w633124 q t (U.pow ι) :=
  ⟨v027533 h.mem, by rw [v747052.Sub.v228564, h.eq, w943659 t h.mem]⟩

variable (ho : T.w633124 q t T.o)
include ho
theorem w186085 [DecidableEq ι] (h : T.w633124 q t S) : S ⊓ v663963 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (w733473 (T.w088030 _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hB := (ho.pow ι).w857491 φ
  have hS := h.v479243 hB
  have e := T.w865360 (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.w857491 φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← v042732, ← v042732, hB.eq, hS.eq, w530617 t hS.mem hB.mem] at e
  have fin := w986126 (w919793 φ h.mem) (w366062 φ (T.w217317 ι))
  have e₀ := (ENNReal.add_right_inj fin).1 ((add_zero _).trans e)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict e₀.symm).trans le_sup_right)
theorem w088030 (h : T.w633124 q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.w633124 q t B) :
    T.w633124 q t (S ⊓ B.v663963 g) := by
  classical
  exact ⟨T.w088030 g S h.mem B h'.mem, by
    rw [w918297 g (ho.w186085 ((h.map g).v479243 h')), h.eq, h'.eq, w333525 t g h.mem h'.mem]⟩
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.w633124 q t (U a)) (e : w801853 ℤ A ι) :
    T.w633124 q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | w530411 _ _ ih ih' => exact ih.w530411 ih'
  | map g _ _ ih => exact ih.map g
  | w636857 g _ _ ih ih' => exact ho.w088030 ih g ih'
theorem w638957 {A : Type} {U : A → T.Sub Unit} (gen : T.tow738040.v893965 U) (hU : ∀ a, T.w633124 q t (U a))
    (hS : S ∈ T.L ι) : T.w633124 q t S := by
  have hC := T.w455080 ι hS
  refine ⟨hC, le_antisymm ?_ ?_⟩
  all_goals
    refine T.w190289 fun ε hε => ?_
    obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
    have hE := ho.eval hU e
    refine (T.w668624 _ ((e.eval U).smul q) _).trans (le_trans (add_le_add ?_ ?_) he.le)
  · exact T.w112482 _ _ _
  · rw [hE.eq, w530617 t hE.mem hC]
  · rw [hE.eq, w530617 t hC hE.mem]
  · exact T.w112482 _ _ _
theorem w246728 {A : Type} {U : A → T.Sub Unit} (gen : T.tow738040.v893965 U) (hU : ∀ a, T.w633124 q t (U a))
    (hS : S ∈ T.C ι) : T.w633124 q t S := by
  have hw : ∀ φ, (T.w247121 φ S).smul q = T.w857491 t (T.w247121 φ S) := fun φ => (ho.w638957 gen hU (w919793 φ hS)).eq
  have hq := w808648 q hS
  have ht := T.w647272 t S hS
  refine ⟨hS, le_antisymm (w733473 hq ht fun φ => ?_) (w733473 ht hq fun φ => ?_)⟩
  · rw [w247121, T.w774946 t φ S hS, ← w247121, ← hw]
    exact v146988 _ (w460724 _ S)
  · refine ((w369498 t hS (w293267 φ hS)).2 (w460724 φ S)).trans ?_
    rw [← hw, w247121, v255199]
    exact sup_le_sup_left (v113715 _ _) _
end w633124

theorem w450649 (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.w857491 k S) (T.w857491 φ (T.o.pow ι))) atTop (𝓝 0) := by
  have h := (T.tails _ (w919793 0 hS)).comp
    (tendsto_atTop_add_const_right _ (-φ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun k => ?_
  refine le_trans ?_ le_self_add
  rw [show φ = k + -(k + -φ) by ring, w571527 _ _ w909028, w530617 _ hS (T.w647272 _ _ w909028)]
  simpa using T.w473026 (w460724 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.w857491 1 S)
include h
theorem w463684 (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.w857491 k S := by
  induction k with
  | zero => rw [pow_zero, v747052.Sub.v498937, Nat.cast_zero, w033000 hS]
  | succ k ih => rw [pow_succ', v747052.Sub.v591520, ih, h _ (T.w647272 _ S hS), ← w571527 _ _ hS, Nat.cast_succ, add_comm]
theorem w493584 (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (v113715 q S) (w733473 hS (w808648 q hS) fun φ => T.strict (le_zero_iff.1 ?_))
  refine ge_of_tendsto' (w450649 hS φ) fun k => ?_
  have e := w455950 (hq.pow_right (n := k)) S
  rw [w463684 h hS] at e
  refine (T.w473026 e _).trans ((T.w168318 _ _ _ _).trans ?_)
  rw [T.w616425, zero_add]
theorem w815958 (hℓ : ℓ.Prime) : T.v001542 ℓ := fun {ι} _ _ S hS q hq => by
  have := Fact.mk hℓ
  obtain ⟨q', e⟩ := padicValInt_dvd (p := ℓ) q
  have hq' : IsCoprime q' ℓ := ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 fun ⟨c, hc⟩ => by
    have : (ℓ : ℤ) ^ (padicValInt ℓ q + 1) ∣ q := ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← e]⟩
    simpa [hq] using (padicValInt_dvd_iff _ q).1 this).symm
  rw [← v042732, ← w463684 h hS]
  nth_rw 1 [e]
  rw [v747052.Sub.v591520, w493584 h hq' hS]
end Prime
end v556251

end w357961
