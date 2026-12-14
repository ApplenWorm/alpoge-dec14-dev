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

theorem v042732 [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) :=
  w998530 fun y => by simp [smul, Sub.map, w744018]
theorem v981480 {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp [smul, Sub.map, w744018]
theorem v113715 (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := v981480.1 hy; exact S.1.smul_mem q hx
theorem v255199 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q :=
  Subtype.ext (Submodule.map_sup S.1 S'.1 _)
theorem v498937 (S : M.Sub ι) : S.smul 1 = S := w998530 fun y => by simp [v981480]
theorem v591520 (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p :=
  w998530 fun y => by simp [v981480, mul_smul]
theorem w751629 (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t :=
  w998530 fun y => by simp [v981480]
theorem w931887 (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.w530411 B).smul q = (S.smul q).w530411 (B.smul q) := by
  refine w998530 fun y => ⟨fun hy => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · obtain ⟨x, ⟨h₁, h₂⟩, rfl⟩ := v981480.1 hy
    exact ⟨v981480.2 ⟨_, h₁, rfl⟩, v981480.2 ⟨_, h₂, rfl⟩⟩
  · obtain ⟨a, ha, w986238⟩ := v981480.1 h₁
    obtain ⟨b, hb, w779527⟩ := v981480.1 h₂
    exact v981480.2 ⟨Sum.elim a b, ⟨ha, hb⟩, funext (Sum.rec (congrFun w986238) (congrFun w779527))⟩
theorem v228564 (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine w998530 fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := v981480.1 hy
    exact v998217.2 fun i => v981480.2 ⟨_, v998217.1 hx i, rfl⟩
  · choose a ha e using fun i => v981480.1 (v998217.1 hy i)
    exact v981480.2 ⟨fun i => a i (), v998217.2 ha, funext fun i => congrFun (e i) ()⟩
theorem w918297 [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ v663963 (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.v663963 t).smul q = S.smul q ⊓ (B.smul q).v663963 t := by
  refine w998530 fun y => ⟨fun hy => ?_, fun ⟨hy, hy'⟩ => ?_⟩
  · obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := v981480.1 hy
    exact ⟨v981480.2 ⟨x, hx, rfl⟩, v981480.2 ⟨_, hx', (map_smul _ q x).symm⟩⟩
  obtain ⟨x, hx, rfl⟩ := v981480.1 hy
  obtain ⟨b, hb, w779527⟩ := v981480.1 hy'
  have hz : v089970 M.W t x - b ∈ (⊥ : M.Sub κ).1 :=
    h ▸ ⟨sub_mem (Submodule.mem_sup_left ⟨x, hx, rfl⟩) (Submodule.mem_sup_right hb), by simp [w744018, smul_sub, w779527]⟩
  exact v981480.2 ⟨x, ⟨hx, show v089970 M.W t x ∈ B.1 from sub_eq_zero.1 (v860310.1 hz) ▸ hb⟩, rfl⟩
theorem w455950 {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => v041526.2 ⟨_, v981480.2 ⟨a • x, S.1.smul_mem a hx, rfl⟩, _,
    v981480.2 ⟨b • x, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end v747052.Sub

namespace v556251
open v747052.Sub
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem w808648 (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.w944867 _ _ hS
theorem w679642 (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.w857491 t (S.smul q) = (T.w857491 t S).smul q := w956639 t _ hS
private theorem w026164 (q : ℤ) (X Y : T.Sub ι) : T.rel (X.smul q) (Y.smul q) ≤ T.rel X Y := by
  classical
  rw [v042732, v042732, T.tow924590.w399684]; exact T.tow924590.w895721 _ le_sup_left

variable (T q t) in
structure w633124 (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.w857491 t S

namespace w633124
theorem w857491 (h : T.w633124 q t S) (s : ℝ) : T.w633124 q t (T.w857491 s S) :=
  ⟨T.w647272 s S h.mem, by rw [← w679642 s q h.mem, h.eq, ← w571527 _ _ h.mem, ← w571527 _ _ h.mem, add_comm]⟩
theorem v479243 (h : T.w633124 q t S) (h' : T.w633124 q t S') : T.w633124 q t (S ⊔ S') :=
  ⟨(T.C ι).supClosed h.mem h'.mem, by rw [v255199, h.eq, h'.eq, w268126 t h.mem h'.mem]⟩
theorem map (h : T.w633124 q t S) (g : Matrix κ ι ℤ) : T.w633124 q t (S.map g) :=
  ⟨T.w944867 g S h.mem, by rw [w751629, h.eq, w956639 t g h.mem]⟩
theorem w530411 (h : T.w633124 q t S) {B : T.Sub κ} (h' : T.w633124 q t B) : T.w633124 q t (S.w530411 B) :=
  ⟨T.w576429 S h.mem B h'.mem, by rw [w931887, h.eq, h'.eq, w309448 t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.w633124 q t U) (ι : Type) [Fintype ι] : T.w633124 q t (U.pow ι) :=
  ⟨v556251.v027533 h.mem, by rw [v747052.Sub.v228564, h.eq, w943659 t h.mem]⟩

variable (ho : T.w633124 q t T.o)
include ho
theorem w186085 [DecidableEq ι] (h : T.w633124 q t S) : S ⊓ v663963 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (w733473 (T.w088030 _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hP := (ho.pow ι).w857491 φ
  have hA := h.v479243 hP
  have e := T.tow924590.w865360 (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.w857491 φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← v042732, ← v042732, hA.eq, hP.eq, w530617 t hA.mem hP.mem] at e
  have fin := w986126 (w919793 φ h.mem) (w366062 φ (T.w217317 ι))
  have z := (ENNReal.add_right_inj fin).1 (e.symm.trans (add_zero _).symm)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict z).trans le_sup_right)
theorem w088030 (h : T.w633124 q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.w633124 q t B) :
    T.w633124 q t (S ⊓ B.v663963 g) := by
  classical
  refine ⟨T.w088030 g S h.mem B h'.mem, ?_⟩
  rw [w918297 g (w186085 ho ((h.map g).v479243 h')), h.eq, h'.eq, w333525 t g h.mem h'.mem]
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.w633124 q t (U a)) (e : w801853 ℤ A ι) :
    T.w633124 q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | w530411 e e' ih ih' => exact ih.w530411 ih'
  | map g _ e ih => exact ih.map g
  | w636857 g e e' ih ih' => exact w088030 ho ih g ih'
theorem w638957 {A : Type} {U : A → T.Sub Unit} (gen : T.tow738040.v893965 U) (hU : ∀ a, T.w633124 q t (U a))
    (hS : S ∈ T.L ι) : T.w633124 q t S := by
  have hC := T.w455080 ι hS
  refine ⟨hC, le_antisymm (T.tow961244.w190289 fun ε hε => ?_)
    (T.tow961244.w190289 fun ε hε => ?_)⟩ <;> obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
  · have hE := eval ho hU e
    refine (T.w668624 _ ((e.eval U).smul q) _).trans ((add_le_add (w026164 q S _) ?_).trans he.le)
    rw [hE.eq, w530617 t hE.mem hC]
  · have hE := eval ho hU e
    refine (T.w668624 _ ((e.eval U).smul q) _).trans ((add_le_add ?_ (w026164 q _ S)).trans he.le)
    rw [hE.eq, w530617 t hC hE.mem]
theorem w246728 {A : Type} {U : A → T.Sub Unit} (gen : T.tow738040.v893965 U) (hU : ∀ a, T.w633124 q t (U a))
    (hS : S ∈ T.C ι) : T.w633124 q t S := by
  have hW : ∀ ψ : ℝ, T.w247121 ψ (S.smul q) = T.w247121 ψ (T.w857491 t S) := fun ψ => by
    have hP := (ho.pow ι).w857491 (ψ - t)
    have hw := (w638957 ho gen hU (w919793 (ψ - t) hS)).eq
    unfold w247121 at hw ⊢
    rwa [v255199, hP.eq, w268126 t hS hP.mem, ← w571527 _ _ w909028, add_sub_cancel] at hw
  exact ⟨hS, le_antisymm (w733473 (w808648 q hS) (T.w647272 t S hS) fun φ => hW φ ▸ w460724 _ _)
    (w733473 (T.w647272 t S hS) (w808648 q hS) fun φ => hW φ ▸ w460724 _ _)⟩
end w633124

theorem w450649 (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.w857491 k S) (T.w857491 φ (T.o.pow ι))) atTop (𝓝 0) := by
  have w344057 := T.tails _ (w919793 0 hS)
  have tl' : Tendsto (fun ψ : ℝ => T.rel (T.w247121 0 S) (T.w857491 (-ψ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w344057 (fun _ => zero_le) fun _ => le_self_add
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tl'.comp (tendsto_atTop_add_const_right _ (-φ) tendsto_natCast_atTop_atTop)) (fun _ => zero_le) fun k => ?_
  have e : T.w857491 φ (T.o.pow ι) = T.w857491 k (T.w857491 (-((k : ℝ) + -φ)) (T.o.pow ι)) := by
    rw [← w571527 _ _ w909028]; congr 1; ring
  show _ ≤ T.rel (T.w247121 0 S) (T.w857491 (-((k : ℝ) + -φ)) (T.o.pow ι))
  rw [e, w530617 _ hS (T.w647272 _ _ w909028)]
  exact T.tow924590.w473026 (w460724 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.w857491 1 S)
include h
theorem w463684 (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.w857491 k S := by
  induction k with
  | zero => simp [v747052.Sub.v498937, w033000 hS]
  | succ k ih =>
    rw [pow_succ', v747052.Sub.v591520, ih, h _ (T.w647272 _ _ hS), ← w571527 _ _ hS]
    congr 1; push_cast; ring
theorem w493584 (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (v113715 q S) (w733473 hS (w808648 q hS) fun φ => T.strict ?_)
  refine le_antisymm (ge_of_tendsto' (w450649 hS φ) fun k => ?_) zero_le
  calc T.rel S (T.w247121 φ (S.smul q)) ≤ T.rel (S.smul q ⊔ T.w857491 k S) (S.smul q ⊔ T.w857491 φ (T.o.pow ι)) :=
        T.tow924590.w473026 (by rw [← w463684 h hS k]; exact w455950 hq.pow_right S) _
    _ ≤ T.rel (S.smul q) (S.smul q) + T.rel (T.w857491 k S) (T.w857491 φ (T.o.pow ι)) := T.tow924590.w168318 _ _ _ _
    _ = _ := by rw [T.tow924590.w616425, zero_add]
theorem w815958 (hℓ : ℓ.Prime) : T.v001542 ℓ := by
  intro ι _ _ S hS q hq
  have hp := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨r, hr, hnd⟩ := (FiniteMultiplicity.of_prime_left hp hq).exists_eq_pow_mul_and_not_dvd
  rw [← v042732, padicValInt.of_ne_one_ne_zero, ← w463684 h hS]
  nth_rw 1 [hr]
  rw [v747052.Sub.v591520, w493584 h (hp.coprime_iff_not_dvd.2 hnd).symm hS]
end Prime
end v556251

end w357961
