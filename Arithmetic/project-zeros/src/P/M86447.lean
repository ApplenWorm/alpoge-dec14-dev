module

public import P.M26387
public import P.M91774
public import P.M18057
public import P.M27881
public import P.M65867
public import P.M22305
public import P.M10674
public import P.M30984
public import P.M39982
public import P.M92575
public import P.M94311
public import P.M24690

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w632659
variable {p m : ℕ}

theorem w853015 {a : w617383 p m} (ha : w820074 a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) : c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • v663444 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem w329563 {a : w617383 p m} (h0 : a 0 = 0) (j : ℕ) : v657442 (v663444 0) ⊓ v642264 a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem w382238 {a : w617383 p m} (h0 : a 0 = 0) (ha : w820074 a) {j : ℕ} (hj : j ≤ m + 1) :
    v657442 (v663444 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ v657442 (v663444 0) = v642264 (v663444 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, w389867.v534788 le_rfl, zero_smul]
  rw [v642264, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ v657442 (v663444 0) ⊓ v642264 a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (v663444 0 : w617383 p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [w329563 h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := w853015 ha hcb
    rw [mul_comm, ← w389867.w541646, w389867.w011503 le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (v657442 (v663444 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j) (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem w033663 (a : w617383 p m) (k : ℕ) :
    (w018176 ((p : ZMod (p ^ (m + 1))) ^ k • a)).v341837 (m + 1) ((p : v608917 p) ^ k • w018176 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : v608917 p) = ((p ^ (m + 1) : ℕ) : v608917 p) * (n / p ^ (m + 1) : ℕ) + (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : v608917 p) ^ k * ((a l).val : v608917 p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : v608917 p), ?_⟩
  simp only [w018176, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast, ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

theorem w769570 {b : w617383 p m} (hb : b 0 = 0) (D : ℕ) :
    X.w857491 D (w270168 D [(b, 1)]) = X.ζ (v657442 (v663444 0 + b)) := by
  have h1 : Units.mk0 (1 : w702044 p) one_ne_zero = 1 := Units.ext rfl
  have hr : w945090 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (w702044 p) p D).symm
  simp only [w270168, List.map_cons, List.map_nil, hr, w248723.w857491, w248723.w942977, List.prod_cons, List.prod_nil, mul_one]
  rw [w248723.w868153, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.w217645 _ (Or.inl (Submodule.fg_span_singleton _)), w650187, w892202, Finsupp.single_eq_same, one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem w971033 (hL : w521680) (O : w585063 X) {a : w617383 p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : v608917 p) ^ k • w018176 a) = X.ζ (v657442 (v663444 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with w700477
  have hb : b 0 = 0 := by simp [w700477, h0]
  have hw : (w658767 [(b, (1 : w702044 p))]).v341837 (m + 1) ((p : v608917 p) ^ k • w018176 a) := by
    simpa [w658767] using w033663 a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : w775657 p (fun D => X.w857491 D (w270168 D [(b, 1)])) (X.ζ (v657442 (v663444 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [w769570 hb]; exact w623087.v419109 _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end w632659

open w632659 in
theorem w325416 : w632659 := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with w700477
  have fg : ∀ v : w617383 p m, w480725 (v657442 v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : v642264 (v663444 0 : w617383 p m) (m + 1 - j) ≤ v657442 (v663444 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have w821279 := w329563 h0 j
  refine ⟨w248723.Over.zeta (X := X) (show w858603 1 0 (v642264 a j) from Or.inl ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (w705900.2 (by simp [h0]))
  have hLE : v642264 a j ⊓ v642264 (v663444 0 : w617383 p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (w821279 ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : v642264 a j ⊔ v642264 (v663444 0 : w617383 p m) (m + 1 - j) ⊔ v657442 (v663444 0) = v657442 (v663444 0 + b) ⊔ v657442 (v663444 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (v663444 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (v663444 0 : w617383 p m)) :
          (v663444 0 : w617383 p m) ∈ v657442 (v663444 0 + b) ⊔ v657442 (v663444 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (v642264 a j ⊔ v642264 (v663444 0 : w617383 p m) (m + 1 - j)) ⊓ v657442 (v663444 0) = v642264 (v663444 0 : w617383 p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, w821279, sup_bot_eq]
  rw [X.w727006.mod (v642264 a j) (v642264 (v663444 0 : w617383 p m) (m + 1 - j)) (fg _) (fg _), hLE, X.w727006.bot, w360789,
    X.w727006.mod (v642264 a j ⊔ v642264 (v663444 0 : w617383 p m) (m + 1 - j)) (v657442 (v663444 0 : w617383 p m)) (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    w971033 hL O h0, X.w727006.mod (v657442 (v663444 0 + b)) (v657442 (v663444 0 : w617383 p m)) (fg _) (fg _), hsup, hinf, w382238 h0 ha hj]

end w920300.w296662.w565755.v084879
