import P.M42888
import P.M17083
import P.M00885

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w117227
open Matrix MvPolynomial Filter Topology w581521.H
open w810138.F (w340002 v343061)
open w228282 (w978083)
open w228282.w642562 (w958879 w909225)
open Module (finrank)

theorem w372735 : w016588 := fun lim h0 dq w207706 w467199 plus w499190 w420516 S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : w295602 D.n ℝ) (k : w870640) (_ : NumberField k) (R : ℝ), C.w231743 k y ∧ w022940 C k y R ∧
      ¬ C.v489348 k y ((finrank ℚ k + 2) ^ m * (R + 1)) :=
    fun m => by_contra fun n => h ⟨m, fun y k w086941 R a b => by_contra fun c => n ⟨y, k, w086941, R, a, b, c⟩⟩
  choose y k w086941 R hi hr hh using h'
  have w669257 : ∀ m, 0 ≤ R m := fun m => by simpa using hr m ∅ (by simp)
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ w340002 (hyperfilter ℕ) (fun m => v343061 (C.θ 3) c₁ (y m)) w657967).1
  obtain ⟨p, hp, p1, rfl⟩ := w843952 C dq (fun m => (hi m).1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, w160042, lv, p0, bas, w258717⟩ := plus D C p hp c₁ p1
  obtain ⟨x, w079641, hx⟩ := lift C lim w499190 n hp p1 l w160042 lv p0
  obtain ⟨c, hc⟩ := w420516 D C M _ 𝒜 lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : w870640 // NumberField k'}, (∀ j, v066965 C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @w909225 k'.1 k'.2 + finrank ℚ k'.1 ≤ (finrank ℚ (k m) + 2) ^ c * (R m + 1) := hx.mono fun m b =>
    let ⟨k', w145318, u⟩ := hc (y m) (k m) (R m) (hi m) (hr m) (x m) b.1 b.2.2 c₀
    ⟨⟨k', w145318⟩, u⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ w958879 (v343061 (C.θ 3) c₁ (y m)) ∧
      (@w909225 (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / w958879 (v343061 (C.θ 3) c₁ (y m)) ≤ (1 / 2) ^ (m - (c + 1)) := by
    filter_upwards [hk, n, Nat.hyperfilter_le_atTop (eventually_ge_atTop (c + 1))] with m w747348 w583709 w462446
    have := w669257 m
    exact v952775 (w669257 m) (not_le.1 fun b => hh m (v790030 h0 w207706 (hi m) w583709 (by positivity) b)) w462446 w747348.2
  have pos : ∀ m, 0 < max 1 (w958879 (v343061 (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : w228282.w642562.w334845 := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (w958879 (v343061 (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@w539130 _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).comp (tendsto_sub_atTop_nat (c + 1))).mono_left
        Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), v066965 C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : v066965 C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have w694113 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = v343061 (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m w747348 w583709
    exact funext fun i => (congrFun w747348 _).symm.trans ((w593362 C w160042 c₀ (x m) i).trans (congrFun w583709.2.1 i))
  have key := w467199 T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (w214809 w079641 hw) bas ⟨c₁, (w593362 C w160042 c₀ p c₁).trans (div_self p1)⟩ w258717
    (1 / 2) one_half_pos
  · obtain ⟨m, w747348, w583709, w462446⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (w694113.and e2)).exists
    replace w747348 : w958879 (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (w958879 (v343061 (C.θ 3) c₁ (y m))) := w747348
    rw [w583709, max_eq_right w462446.1] at w747348
    linarith [w462446.1]
  refine (w694113.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact w161048 h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

end w581521.Z.w117227
