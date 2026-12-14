module

public import P.M88912
public import P.M32113
public import P.M30314
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M17602
public import P.M28661
public import P.M94311
public import P.M44585
public import P.M75375
public import P.M39365

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w102501

section Lattice
variable {L : Type} [w694147 L]

theorem w746228 (e : w033884 L) (t : ℝ≥0) (x : w560912 L) : e • (t • x) = t • (e • x) :=
  w560912.w903514 _ _ _ t x

theorem w612505 (e : w033884 L) : e • (0 : w560912 L) = 0 :=
  w560912.w200962 _ _ _

theorem w806140 (e : w033884 L) {σ : Type} (s : Finset σ) (x : σ → w560912 L) :
    e • w080701.w381257 s x = w080701.w381257 s fun α => e • x α := by
  simp only [w080701.w381257]
  induction s.toList with
  | nil => exact w612505 e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [w033884.w658576, ih]

theorem w079454 {x y : w560912 L} {c : ℝ} (h : w623087 x y c) (t : ℝ≥0) : w623087 (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w560912.v050755, w560912.v050755, w560912.w276333, w560912.w276333, NNReal.coe_zero, zero_mul]
    exact w623087.v419109 _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [w560912.w927538 ht, w560912.w927538 ht, key]
      exact h.1 _
    · rw [w560912.w927538 ht, w560912.w927538 ht, key]
      exact h.2 _

theorem w957559 {σ : Type} (s : Finset σ) {x y : σ → w560912 L} {c : ℝ} (h : ∀ α, w623087 (x α) (y α) c) :
    w623087 (w080701.w381257 s x) (w080701.w381257 s y) (s.card * c) := by
  have lists : ∀ l : List σ, w623087 ((l.map x).foldr (· ⊞₂ ·) 0) ((l.map y).foldr (· ⊞₂ ·) 0) (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using w623087.v419109 (0 : w560912 L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [w080701.w381257, Finset.length_toList] using lists s.toList
end Lattice

section w851305
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]

theorem w184056 (r : A → v608917 p) (n : ℕ) : w102906 r n = ∑ k, if w585325 A k = n then r k else 0 := by
  unfold w102906
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

theorem w735014 (r : A → v608917 p) (k : A) : w102906 r (w585325 A k) = r k := by
  rw [w184056, Finset.sum_eq_single k (fun k' _ hk' => by simp [(w585325 A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp

theorem w900347 (r : A → v608917 p) {n : ℕ} (hn : ∀ k, w585325 A k ≠ n) : w102906 r n = 0 := by
  rw [w184056]
  simp [hn]

theorem w183047 (k : A) : w585325 A k ≠ 0 := by
  simp [w585325]

theorem w452552 [DecidableEq A] {σ : Type} (l : A) (t : (w702044 p)ˣ) (w : Matrix σ A (v608917 p)) (α : σ) :
    w102906 (w419834 l t w α) = (w102906 (w α)).update (w585325 A l)
      (WittVector.teichmuller p (t : w702044 p) * w102906 (w α) (w585325 A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, w585325 A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [w735014, (w585325 A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [w419834]
    · simp [w419834, hk]
  · push Not at hn
    rw [w900347 _ hn, w900347 _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]

theorem w598621 {σ : Type} {w : Matrix σ A (v608917 p)} (hw : w012146 w) (α : σ) :
    (w102906 (w α)).v522967 := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨w585325 A l, by rw [w735014]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

omit [Fintype A] in
theorem w577010 [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (w702044 p)ˣ) {w : Matrix σ A (v608917 p)}
    (hw : w012146 w) : w012146 (w419834 l t w) := by
  let f : (A → w702044 p) →ₗ[w702044 p] (A → w702044 p) :=
    { toFun := fun v k => if k = l then (t : w702044 p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have w568829 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using w568829
    · simpa [f, hk] using w568829
  have w581994 : (fun α k => (w419834 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, w419834, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, w419834, hk]
  unfold w012146
  rw [w581994]
  exact hw.map' f ker
end w851305

end w102501

open w102501 in
theorem w945047 : w102501 := by
  intro w348724 move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l w512847 hg0 hgh w631137 σ _ w a t hw
  set H := v735729 m Z with w736681
  have hH := w348724 p m Z w512847
  let B : Matrix σ A (v608917 p) → R.Ω.F := fun u => w080701.w381257 Finset.univ fun α =>
    w080701.w381257 Finset.univ fun j : Fin (m + 1) => a (α, j) • R.Λ.line (w102906 (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have w961853 : ∀ r : A → v608917 p, w102906 r 0 = 0 := fun r => w900347 r fun k => w183047 k
  have term : ∀ u : Matrix σ A (v608917 p), w012146 u → ∀ α (j : Fin (m + 1)),
      H • w169362 R.hφ (R.Λ.line (w102906 (u α)) ((j : ℕ) + 1)) =
        h • w169362 R.hφ (R.X.a g • R.Λ.line (w102906 (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.w685108 g _ _ (w961853 _) (w598621 hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (w961853 _) (w598621 hu α) (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, w585325 A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, w631137 k]
    · push Not at hk
      exact absurd (w900347 _ hk) hn
  have expand : ∀ u : Matrix σ A (v608917 p), w012146 u →
      w575309 R Z u a = w169362 (R.hφ.comp (W.w610832 h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • w169362 R.hφ (R.X.a g • B u)
    simp only [B, w806140, w746228]
    show w169362 (W.w610832 H) _ = w169362 (W.w610832 h) (w169362 R.hφ _)
    simp only [w080701.w297091, w322504.w919229]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (w806956 : ℕ) (s : (w702044 p)ˣ) (Y : R.Ω.F),
      w287216 ((w054315 R h g (w585325 A l)).tor p w806956 s) • w169362 (R.hφ.comp (W.w610832 h)) (R.X.a g • Y) =
        w169362 (R.hφ.comp (W.w610832 h)) (R.X.a g • (w287216 ((R.X.w110838 (w585325 A l)).tor p w806956 s) • Y)) := by
    intro w806956 s Y
    have w441847 : w054315 R h g (w585325 A l) =
        w816164.map (R.hφ.comp (W.w610832 h)) (R.X.w677758 g (R.X.w110838 (w585325 A l))) := rfl
    rw [w441847, ← w816164.w383202 _ (R.hφ.comp (W.w610832 h)), ← w166058, smul_smul, ← R.X.w434651, mul_smul]
  have line : ∀ i : σ × Fin (m + 1), w775657 p
      (fun w806956 => w287216 ((R.X.w110838 (w585325 A l)).tor p w806956 (w717125 w806956 t)) •
        R.Λ.line (w102906 (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (w102906 (w419834 l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [w452552]
    exact R.Λ.w237290 _ t _ _ (w183047 l) (w961853 _) (w598621 hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set w056814 : ℝ := ∑ i, (a i : ℝ) with w106705
  have w819175 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ w056814 := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card * ((Finset.univ : Finset (Fin (m + 1))).card * (w056814 * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with w806956 hD
  have w105227 : (0 : ℝ) < (p : ℝ) ^ w806956 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ w806956 := div_nonneg w819175 w105227.le
  rw [expand w hw, expand _ (w577010 l t hw), pull]
  refine (w088271 _).2 (w623087.smul _ ?_)
  simp only [B, w806140, w746228]
  have inner : ∀ α, w623087
      (w080701.w381257 Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (w287216 ((R.X.w110838 (w585325 A l)).tor p w806956 (w717125 w806956 t)) • R.Λ.line (w102906 (w α)) ((j : ℕ) + 1)))
      (w080701.w381257 Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (w102906 (w419834 l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (w056814 * (C / (p : ℝ) ^ w806956))) := by
    intro α
    refine w957559 _ fun j => ?_
    refine (w079454 ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) w105227.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (w957559 _ inner).mono (le_of_eq ?_)
  ring

end w920300.w296662.w565755
