module
public import Q.M49307
public import Q.M15940
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Q.M01956

@[expose] public section

namespace w552359
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X] [Fintype Y]
  {φ : w662671 K V → ℝ}

lemma w467740.w435533 (h : w467740 φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (w482155 F) ≤ 2 ^ a)
    (hb : φ (w482155 G) ≤ 2 ^ b) : φ (w482155 fun x => F x * G x) ≤ 2 ^ (a + b) := by
  refine (h.v121055 (T := w595371 F G) (fun _ s => (s, s)) fun _ => rfl).trans ?_
  rw [h.mul', Real.rpow_add two_pos]; exact mul_le_mul ha hb (h.v479103 _) (by positivity)
lemma w467740.w332089 (h : w467740 φ) {r : ℝ} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) (u v : V) (f g : X → Y) :
    φ (w482155 fun x => v777704 (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa only [w963056] using h.v301926 hr u v (fun s i => v777704 (f s = i)) fun s i => v777704 (i = g s)

open Classical in
lemma w867326 (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v => if S u ↔ S v then 0 else 1) (n : ℕ) :
    ∀ g : V → V → ℝ, #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) → (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u + g v v - 2 * g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn w586492 w648733 gt
  rcases ({p : V × V | g p.1 p.2 ≠ 0} : Finset _).eq_empty_or_nonempty with e | e
  · have : ∀ u v, g u v = 0 := fun u v => by simpa using filter_eq_empty_iff.1 e (mem_univ (u, v))
    simp only [this, mul_zero, add_zero, sub_zero]; exact (map_zero L).ge
  obtain ⟨⟨a, b⟩, h1, h2⟩ := exists_min_image _ (fun p : V × V => g p.1 p.2) e
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
  have w010263 : 0 < g a b := (w586492 ..).lt_of_ne' h1
  have tr : ∀ {u v w}, 0 < g u v → 0 < g v w → 0 < g u w := fun p q => (lt_min p q).trans_le (gt ..)
  have ge : ∀ {u v}, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun p q =>
    h2 _ _ (tr (w648733 .. ▸ p) q).ne'
  have := ih _ ?_ (fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => by split_ifs with q; exacts [sub_nonneg.2 (ge q.1 q.2), by simp [w586492]])
    (fun u v => by simp only [w648733 u v, and_comm]) fun u v w => by
      have := gt u v w; have := w586492 u v; have := w586492 v w; have := w586492 u w
      have := @tr a u v; have := @ge u w
      by_cases 0 < g a u <;> by_cases 0 < g a v <;> by_cases 0 < g a w <;> simp [*] <;> grind
  · refine (add_nonneg this (mul_nonneg w010263.le (hL fun u => 0 < g a u))).trans_eq ?_
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1; ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; grind
  · rw [← hn]
    refine card_lt_card ⟨fun p => ?_, fun q => ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine fun q e => q ?_
      rw [e, if_neg fun q => (w010263.trans_le (ge q.1 q.2)).ne' e, sub_zero]
    · simpa [w010263, tr w010263 (w648733 .. ▸ w010263)] using q (x := (a, b)) (by simpa using h1)

noncomputable def ν' (T : (V → Y) → K) (U : w662671 K V) : ℝ :=
  (sInf {J | w557501 (fun S => v949032 S T) J U.f} : ℕ)
lemma w441147 {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : w662671 K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ w557501 (fun S => v949032 S T) J U.f := by
  classical
  refine ⟨_, rfl, Nat.sInf_mem (s := {J | w557501 (fun S => v949032 S T) J U.f})
    ⟨_, w557501.v376620 (P := fun S => v949032 S T) (fun y x => if x = y then U.f y else 0) (fun y => ?_) rfl
      (by ext x; simp)⟩⟩
  convert w993582 U.f y T t ht
lemma w269053 {T : (V → Y) → K} {J} {U : w662671 K V} (h : w557501 (fun S => v949032 S T) J U.f) :
    ν' T U ≤ J := Nat.cast_le.2 (Nat.sInf_le h)
lemma w234898 {T : (V → Y) → K} {t} (ht : T t ≠ 0) : v100803 (ν' T) where
  mono S U := by
    rintro ⟨A, hA⟩
    obtain ⟨J, e, t, h, hT⟩ := w441147 ht U
    rw [e]
    refine w269053 ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v)) * t i y,
      fun i => v949032.trans ⟨A, fun _ => rfl⟩ (h i), funext fun x => ?_⟩
    simp only [hA, hT, Finset.sum_apply, mul_sum]; exact sum_comm
  add X _ F G := by
    obtain ⟨J, e, h⟩ := w441147 ht (w482155 F); obtain ⟨J', e', h'⟩ := w441147 ht (w482155 G)
    rw [e, e', ← Nat.cast_add]; exact w269053 (h.add h')
  zero X _ := le_antisymm (by simpa using w269053 (J := 0) ⟨default, fun i => i.elim0, by simp⟩)
    (Nat.cast_nonneg _)

theorem v757872 (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, w467740 φ → φ (w482155 S) ≤ φ (w482155 T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ w557501 (fun R => v949032 R (w857491 m T)) J (w857491 m S) := by
  by_contra h
  have ne : ∀ m, w857491 m T (fun v _ => t v) ≠ 0 := fun m => by simp [w857491, ht]
  let p : ℕ → w662671 K V → ℝ := fun m => ((2:ℝ) ^ m)⁻¹ • fun W => ν' (w857491 m T) (w482155 (w857491 m S) * W)
  have hp : ∀ m, p m ∈ {ψ | v100803 ψ} := fun m =>
    w222460.smul _ (w222460.tr _ (w234898 (ne m)) _) _ (by positivity)
  have h1 : ∀ m, 1 ≤ p (m + 1) 1 := fun m => by
    obtain ⟨J, e, hW⟩ := w441147 (ne (m + 1)) (w482155 (w857491 (m + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul]
    rw [w222460.one _ (w234898 (ne _)), e, le_inv_mul_iff₀ (by positivity), mul_one]
    exact le_of_not_ge fun hc => h ⟨m + 1, J, by omega, by exact_mod_cast hc, hW⟩
  have step : ∀ m (W : w662671 K V), ν' (w857491 (m + 1) T) (w482155 (w857491 (m + 1) S) * (w482155 T * W)) ≤
      ν' (w857491 m T) (w482155 (w857491 m S) * (w482155 S * W)) := fun m W => by
    refine ((w234898 (ne _)).v121055 (S := w595371 _ (w595371 T W.f)) (T := w595371 T (w595371 (w857491 m S) (w595371 S W.f)))
      (fun _ s => (s.2.1, Fin.tail s.1, s.1 0, s.2.2)) fun x => by
        simp only [w595371, w857491, Fin.prod_univ_succ, Fin.tail]; ring).trans ?_
    obtain ⟨J, e, t, ht, hW⟩ := w441147 (ne m) (w482155 (w857491 m S) * (w482155 S * W))
    rw [e]
    refine w269053 ⟨fun i => w595371 T (t i), fun i => ((v949032.v419109 _).mul (ht i)).trans (v949032.sub'
      (fun _ z => Fin.cons z.1 z.2) fun x => by simp [w857491, w595371, Fin.prod_univ_succ]),
      funext fun x => ?_⟩
    have := congrFun hW fun v => (x v).2
    simp only [Finset.sum_apply, w595371, ← mul_sum] at this ⊢
    rw [← this]; rfl
  obtain ⟨f, hf, f1, hR⟩ := w222460.v054060 {r | ∃ W, r = (2, w482155 T * W, 1, w482155 S * W)}
      (fun r => 2 * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [(hp 0).v479103 1]
    refine ⟨_, w222460.v078602 p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have a1 : ∀ m ∈ range N, 2 * p (m + 1) (w482155 T * W) ≤ p m (w482155 S * W) := fun m _ => by
      simp only [p, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show (2:ℝ) * (2 ^ (m + 1))⁻¹ = (2 ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (step m W) (by positivity)
    have a2 := sum_le_sum a1
    have a3 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN; nlinarith
    have w560602 := mul_le_mul_of_nonneg_left a3 ((hp 0).v479103 (w482155 T * W))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [(hp N).v479103 (w482155 S * W)]
  obtain ⟨φ, hφ, G⟩ := v100803.v657442 hf f1 {(2, w482155 T, 1, w482155 S)} (by rintro _ rfl W; exact hR _ ⟨W, rfl⟩)
  have := G _ rfl
  simp only at this
  linarith [H φ hφ, hφ.v207317 T t ht]

omit [Fintype X] in
lemma v949032.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, v949032 (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    v949032 (∑ t, S t) T := by
  choose A hA using h
  refine v949032.trans ⟨fun v x z => A z.1 v x z.2, fun x => ?_⟩ (v949032.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma' fun t (y : V → Z t) => (∏ v, A t v (x v) (y v)) * T fun v => g v ⟨t, y v⟩]
  refine Fintype.sum_of_injective (fun q v => ⟨q.1, q.2 v⟩) ?_ _ _
    (fun z hz => by_contra fun hc => hz ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl : t = t' := congrArg Sigma.fst (congrFun e default)
    exact congrArg _ (funext fun v => by simpa using congrFun e v)
  · have := H z (right_ne_zero_of_mul hc)
    exact ⟨⟨_, fun v => cast (congrArg Z (this v)) (z v).2⟩,
      funext fun v => Sigma.ext (this v).symm (cast_heq ..)⟩

end w552359
