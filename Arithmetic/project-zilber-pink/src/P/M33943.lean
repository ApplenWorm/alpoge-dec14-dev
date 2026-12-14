module
public import P.M37276
import P.M29110

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (N : Finset (OnePoint (ZMod p)))

private theorem w709597 (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) (u : M.F) :
    ∑ v ∈ N, w530770 (z v) u ≤ w530770 (v812354 p N z s) u := by
  have h := w269580 p (N.map (v343061 (K := w702044 p) p)) (fun v => z (Function.invFun (v343061 (K := w702044 p) p) v))
    (v343061 (K := w702044 p) p s) u
  rw [Finset.sum_map] at h
  simpa only [w714229.w737623, v812354] using h

private theorem w591544 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {𝒦 : Set X} (w209780 : w062227 𝒦)
    {x : X} (hx : x ∈ 𝒦) : ∀ l : List X, (∀ y ∈ l, y ∈ 𝒦) →
      l.foldr (· ⊞₂ ·) 0 ∈ 𝒦 ∧ w530770 x (l.foldr (· ⊞₂ ·) 0) = (l.map (w530770 x)).sum
  | [], _ => ⟨w209780.zero, by simp⟩
  | y :: l, hl => by
    have hy : y ∈ 𝒦 := hl y (by simp)
    obtain ⟨hm, he⟩ := w591544 w209780 hx l fun w hw => hl w (by simp [hw])
    refine ⟨w209780.box y hy _ hm, ?_⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [w209780.add y hy _ hm x hx, he]

private theorem w663543 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (z : X) :
    ∀ l : List X, (l.map (w530770 z)).sum ≤ w530770 z (l.foldr (· ⊞₂ ·) 0)
  | [] => by simp
  | y :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (add_le_add (le_refl _) (w663543 z l)).trans (w828581 z y _)

theorem w336367 (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    (w784561 N z).v892529 (v343061 (K := w702044 p) p s) = v812354 p N z s := by
  rw [w784561, w865830]
  rfl

theorem w739140 (z : OnePoint (ZMod p) → M.F) :
    w628217.w421156 (N.map (v343061 (K := w702044 p) p)) (fun v => z (Function.invFun (v343061 (K := w702044 p) p) v)) (w784561 N z) :=
  w518792 p _ _

theorem w618355 (z : OnePoint (ZMod p) → M.F) (u : M.F) :
    ∑ w ∈ N, w530770 (z w) u ≤ w530770 (w628217.w220534 _ u) (w784561 N z) := by
  have H := (w739140 N z).le (w628217.w220534 _ u) (by simp [w628217.w106031, w628217.w060490])
  rw [w628217.w915378, Finset.sum_map] at H
  simpa only [w714229.w737623] using H

theorem w502333 (z r : OnePoint (ZMod p) → M.F) :
    w225675 (w784561 N z) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, w530770 (z w) (r v) ≤
      w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => z (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂
        r (Function.invFun (v343061 (K := w702044 p) p) v)) (w784561 N z) := by
  have e := (w739140 N z).eq
  unfold w628217.w943908 at e ⊢
  rw [Finset.sum_map] at e ⊢
  simp only [w714229.w737623] at e ⊢
  have key : ∀ v ∈ N, w628217.v748064 (v343061 (K := w702044 p) p v) (z v) (w784561 N z) + ∑ w ∈ N, w530770 (z w) (r v) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (z v ⊞₂ r v) (w784561 N z) := fun v _ =>
    (add_le_add (le_refl _) (w618355 N z (r v))).trans (w628217.w935685 _ _ _ _)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib] at hs
  linarith

theorem w227803 (z r : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N z s) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, w530770 (z w) (r v) ≤ w530770 (v812354 p N z s) (v812354 p N (fun v => z v ⊞₂ r v) s) := by
  have h1 := w502333 N z r
  have h2 : w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => z (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂
      r (Function.invFun (v343061 (K := w702044 p) p) v)) (w784561 N z) ≤ w530770 (w784561 N z) (w784561 N fun v => z v ⊞₂ r v) :=
    (w739140 N fun v => z v ⊞₂ r v).le (w784561 N z) (w739140 N z).fin
  have h3 := w628217.w024730 (w784561 N z) (w784561 N fun v => z v ⊞₂ r v) (v343061 (K := w702044 p) p s)
  rw [w336367, w336367] at h3
  have h4 : w225675 (v812354 p N z s) = w225675 (w784561 N z) := by rw [← w336367 N z s, w628217.w528274]
  rw [h4]
  linarith

theorem w847116 (z z' : OnePoint (ZMod p) → M.F) :
    ∑ v ∈ N, ∑ w ∈ N, w530770 (z v) (z' w) ≤ w530770 (w784561 N z) (w784561 N z') := by
  haveI : Infinite (OnePoint (w702044 p)) :=
    Infinite.of_injective (fun x : w702044 p => (x : OnePoint (w702044 p))) OnePoint.coe_injective
  have w167635 : ∀ s : OnePoint (w702044 p), ∑ v ∈ N, ∑ w ∈ N, w530770 (z v) (z' w) ≤
      w530770 ((w784561 N z).v892529 s) ((w784561 N z').v892529 s) := by
    intro s
    simp only [w784561, w865830]
    refine le_trans ?_ (w269580 p _ _ s _)
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [w714229.w737623]
    have h := w269580 p (N.map (v343061 (K := w702044 p) p)) (fun v => z' (Function.invFun (v343061 (K := w702044 p) p) v)) s (z v)
    rw [Finset.sum_map] at h
    simp only [w714229.w737623] at h
    rw [Finset.sum_congr rfl fun w _ => w044525 (z v) (z' w), w044525 (z v)]
    exact h
  exact ge_of_tendsto (w628217.w784594 _ _) (Filter.Eventually.of_forall w167635)

private theorem w682366 (s : OnePoint (w702044 p)) : (0 : w250134 p M).v892529 s = 0 := by
  simpa using w628217.w407761 (0 : w250134 p M) s 0

private theorem w844031 {ι : Type} (t : Finset ι) (ξ : ι → w250134 p M) (s : OnePoint (w702044 p)) {𝒦 : Set M.F}
    (w209780 : w062227 𝒦) (hK : ∀ i ∈ t, (ξ i).v892529 s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → w530770 ((ξ i).v892529 s) ((ξ j).v892529 s) ≤ w530770 (ξ i) (ξ j)) :
    ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ t) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).v892529 s = (l.map fun i => (ξ i).v892529 s).foldr (· ⊞₂ ·) 0
  | [], _, _ => by simpa using w682366 s
  | a :: l, hnd, hl => by
    have ha : a ∈ t := hl a (by simp)
    have hl' : ∀ i ∈ l, i ∈ t := fun i hi => hl i (by simp [hi])
    have ih := w844031 t ξ s w209780 hK h l (List.nodup_cons.1 hnd).2 hl'
    have hna : a ∉ l := (List.nodup_cons.1 hnd).1
    simp only [List.map_cons, List.foldr_cons]
    rw [w628217.w649441 _ _ _ ?_, ih]
    rw [ih]
    have hmem : ∀ y ∈ l.map (fun i => (ξ i).v892529 s), y ∈ 𝒦 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hK i (hl' i hi)
    rw [(w591544 w209780 (hK a ha) _ hmem).2, List.map_map]
    refine le_trans ?_ (w663543 (ξ a) (l.map ξ))
    rw [List.map_map]
    refine List.sum_le_sum fun i hi => ?_
    exact h a ha i (hl' i hi) fun e => hna (by rw [e]; exact hi)

theorem w252297 {ι : Type} (t : Finset ι) (ξ : ι → w250134 p M) (s : OnePoint (w702044 p))
    (w947021 : ∃ 𝒦 : Set M.F, w062227 𝒦 ∧ ∀ i ∈ t, (ξ i).v892529 s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → w530770 ((ξ i).v892529 s) ((ξ j).v892529 s) ≤ w530770 (ξ i) (ξ j)) :
    (w381257 t ξ).v892529 s = w381257 t fun i => (ξ i).v892529 s := by
  obtain ⟨𝒦, w209780, hK⟩ := w947021
  exact w844031 t ξ s w209780 hK h t.toList t.nodup_toList fun i hi => Finset.mem_toList.1 hi

private theorem w397145 {ι : Type} (ξ : ι → w250134 p M) (N' : Finset (OnePoint (w702044 p))) (z : OnePoint (w702044 p) → M.F) :
    ∀ l : List ι, (∀ i ∈ l, (ξ i).w106031) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).w106031 ∧
        (l.map fun i => w628217.w943908 N' z (ξ i)).sum ≤ w628217.w943908 N' z ((l.map ξ).foldr (· ⊞₂ ·) 0)
  | [], _ => by
    have h0 : (w628217.w220534 (w143928.v254319 (w702044 p) p) (0 : M.F)).w106031 := by simp [w628217.w106031, w628217.w060490]
    have hf : (0 : w250134 p M).w106031 := by simpa using w628217.w106031.smul h0 0
    refine ⟨hf, ?_⟩
    have hd := w628217.w443476 N' z 0 (0 : w250134 p M)
    simp only [w903466.v720974, NNReal.coe_zero, zero_mul] at hd
    simp only [List.map_nil, List.foldr_nil, List.sum_nil]
    exact le_of_eq hd.symm
  | a :: l, hl => by
    obtain ⟨hf, hd⟩ := w397145 ξ N' z l fun i hi => hl i (by simp [hi])
    have ha : (ξ a).w106031 := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨w628217.w106031.box ha hf, (add_le_add (le_refl _) hd).trans (w628217.w661804 N' z ha hf)⟩

theorem w828786 {ι : Type} (t : Finset ι) (ξ : ι → w250134 p M) (hfin : ∀ i ∈ t, (ξ i).w106031)
    (N' : Finset (OnePoint (w702044 p))) (z : OnePoint (w702044 p) → M.F) :
    (w381257 t ξ).w106031 ∧ ∑ i ∈ t, w628217.w943908 N' z (ξ i) ≤ w628217.w943908 N' z (w381257 t ξ) := by
  obtain ⟨hf, hd⟩ := w397145 ξ N' z t.toList fun i hi => hfin i (Finset.mem_toList.1 hi)
  refine ⟨hf, ?_⟩
  rw [← Finset.sum_map_toList]
  exact hd

theorem w827568 {z : OnePoint (ZMod p) → M.F} {V : M.F} (s : OnePoint (ZMod p))
    (hV : w530770 V (v812354 p N z s) ≤ ∑ v ∈ N, w530770 V (z v)) :
    v812354 p N (fun v => z v ⊞₂ V) s = v812354 p N z s ⊞₂ (N.card : ℝ≥0) • V := by
  set k : ℝ≥0 := (N.card : ℝ≥0) with hk
  obtain ⟨N', d, V', hd, hbot⟩ := w484135 (p := p) V
  have e1 := hbot N z s hV
  have u1 : w225675 (v812354 p N (fun v => z v ⊞₂ V) s) ≤ w225675 (v812354 p N (fun v => d.w392085 (z v ⊞₂ V)) s) :=
    w957143 p _ _ _ d _
  have w107372 : ∀ v, d.w392085 (z v ⊞₂ V) = d.w392085 (z v) ⊞₂ (1 : ℝ≥0) • d.w392085 V := fun v => by
    simpa using hd.w371982 (z v) 1
  have w780697 : v812354 p N (fun v => d.w392085 (z v ⊞₂ V)) s = v812354 p N (fun v => d.w392085 (z v)) s ⊞₂ k • d.w392085 V := by
    simp only [w107372]
    have hk' := w406516 p (N.map (v343061 (K := w702044 p) p)) (fun v => d.w392085 (z (Function.invFun (v343061 (K := w702044 p) p) v)))
      (v343061 (K := w702044 p) p s) hd.w224517 (fun v _ => hd.w990904 _) (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one] at hk'
    exact hk'
  have w991243 : w225675 (v812354 p N (fun v => d.w392085 (z v)) s ⊞₂ k • d.w392085 V) = w225675 (v812354 p N z s ⊞₂ k • V) := by
    rw [← e1, ← hd.w371982, d.w785356]
  have w974735 : w225675 (v812354 p N (fun v => z v ⊞₂ V) s) ≤ w225675 (v812354 p N z s ⊞₂ k • V) := by
    rw [← w991243, ← w780697]
    exact u1
  have t1 := w227803 N z (fun _ => V) s
  simp only [Finset.sum_const, nsmul_eq_mul] at t1
  have t2 := w709597 N (fun v => z v ⊞₂ V) s V
  have w823203 : ∀ v ∈ N, w530770 V (z v) + w225675 V ^ 2 ≤ w530770 (z v ⊞₂ V) V := fun v _ => by
    rw [w044525 (z v ⊞₂ V), ← w206583 V]
    exact w828581 V (z v) V
  have w748634 := Finset.sum_le_sum w823203
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at w748634
  have hsq : w225675 (v812354 p N z s ⊞₂ k • V) ^ 2 =
      w225675 (v812354 p N z s) ^ 2 + (k : ℝ) ^ 2 * w225675 V ^ 2 + 2 * (k * w530770 V (v812354 p N z s)) := by
    rw [w909958, w889675, w659468, w044525]
    ring
  have hsym : ∑ w ∈ N, w530770 (z w) V = ∑ w ∈ N, w530770 V (z w) := Finset.sum_congr rfl fun w _ => w044525 _ _
  have w532320 : (0 : ℝ) ≤ k := k.2
  refine w966426 w974735 ?_
  rw [hsq, w659468, w044525 (v812354 p N (fun v => z v ⊞₂ V) s) (v812354 p N z s)]
  rw [hsym] at t1
  have : (k : ℝ) = N.card := by simp [hk]
  rw [this] at hsq ⊢ w532320
  nlinarith [mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * N.card),
    mul_le_mul_of_nonneg_left (w748634.trans t2) (by positivity : (0 : ℝ) ≤ N.card)]

variable {W : w630197 p} [W.IsDense]

theorem w620005 {Γ Δ : Type} {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} (hi : Indep Z₁ Z₂) {x : W.M.F} (hx : w521195 x)
    (hx₁ : v050344 Z₁ x) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, v050344 Z₂ (y v)) (s : OnePoint (ZMod p)) :
    v812354 p N (fun v => x ⊞₂ y v) s = (N.card : ℝ≥0) • x ⊞₂ v812354 p N y s := by
  have hfix : v050344 Z₂ (v812354 p N y s) := by
    refine w265864.w448632 (fun v w573381 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
    simpa only [w714229.w737623] using hy w hw
  have h0 : w530770 x (v812354 p N y s) = 0 := w145035 hi hx hx₁ hfix
  have hV : w530770 x (v812354 p N y s) ≤ ∑ v ∈ N, w530770 x (y v) := by
    rw [h0, Finset.sum_eq_zero fun v w573381 => w145035 hi hx hx₁ (hy v w573381)]
  have e := w827568 N s hV
  rw [w661912] at e
  simpa only [w661912 x] using e

end w883580.Cone
