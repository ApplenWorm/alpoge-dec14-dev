module

public import P.M23163

import P.M33589

import P.M18662

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (w901580)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.Eqv
export _root_.w357961.w080701.Eqv (v062926)
end w357961.w534253.w357961.w080701.Eqv
namespace w357961.w534253.w357961.w080701.w521195
export _root_.w357961.w080701.w521195 (smul)
end w357961.w534253.w357961.w080701.w521195
namespace w357961.w534253.w357961.w080701.Le
export _root_.w357961.w080701.Le (smul)
end w357961.w534253.w357961.w080701.Le
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w838467 w667358 v551651 w295944 w831599 w542026)
export _root_.w357961.w080701 (w680648 w304560 up)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w266199 {n : ℕ} {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : w075987 W n (fun α => v957874 (g α) E) = w075987 W n E ∧
      w075987 W n E = w381257 (Finset.range n) fun i => w851296 W fun ω α => v040221 p i (E α ω) :=
  ⟨w933111.w267720 (w210828 E hg) hE, w637279 hE⟩

private theorem w107695 {Γ Δ Θ : Type} {A : w131897 → Γ} {C : w131897 → Δ} {J : w131897 → Θ}
    (hind : Indep A C) (hsplit : w851296 W A ⊞₂ w851296 W C = w851296 W J) {y : W.M.F} (hy : v050344 A y ∨ v050344 C y) :
    w530770 y (w851296 W J) = w530770 y (w851296 W A) + w530770 y (w851296 W C) := by
  rw [← hsplit, ← (w878789 hind).1]
  rcases hy with hy | hy
  · rw [(w075432 hind hy).1, (w075432 hind hy).2, add_zero]
  · rw [(w878789 hind).1, w661912, ← (w878789 hind.symm).1, (w075432 hind.symm hy).1,
      (w075432 hind.symm hy).2, zero_add]

theorem w713188 {n : ℕ} {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) {B : w036615}
    (hB : B.Is fun ω α => E α ω) : ∃ w264715, w560912.w880964 (w075987 W n E) w264715 ∧
        (w521195 (w075987 W n E) ∧ B.w662836 (w075987 W n E)) ∧
      (w521195 w264715 ∧ B.w662836 w264715) ∧ (∀ y, B.w932892 W y → w560912.w746031 (w075987 W n E) w264715 y) ∧
      ∀ i < n, ∀ y, v050344 (fun ω α => w117678 p i (E α ω)) y → w560912.w746031 (w075987 W n E) w264715 y := by
  obtain ⟨D⟩ := w480219 (W := W)
  obtain ⟨𝒦, hK'⟩ := w904035 D hE
  have hK := hK'.flat
  have hKN : ∀ x ∈ 𝒦, w521195 x ∧ v050344 (fun ω α => E α ω) x := fun x hx => ⟨hK'.w252960 x hx, hK'.fix x hx⟩
  have w357375 := w637279 (W := W) hE
  have hind : ∀ k ≤ n, Indep (w035907 k E) (w432545 k E) := fun k hk => w481628 hE hk
  have hsplit : ∀ k ≤ n, w851296 W (w035907 k E) ⊞₂ w851296 W (w432545 k E) = w851296 W fun ω α => E α ω :=
      fun k hk => by
    rw [← w094692 hk, (w878789 (hind k hk)).1]
  have w513829 : (w851296 W fun ω α => E α ω) ∈ 𝒦 := by
    rw [← hsplit 0 (Nat.zero_le _)]; exact hK.box _ (hK'.low (Nat.zero_le _)) _ (hK'.high 0)
  have hlo : ∀ k ∈ Finset.range n, w851296 W (w035907 k E) ∈ 𝒦 := fun k hk => hK'.low
      (Finset.mem_range.1 hk).le
  have hhi : ∀ k ∈ Finset.range n, w851296 W (w432545 k E) ∈ 𝒦 := fun k _ => hK'.high k
  have hx : w075987 W n E ∈ 𝒦 := w357375 ▸ hK.w298875 hlo
  have hxc : (w381257 (Finset.range n) fun k => w851296 W (w432545 k E)) ∈ 𝒦 := hK.w298875 hhi
  have hon : ∀ z ∈ 𝒦, B.w662836 z := fun z hz => v050344.on (hKN z hz).2 (le_of_eq hB.symm)
  have htop : w036615.top W B = w851296 W fun ω α => E α ω := w036615.Is.top hB
  have hsum : w075987 W n E ⊞₂ (w381257 (Finset.range n) fun k => w851296 W (w432545 k E)) = (n : NNReal) •
      w036615.top W B := by
    rw [htop]
    refine hK.ext (hK.box _ hx _ hxc) (hK.smul _ _ w513829) fun z hz => ?_
    rw [hK.add _ hx _ hxc _ hz, w357375, hK.w667358 hz hlo, hK.w667358 hz hhi,
      ← Finset.sum_add_distrib, w659468,
      Finset.sum_congr rfl fun k hk => (hK.add _ (hlo k hk) _ (hhi k hk) _ hz).symm]
    rw [Finset.sum_congr rfl fun k hk => by rw [hsplit k (Finset.mem_range.1 hk).le]]
    simp
  obtain ⟨w339905, hN', w976902, w028350⟩ := w315823 ⟨(hKN _ hxc).1, hon _ hxc⟩ (hon _ hx) hsum
  refine ⟨_, w339905, ⟨(hKN _ hx).1, hon _ hx⟩, ⟨hN', w976902⟩,
    fun y hy => (w838467 w339905 ⟨(hKN _ hx).1, hon _ hx⟩ ⟨hN', w976902⟩ hy).1, fun i hi y hy => ?_⟩
  have w673276 : w704569 (fun ω α => w117678 p i (E α ω)) fun ω α => E α ω := fun ω ω' e => by
    funext α; exact congrArg (w117678 p i) (congrFun e α)
  have w327984 : B.w662836 y := v050344.on hy (by unfold w036615.w901580; rw [← hB]; exact w032979 w673276)
  refine w028350 y w327984 ?_
  have heq : ∀ k ∈ Finset.range n, w530770 y (w036615.top W B) = w530770 y (w851296 W (w035907 k E)) + w530770 y
      (w851296 W (w432545 k E)) :=
    fun k hk => by
      have w999132 := (Finset.mem_range.1 hk).le
      rw [htop]
      refine w107695 (hind k w999132) (hsplit k w999132) ?_
      by_cases hik : k ≤ i
      · exact .inr (v050344.mono hy fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      · refine .inl (v050344.mono hy fun ω ω' e => funext fun α => ?_)
        rw [← w480008 (not_le.1 hik) w999132, show v040221 p k (E α ω) = _ from congrFun e α,
          w480008 (not_le.1 hik) w999132]
  have h1 := w667358 y (Finset.range n) fun k => w851296 W (w035907 k E)
  have h2 := w667358 y (Finset.range n) fun k => w851296 W (w432545 k E)
  rw [w357375]
  calc ((n : NNReal) : ℝ) * w530770 y (w036615.top W B)
      = ∑ k ∈ Finset.range n, (w530770 y (w851296 W (w035907 k E)) + w530770 y (w851296 W (w432545 k E))) := by
        rw [← Finset.sum_congr rfl heq]; simp
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2

theorem w667821 {n : ℕ} {E : σ → w131897 → ZMod (p ^ (n + 1))} (hE : w369767 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0)
        (hγ : ∀ α i, w485894 p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, v050344 (v957874 (g α) E) (x α))
    (h : ∀ α, w623087 (w532075 W (n + 1) (v957874 (g α) E)) (x α) (w901719 D (n + 1) (γ α) (v957874 (g α) E)))
        (hp : 3 ≤ p) :
    w623087 (w075987 W (n + 1) E) (w381257 Finset.univ x) (w381257 Finset.univ fun α =>
      w381257 (Finset.range (n + 1)) fun i => D.w173384 (γ α i) (w020511 i (g α) E)) := by
  have key := w796551 (D := D) hE hg hγ hx h hp
  convert key using 2
  funext α
  rw [w901719]
  exact w660159 fun i hi => by rw [w302150 _ _ (Finset.mem_range.1 hi)]

theorem w827520 {n : ℕ} {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : v050344 (fun ω β => E (i β) ω) x) (hy : v050344 (fun ω β => E (i β) ω) y) :
    w623087 (w075987 W n E) x y ↔ w623087 (w075987 W n (E ∘ i)) x y := by
  show w831518 _ x y = 0 ↔ w831518 _ x y = 0
  rw [w936189 hE i hx hy]

theorem w497352 (h : w478944 p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : w485894 p γ)
    {q y : w583508 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (w770535 : ∀ L, w369767 L → w623087 (w532075 W (j + 1) L) (q L) (v201174 D η l j ϱ γ L))
    (ny : ∀ L, w369767 L → w623087 (w532075 W (j + 1) L) (y L) (v201174 D η l j ϱ 0 L))
        {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))}
    (hE : w369767 (v908891 E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    w225675 (v812354 p C (w501155 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * v489123 η) + ∫ μ, (w047797 C).choose μ (γ μ) ∂w099946 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * v489123 η) + ∫ μ, (w047797 C).choose μ (γ μ) ∂w099946 p ≤
        w225675 (v812354 p C (w501155 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      w623087 (w075987 W (j + 1) ![E₁, E₂]) (v812354 p C (w501155 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • w685730 D η l j E₁ E₂ ⊞₂ w551518 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, w521195 (v812354 p C (w501155 q y E₁ E₂) s ⊞₂ t • w075987 W (j + 1) ![E₁, E₂])) :=
  w992937 hE h hγ hq hy w770535 ny C s

private theorem w469136 {x y : W.M.F} (h : w225675 x ≤ w225675 y)
    (h' : w225675 y ^ 2 ≤ w530770 x y) : x = y := by
  have hx : 0 ≤ w225675 x := dist_nonneg
  have hd : dist x y ^ 2 ≤ 0 := by simp only [w530770] at h'; nlinarith
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])

private theorem w270434 {j : ℕ} {G : w583508 W j} (hG : Eqv G) (t : ℝ≥0) : Eqv fun L => t • G L :=
  fun g L hL => by rw [smul_comm, hG g L hL]

theorem w767388.w790339 (h : w478944 p η l) {j : ℕ} {G : w583508 W j} (hG : w767388 D η l j G)
    {c ϱ : ℝ≥0} (w041845 : c ≤ ϱ)
    {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : v551651 W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', w745764, hI⟩ := w264918 (ZMod (p ^ j)) hE.1
  have hP : w369767 (v908891 E E') := w250976.mpr ⟨hE, w745764, hI.symm⟩
  rw [w295944 (w270434 hG.w228972.eqv ϱ) c hP]
  obtain ⟨-, -, hI⟩ := w250976.mp hP
  have hK := w140289 (X := W.M.F) E
  have hpr := w304560 hK.1 hK.2 (ϱ • G E' ⊞₂ c • w851296 W fun ω => E ω + E' ω)
  cases j with
  | zero =>
    have hz : ∀ {L : w131897 → ZMod (p ^ 0)}, w369767 L → G L = 0 := fun hL => by
      have h := w767388.w803044 h hG hL
      rw [Nat.cast_zero, zero_mul] at h
      exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    have hA : (fun ω => E ω + E' ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ =>
        Subsingleton.elim _ _
    rw [hA, w246748, hz hE, hz w745764, w903466.v171606, w903466.v171606, w360789]
    have h2 := (w304560 hK.1 hK.2 0).2.1
    rw [w468558] at h2
    exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2.symm)
  | succ n =>
  set A : w131897 → ZMod (p ^ (n + 1)) := fun ω => E ω + E' ω with hA
  have w120795 : Indep A E := (Indep.w381272 w745764 hI.symm fun a => Equiv.addLeft a).2
  have w245827 : Indep A E' := (Indep.w381272 hE hI fun a => Equiv.addRight a).2
  have w767853 : w369767 A := (Indep.w381272 hE hI fun a => Equiv.addRight a).1
  have hfix : ∀ {Γ : Type} (Z : w131897 → Γ), _ := fun {Γ} Z => (w140289 (X := W.M.F) Z).1
  have w507444 : ∀ {L : w131897 → ZMod (p ^ (n + 1))}, w369767 L → v050344 L (G L) := fun hL =>
      Eqv.v062926 hG.w228972.eqv hL
  have w495959 : ∀ {L : w131897 → ZMod (p ^ (n + 1))}, w369767 L → w521195 (G L) := fun hL => hG.w228972.w252960 _ hL
  have w786050 : v050344 A (c • w851296 W A) := (hfix A).smul c _ (w866599 w767853.1)
  have hu : v050344 E (c • G E) := (hfix E).smul c _ (w507444 hE)
  set z := ϱ • G E' ⊞₂ c • w851296 W A with hz
  show proj {y | v050344 E y} z = c • G E
  set m := proj {y : W.M.F | v050344 E y} z
  have hnm : w225675 m ^ 2 ≤ w225675 (c • G E) * w225675 m := by
    rw [← hpr.2.1, hz, w661912]; exact w767388.w980146 hP h hG w041845 hpr.1
  have h1 : w225675 m ≤ w225675 (c • G E) := by
    by_contra hlt
    have h0 : 0 ≤ w225675 (c • G E) := dist_nonneg
    nlinarith [mul_lt_mul_of_pos_right (not_le.1 hlt) (h0.trans_lt (not_le.1 hlt))]
  have hX : ϱ • G E' = (ϱ - c) • G E' ⊞₂ c • G E' := by rw [w224828, tsub_add_cancel_of_le w041845]
  have w613879 : w521195 ((ϱ - c) • G E' ⊞₂ c • G E') := by rw [← hX]; exact w521195.smul (w495959 w745764) ϱ
  have w812489 := (w986775 w245827.symm (w521195.smul (w495959 w745764) (ϱ - c)) (w521195.smul (w495959 w745764) c) w613879
    ((hfix E').smul _ _ (w507444 w745764)) ((hfix E').smul _ _ (w507444 w745764)) (hfix A).zero w786050).2.2
  rw [w360789, w661912 0, w360789] at w812489
  have hneg : (fun ω => E ω + -A ω) = fun ω =>
      (((-1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E' ω) := by
    funext ω; simp only [hA, Units.val_neg, Units.val_one]; ring
  have hshift := w548543 (w270434 hG.w228972.eqv c) (Le.smul (w767388.w963061 h hG) c) hE
      w120795.symm fun a => -a
  beta_reduce at hshift
  rw [hneg, hG.unit _ E' w745764] at hshift
  have hzeq : z = (ϱ - c) • G E' ⊞₂ (c • G E ⊞₂ c • w851296 W A) := by rw [hz, hX, ← w812489, hshift]
  have w104612 : w530770 (c • G E) ((ϱ - c) • G E') = 0 := w145035 hI (w521195.smul (w495959 hE) c) hu
      ((hfix E').smul _ _ (w507444 w745764))
  have w036517 : w530770 (c • G E) (c • w851296 W A) = 0 := w145035 w120795.symm (w521195.smul (w495959 hE) c) hu w786050
  have w800715 : w225675 (c • G E) ^ 2 ≤ w530770 (c • G E) z := by
    rw [hzeq]
    have e1 := w828581 (c • G E) ((ϱ - c) • G E') (c • G E ⊞₂ c • w851296 W A)
    have e2 := w828581 (c • G E) (c • G E) (c • w851296 W A)
    have w694113 := w206583 (c • G E)
    linarith
  exact w469136 h1 ((w800715.trans_eq (w044525 _ _)).trans (hpr.2.2.1 _ hu))

theorem w767388.w092074 (h : w478944 p η l) {j : ℕ} {G : w583508 W j} (hG : w767388 D η l j G)
    {c ϱ : ℝ≥0} (w041845 : c ≤ ϱ)
    {E : w131897 → ZMod (p ^ (j + 1))} {E' : w131897 → ZMod (p ^ j)} (hE : w369767 (v908891 E E')) :
    w831599 E (c • w851296 W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • w419586 G E := by
  obtain ⟨w371426, w463963, hI⟩ := w250976.1 hE
  have hS : w369767 (v908891 (w117678 p 0 ∘ E) (w467582 p j ∘ E)) :=
    w371426.comp (w546029 (Equiv.ofBijective _ (w660867 j)))
  obtain ⟨v₀, v₁, w951961⟩ := w250976.1 hS
  have w601501 : w704569 E (v908891 (w117678 p 0 ∘ E) (w467582 p j ∘ E)) := fun _ _ e => (w660867 j).1 e
  have w665339 : w704569 (v908891 (w117678 p 0 ∘ E) (w467582 p j ∘ E)) E := fun _ _ e => by simp [e]
  have iA : Indep (w117678 p 0 ∘ E) (v908891 E' (w467582 p j ∘ E)) :=
    ((hI.symm.mono (fun _ _ e => e) w665339).v084743 w951961).2
  have w571457 : Indep (w467582 p j ∘ E) E' := hI.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hU := (w571457.w381272 v₁ fun a => Equiv.addRight a).1
  change w369767 fun ω => (w467582 p j ∘ E) ω + E' ω at hU
  have lo : w704569 (fun ω => (w467582 p j ∘ E) ω + E' ω) (v908891 E' (w467582 p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have hF : w851296 W (fun ω => E ω + up p j (E' ω)) = w851296 W (w117678 p 0 ∘ E) ⊞₂ w851296 W fun ω => (w467582 p j ∘ E)
      ω + E' ω := by
    rw [← (w878789 (iA.mono (fun _ _ e => e) lo)).1]
    refine w715882 (fun ω ω' e => (w660867 j).1 ?_) fun ω ω' e => ?_
    · simp only [w202074]; exact e
    · have := congrArg (fun a => (w117678 p 0 a, w467582 p j a)) e
      simp only [w202074] at this; exact this
  have w314287 := (w386961 (W := W) v₀.1).smul c
  have w214124 := (w140289 _).1.smul c _ (w866599 (W := W) v₀.1)
  have w840301 := (w140289 _).1.smul c _ ((w866599 (W := W) hU.1).mono lo)
  have w794481 := (w140289 (v908891 E' (w467582 p j ∘ E))).1.smul ϱ _
      ((hG.w228972.eqv.v062926 w463963).mono fun _ _ => congrArg Prod.fst)
  rw [hF, w658576, ← (w408906 iA w314287 w214124 w840301 w794481).2, w542026 w601501 w665339,
    w680648 iA (fun _ _ => congrArg Prod.snd) w314287 w214124 ((w140289 _).1.box _ w840301 _ w794481),
        w661912 _ (ϱ • _),
    ← w295944 (w270434 hG.w228972.eqv ϱ) c (w250976.2 ⟨v₁, w463963, w571457⟩), hG.w790339 h w041845 v₁,
    w419586, w658576]

end w357961.w534253.w357961.w080701
