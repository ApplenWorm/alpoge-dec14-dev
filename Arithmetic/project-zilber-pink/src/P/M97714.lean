module
public import P.M00266

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem w154244 (a : O) : w711097 T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) := by
  have h := w766543.w889283 (T := T) (0 : ℝ) (v675756 ω (a • (1 : Matrix κ κ O)))
  rw [v556251.w033000 v556251.w909028] at h
  exact h

theorem w790737 {P : Nat.Primes} (hT : T.v001542 P) {a b : O} (N : ℕ)
    (h : a - b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    w711097 T ω a (T.o.pow (κ × D)) ≤ w711097 T ω b (T.o.pow (κ × D)) ⊔ T.w857491 N (T.o.pow (κ × D)) := by
  have h2 := w645948.w287448 (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := v675756 ω (a • (1 : Matrix κ κ O))) (t' := v675756 ω (b • (1 : Matrix κ κ O)))
    (fun k i => w767965 ω h k i) (le_refl (T.o.pow (κ × D)))
  rw [w822394] at h2
  exact h2

theorem w172127 {P : Nat.Primes} (hT : T.v001542 P) {a : O} (N : ℕ)
    (h : a ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    w711097 T ω a (T.o.pow (κ × D)) ≤ T.w857491 N (T.o.pow (κ × D)) := by
  refine (w790737 T ω hT (b := 0) N (by rwa [sub_zero])).trans (sup_le ?_ le_rfl)
  rw [w844730]
  exact bot_le

theorem w189686 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.v001542 P)
    (w062432 : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {𝔓 w946848 : Ideal O} [𝔓.IsPrime] [w946848.IsPrime] (hP' : ((P : ℕ) : O) ∈ w946848) (w713276 : w946848 ≠ 𝔓) {ε ε' : ℕ → O}
    (hε : w265047 P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N)
    (hε' : w265047 P ε') (w131525 : ∀ N : ℕ, ε' N - 1 ∈ w946848 ^ N)
    (hε'0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ w946848 → ε' N ∈ 𝔔 ^ N)
    {v u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (w573381 : w581611 T ω ε' v)
    (hu' : w581611 T ω (fun N => 1 - ε N) u') :
    v κ ≤ u' κ := by
  have w728137 : ∀ N : ℕ, ε' N * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N =>
    w062432 N _ fun 𝔔 w814213 w342476 => by
      by_cases h : 𝔔 = 𝔓
      · have w268943 : ((P : ℕ) : O) ∈ 𝔓 := h ▸ w342476
        rw [h]
        exact Ideal.mul_mem_right _ _ (hε'0 N 𝔓 inferInstance w268943 w713276.symm)
      · exact Ideal.mul_mem_left _ _ (hε0 N 𝔔 w814213 w342476 h)
  refine v556251.w733473 (w573381 κ).1 (hu' κ).1 fun N => ?_
  show v κ ≤ u' κ ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D))
  rw [(hu' κ).2 N]
  show v κ ≤ w711097 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D))
  have hv1 : v κ ≤ w711097 T ω (ε' N) (T.o.pow (κ × D)) ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D)) := by
    rw [← (w573381 κ).2 N]
    exact le_sup_left
  refine hv1.trans (sup_le ?_ le_sup_right)
  calc w711097 T ω (ε' N) (T.o.pow (κ × D))
      ≤ w711097 T ω (ε' N) (w711097 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ w711097 T ω (ε N) (T.o.pow (κ × D))) :=
        w266699 T ω _ (w543501 T ω (1 - ε N) (ε N) (sub_add_cancel _ _) _)
    _ = w711097 T ω ((1 - ε N) * ε' N) (T.o.pow (κ × D)) ⊔ w711097 T ω (ε' N * ε N) (T.o.pow (κ × D)) := by
        rw [w744615, w755931, w755931, mul_comm (ε' N) (1 - ε N)]
    _ ≤ w711097 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.w857491 (N : ℝ) (T.o.pow (κ × D)) := by
        refine sup_le_sup ?_ (w172127 T ω hT N (w728137 N))
        rw [← w755931]
        exact w266699 T ω _ (w154244 T ω _)

theorem w637615 {S S' : T.Sub (κ × D)} (hS : w937777 T ω S) (hS' : w937777 T ω S') :
    w937777 T ω (S ⊓ S') := fun a =>
  (v747052.Sub.v101918 _ _ _).trans (inf_le_inf (hS a) (hS' a))

theorem w046892 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.v001542 P)
    (w062432 : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    (s : Finset (Ideal O)) (hs : ∀ 𝔓 ∈ s, 𝔓.IsPrime ∧ ((P : ℕ) : O) ∈ 𝔓) (ε : Ideal O → ℕ → O)
    (hε : ∀ 𝔓 ∈ s, w265047 P (ε 𝔓)) (w316566 : ∀ 𝔓 ∈ s, ∀ N : ℕ, ε 𝔓 N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ 𝔓 ∈ s, ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε 𝔓 N ∈ 𝔔 ^ N)
    (u : Ideal O → ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (hu : ∀ 𝔓 ∈ s, w581611 T ω (ε 𝔓) (u 𝔓))
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (w961691 : w937777 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (w791686 : w937777 T ω S') (w204268 : S' ≤ T.o.pow (κ × D)) :
    ∑ 𝔓 ∈ s, T.rel (S ⊓ u 𝔓 κ) (S' ⊓ u 𝔓 κ) ≤ T.rel S S' := by
  classical
  revert S S' hS w961691 hSo hS' w791686 w204268 hs hε w316566 hε0 hu
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert 𝔓 s w999793 ih =>
    intro hs hε w316566 hε0 hu S S' hS w961691 hSo hS' w791686 w204268
    have w272745 : 𝔓 ∈ insert 𝔓 s := Finset.mem_insert_self _ _
    have ms : ∀ 𝔔 ∈ s, 𝔔 ∈ insert 𝔓 s := fun 𝔔 h => Finset.mem_insert_of_mem h
    haveI : 𝔓.IsPrime := (hs 𝔓 w272745).1
    obtain ⟨u', hu'⟩ := w090957 T ω hT (w119398 (hε 𝔓 w272745))
    have w194724 := w918381 T ω hT (w119398 (hε 𝔓 w272745)) hu' (κ := κ)
    have hle : ∀ 𝔔 ∈ s, u 𝔔 κ ≤ u' κ := by
      intro 𝔔 w814213
      haveI : 𝔔.IsPrime := (hs 𝔔 (ms 𝔔 w814213)).1
      have w713276 : 𝔔 ≠ 𝔓 := fun e => w999793 (e ▸ w814213)
      exact w189686 T ω hT w062432 (hs 𝔔 (ms 𝔔 w814213)).2 w713276 (hε 𝔓 w272745) (w316566 𝔓 w272745) (hε0 𝔓 w272745)
        (hε 𝔔 (ms 𝔔 w814213)) (w316566 𝔔 (ms 𝔔 w814213)) (hε0 𝔔 (ms 𝔔 w814213)) (hu 𝔔 (ms 𝔔 w814213)) hu'
    have hrw : ∀ 𝔔 ∈ s, T.rel (S ⊓ u 𝔔 κ) (S' ⊓ u 𝔔 κ)
        = T.rel ((S ⊓ u' κ) ⊓ u 𝔔 κ) ((S' ⊓ u' κ) ⊓ u 𝔔 κ) := by
      intro 𝔔 w814213
      rw [inf_assoc S, inf_assoc S', inf_eq_right.mpr (hle 𝔔 w814213)]
    have w680186 := ih (fun 𝔔 h => hs 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε 𝔔 (ms 𝔔 h))
      (fun 𝔔 h => w316566 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε0 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hu 𝔔 (ms 𝔔 h))
      (S ⊓ u' κ) (S' ⊓ u' κ) ((T.C _).inf_mem hS (hu' κ).1) (w637615 T ω w961691 w194724.2)
      (inf_le_left.trans hSo) ((T.C _).inf_mem hS' (hu' κ).1) (w637615 T ω w791686 w194724.2)
      (inf_le_left.trans w204268)
    rw [Finset.sum_insert w999793, Finset.sum_congr rfl hrw,
      w044494 T ω hT (hε 𝔓 w272745) (hu 𝔓 w272745) hu' S S' hS w961691 hSo hS' w791686 w204268]
    exact add_le_add le_rfl w680186

end w883580.Field
