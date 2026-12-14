module
public import P.M57117
public import P.M88228

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure w725381 (T : v556251) (ω : Module.Basis D ℤ O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : v556251
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  w471810 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ w937777 T ω S
  w549798 : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  w036267 : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  w926789 : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.w857491 (-φ) (u κ))) atTop (𝓝 0)
  w751805 : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.w857491 r S) = T.w857491 r (J κ S)
  w551462 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = w796711 T ω (tov129527 t) (J κ S)
  w906941 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.v663963 t) = w121190 T ω (tov129527 t) (J κ' S)

namespace w725381
variable {T : v556251} {ω : Module.Basis D ℤ O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ}
  (w977862 : w725381 T ω u f)

open Classical in
def v308409 {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : w977862.T'.Sub κ :=
  if h : ∃ A, w977862.J κ A = S then h.choose else ⊥

theorem v261239 {κ : Type} [Fintype κ] {S : T.Sub (κ × D)} (h : ∃ A, w977862.J κ A = S) : w977862.J κ (w977862.v308409 S) = S := by
  simp only [v308409, h, ↓reduceDIte]
  exact h.choose_spec

theorem w564482 {κ : Type} [Fintype κ] [DecidableEq κ] (A : w977862.T'.Sub κ) : w937777 T ω (w977862.J κ A) :=
  (w977862.w471810 _).1 ⟨A, rfl⟩

theorem w424810 {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : w937777 T ω S)
    (h' : w937777 T ω S') : w937777 T ω (S ⊔ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [w711097, w796711] at h1 h2 ⊢
  rw [v747052.Sub.v732127]
  exact sup_le_sup h1 h2

theorem w877567 {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : w937777 T ω S)
    (h' : w937777 T ω S') : w937777 T ω (S ⊓ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [w711097, w796711] at h1 h2 ⊢
  exact le_inf ((v747052.Sub.v146988 _ inf_le_left).trans h1) ((v747052.Sub.v146988 _ inf_le_right).trans h2)

theorem w013170 {κ : Type} [Fintype κ] (A B : w977862.T'.Sub κ) : w977862.J κ (A ⊔ B) = w977862.J κ A ⊔ w977862.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (w977862.w471810 (w977862.J κ A ⊔ w977862.J κ B)).2 (w424810 (w977862.w564482 A) (w977862.w564482 B))
  have hA : A ≤ W := (w977862.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_left)
  have hB : B ≤ W := (w977862.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_right)
  refine le_antisymm ?_ (sup_le ((w977862.J κ).monotone le_sup_left) ((w977862.J κ).monotone le_sup_right))
  rw [← hW]
  exact (w977862.J κ).monotone (sup_le hA hB)

theorem w654963 {κ : Type} [Fintype κ] (A B : w977862.T'.Sub κ) : w977862.J κ (A ⊓ B) = w977862.J κ A ⊓ w977862.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (w977862.w471810 (w977862.J κ A ⊓ w977862.J κ B)).2 (w877567 (w977862.w564482 A) (w977862.w564482 B))
  have hA : W ≤ A := (w977862.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_left)
  have hB : W ≤ B := (w977862.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_right)
  refine le_antisymm (le_inf ((w977862.J κ).monotone inf_le_left) ((w977862.J κ).monotone inf_le_right)) ?_
  rw [← hW]
  exact (w977862.J κ).monotone (le_inf hA hB)

variable {P : Nat.Primes} {ε : ℕ → O} {Γ : Type} [Group Γ]

theorem w459023 (hT : T.v001542 P) (hε : w265047 P ε) (hu : w581611 T ω ε u) (a : T.w696799 Γ) (g : Γ)
    {κ : Type} [Fintype κ] {S : w977862.T'.Sub κ} (hS : S ∈ w977862.T'.C κ) :
    w977862.J κ (w977862.v308409 (a.app g (w977862.J κ S))) = a.app g (w977862.J κ S) ∧ w977862.v308409 (a.app g (w977862.J κ S)) ∈ w977862.T'.C κ := by
  classical
  obtain ⟨hC, hlim⟩ := (w977862.w926789 S).1 hS
  have hst : w937777 T ω (a.app g (w977862.J κ S)) := fun c => by
    have h1 := w977862.w564482 S c
    simp only [w711097, w796711] at h1 ⊢
    have hm : (w977862.J κ S).map (v675756 ω (c • (1 : Matrix κ κ O))) ∈ T.C (κ × D) := T.w944867 _ _ hC
    rw [← a.map g _ _ hC]
    exact (a.v171196 g hm hC).2 h1
  have w513829 : w977862.J κ (w977862.v308409 (a.app g (w977862.J κ S))) = a.app g (w977862.J κ S) := w977862.v261239 ((w977862.w471810 _).2 hst)
  refine ⟨w513829, (w977862.w926789 _).2 ⟨?_, ?_⟩⟩
  · rw [w513829]
    exact a.mem g _ hC
  · rw [w513829]
    have w498909 : u κ ∈ T.C (κ × D) := (hu κ).1
    have w990265 : (fun φ : ℝ => T.rel (a.app g (w977862.J κ S)) (T.w857491 (-φ) (u κ))) =
        fun φ : ℝ => T.rel (w977862.J κ S) (T.w857491 (-φ) (u κ)) := by
      funext φ
      have h1 : a.app g (T.w857491 (-φ) (u κ)) = T.w857491 (-φ) (u κ) := by
        rw [a.w857491 g (-φ) _ w498909, w357603 T ω hT hε hu a g]
      calc T.rel (a.app g (w977862.J κ S)) (T.w857491 (-φ) (u κ))
          = T.rel (a.app g (w977862.J κ S)) (a.app g (T.w857491 (-φ) (u κ))) := by rw [h1]
        _ = T.rel (w977862.J κ S) (T.w857491 (-φ) (u κ)) := a.rel g _ hC _ (T.w647272 (-φ) _ w498909)
    rw [w990265]
    exact hlim

open Classical in
def w054503 (a : T.w696799 Γ) (g : Γ) {κ : Type} [Fintype κ] (S : w977862.T'.Sub κ) : w977862.T'.Sub κ :=
  if S ∈ w977862.T'.C κ then w977862.v308409 (a.app g (w977862.J κ S)) else S

theorem w571354 (a : T.w696799 Γ) (g : Γ) {κ : Type} [Fintype κ] {S : w977862.T'.Sub κ} (hS : S ∈ w977862.T'.C κ) :
    w977862.w054503 a g S = w977862.v308409 (a.app g (w977862.J κ S)) := by
  unfold w054503
  split_ifs
  rfl

theorem w389709 (a : T.w696799 Γ) (g : Γ) {κ : Type} [Fintype κ] {S : w977862.T'.Sub κ}
    (hS : S ∉ w977862.T'.C κ) : w977862.w054503 a g S = S := by
  unfold w054503
  split_ifs
  rfl

variable (hT : T.v001542 P) (hε : w265047 P ε) (hu : w581611 T ω ε u) (a : T.w696799 Γ)
include hT hε hu

theorem w071524 (g : Γ) {κ : Type} [Fintype κ] {S : w977862.T'.Sub κ} (hS : S ∈ w977862.T'.C κ) :
    w977862.J κ (w977862.w054503 a g S) = a.app g (w977862.J κ S) := by
  rw [w977862.w571354 a g hS]
  exact (w977862.w459023 hT hε hu a g hS).1

theorem w733618 (g : Γ) {κ : Type} [Fintype κ] {S : w977862.T'.Sub κ} (hS : S ∈ w977862.T'.C κ) :
    w977862.w054503 a g S ∈ w977862.T'.C κ := by
  rw [w977862.w571354 a g hS]
  exact (w977862.w459023 hT hε hu a g hS).2

theorem w515180 (g : Γ) {κ : Type} [Fintype κ] {S S' : w977862.T'.Sub κ} (hS : S ∈ w977862.T'.C κ)
    (hS' : S' ∈ w977862.T'.C κ) : w977862.w054503 a g (S ⊔ S') = w977862.w054503 a g S ⊔ w977862.w054503 a g S' := by
  apply (w977862.J κ).injective
  rw [w977862.w071524 hT hε hu a g (Sublattice.sup_mem hS hS'), w977862.w013170, w977862.w013170,
    w977862.w071524 hT hε hu a g hS, w977862.w071524 hT hε hu a g hS']
  exact a.sup g _ ((w977862.w926789 S).1 hS).1 _ ((w977862.w926789 S').1 hS').1

theorem w775306 (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : w977862.T'.Sub ι}
    (hS : S ∈ w977862.T'.C ι) : w977862.w054503 a g (S.map t) = (w977862.w054503 a g S).map t := by
  apply (w977862.J κ).injective
  rw [w977862.w071524 hT hε hu a g (w977862.T'.w944867 t S hS), w977862.w551462, w977862.w551462, w977862.w071524 hT hε hu a g hS]
  simp only [w796711]
  exact a.map g _ _ ((w977862.w926789 S).1 hS).1

theorem w019540 (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : w977862.T'.Sub ι}
    (hS : S ∈ w977862.T'.C ι) {B : w977862.T'.Sub κ} (hB : B ∈ w977862.T'.C κ) :
    w977862.w054503 a g (S ⊓ B.v663963 t) = w977862.w054503 a g S ⊓ (w977862.w054503 a g B).v663963 t := by
  apply (w977862.J ι).injective
  rw [w977862.w071524 hT hε hu a g (w977862.T'.w088030 t S hS B hB), w977862.w654963, w977862.w654963, w977862.w906941, w977862.w906941,
    w977862.w071524 hT hε hu a g hS, w977862.w071524 hT hε hu a g hB]
  simp only [w121190]
  exact a.w088030 g _ _ ((w977862.w926789 S).1 hS).1 _ ((w977862.w926789 B).1 hB).1

theorem w941479 (g : Γ) (r : ℝ) {κ : Type} [Fintype κ] {S : w977862.T'.Sub κ} (hS : S ∈ w977862.T'.C κ) :
    w977862.w054503 a g (w977862.T'.w857491 r S) = w977862.T'.w857491 r (w977862.w054503 a g S) := by
  apply (w977862.J κ).injective
  rw [w977862.w071524 hT hε hu a g (w977862.T'.w647272 r S hS), w977862.w751805 r S hS,
    w977862.w751805 r _ (w977862.w733618 hT hε hu a g hS), w977862.w071524 hT hε hu a g hS]
  exact a.w857491 g r _ ((w977862.w926789 S).1 hS).1

theorem w570611 (g : Γ) {κ : Type} [Fintype κ] {S S' : w977862.T'.Sub κ} (hS : S ∈ w977862.T'.C κ)
    (hS' : S' ∈ w977862.T'.C κ) : w977862.T'.rel (w977862.w054503 a g S) (w977862.w054503 a g S') = w977862.T'.rel S S' := by
  have key : (f : ℝ≥0∞) * w977862.T'.rel (w977862.w054503 a g S) (w977862.w054503 a g S') = (f : ℝ≥0∞) * w977862.T'.rel S S' := by
    rw [← w977862.w549798, ← w977862.w549798, w977862.w071524 hT hε hu a g hS, w977862.w071524 hT hε hu a g hS']
    exact a.rel g _ ((w977862.w926789 S).1 hS).1 _ ((w977862.w926789 S').1 hS').1
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    have hsub : ∀ A B : w977862.T'.Sub κ, A = B := fun A B => by
      apply (w977862.J κ).injective
      apply le_antisymm
      · exact T.strict (by rw [w977862.w549798]; simp)
      · exact T.strict (by rw [w977862.w549798]; simp)
    rw [hsub (w977862.w054503 a g S) S, hsub (w977862.w054503 a g S') S']
  · have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    have htop : (f : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top f
    have := congrArg (fun z => (f : ℝ≥0∞)⁻¹ * z) key
    simpa [← mul_assoc, ENNReal.inv_mul_cancel h0 htop] using this

def v089970 : w977862.T'.w696799 Γ where
  app g := w977862.w054503 a g
  mem := by
    intro g ι _ S hS
    exact w977862.w733618 hT hε hu a g hS
  one := by
    intro ι _ S hS
    apply (w977862.J ι).injective
    rw [w977862.w071524 hT hε hu a 1 hS]
    exact a.one _ ((w977862.w926789 S).1 hS).1
  mul := by
    intro g h ι _ S hS
    apply (w977862.J ι).injective
    rw [w977862.w071524 hT hε hu a (g * h) hS, w977862.w071524 hT hε hu a g (w977862.w733618 hT hε hu a h hS),
      w977862.w071524 hT hε hu a h hS]
    exact a.mul g h _ ((w977862.w926789 S).1 hS).1
  rel := by
    intro g ι _ S hS S' hS'
    exact w977862.w570611 hT hε hu a g hS hS'
  o := by
    intro g ι _
    by_cases h : w977862.T'.o.pow ι ∈ w977862.T'.C ι
    · apply (w977862.J ι).injective
      rw [w977862.w071524 hT hε hu a g h, w977862.w036267]
      classical
      exact w357603 T ω hT hε hu a g
    · exact w977862.w389709 a g h
  sup := by
    intro g ι _ S hS S' hS'
    exact w977862.w515180 hT hε hu a g hS hS'
  map := by
    intro g ι κ _ _ t S hS
    exact w977862.w775306 hT hε hu a g t hS
  w088030 := by
    intro g ι κ _ _ t S hS B hB
    exact w977862.w019540 hT hε hu a g t hS hB
  w530411 := by
    intro g ι κ _ _ S hS B hB
    classical
    have h1 : S.map (Matrix.fromRows (1 : Matrix ι ι ℤ) (0 : Matrix κ ι ℤ)) ∈ w977862.T'.C (ι ⊕ κ) :=
      w977862.T'.w944867 _ S hS
    have h2 : B.map (Matrix.fromRows (0 : Matrix ι κ ℤ) (1 : Matrix κ κ ℤ)) ∈ w977862.T'.C (ι ⊕ κ) :=
      w977862.T'.w944867 _ B hB
    rw [w145762.w416296, w145762.w416296, w977862.w515180 hT hε hu a g h1 h2, w977862.w775306 hT hε hu a g _ hS,
      w977862.w775306 hT hε hu a g _ hB]
  w857491 := by
    intro g r ι _ S hS
    exact w977862.w941479 hT hε hu a g r hS

end w725381

theorem w396696 {T : v556251} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.v001542 P)
    {ε : ℕ → O} (hε : w265047 P ε) {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : w581611 T ω ε u) {f : ℕ} (w977862 : w725381 T ω u f) {Γ : Type} [Group Γ] (a : T.w696799 Γ) :
    ∃ a' : w977862.T'.w696799 Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ w977862.T'.C κ, w977862.J κ (a'.app g S) = a.app g (w977862.J κ S) :=
  ⟨w977862.v089970 hT hε hu a, fun g _ _ _ hS => w977862.w071524 hT hε hu a g hS⟩

end w883580.Field
