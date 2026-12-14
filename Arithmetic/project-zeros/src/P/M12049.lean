module
public import P.M45971

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.v690086.w993584.w984843
open w357961 w357961.w080701 w883580.Field

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type} [Fintype D] [DecidableEq D]

namespace w555665

theorem w073144 {m n : ℕ} (hmn : m = n) {F : w131897 → w778835 D m} {G : w131897 → w778835 D n} (h : HEq F G) (o : w131897) :
    HEq (F o) (G o) := by
  subst hmn
  cases eq_of_heq h
  rfl

theorem w288940 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {m n : ℕ} (hmn : m = n) {x : w778835 D m}
    {y : w778835 D n} (h : HEq x y) : w136914 b x = w136914 b y := by
  subst hmn
  cases eq_of_heq h
  rfl

end w555665

def w393779 {N : κ → ℕ} (w046264 : ∀ α, w131897 → w778835 D (N α)) (α₀ : κ) {M : ℕ} (X : w131897 → w778835 D M) :
    ∀ α, w131897 → w778835 D (Function.update N α₀ M α) := fun α =>
  if h : α = α₀ then cast (by subst h; rw [Function.update_self]) X
  else cast (by rw [Function.update_of_ne h]) (w046264 α)

def v926624 {N : κ → ℕ} (w046264 : ∀ α, w131897 → w778835 D (N α)) (α₀ : κ) : w131897 → ∀ α : {α // α ≠ α₀}, w778835 D (N α) :=
  fun o α => w046264 α o

theorem w076951 (N : κ → ℕ) [∀ α, NeZero (N α)] (α₀ : κ) (M : ℕ) [NeZero M] (α : κ) :
    NeZero (Function.update N α₀ M α) := by
  rcases eq_or_ne α α₀ with rfl | h
  · rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne h]
    infer_instance

theorem w800893 {N : κ → ℕ} (w046264 : ∀ α, w131897 → w778835 D (N α)) (α₀ : κ) {M : ℕ} (X : w131897 → w778835 D M) {α : κ}
    (h : α ≠ α₀) : HEq (w393779 w046264 α₀ X α) (w046264 α) := by
  simp only [w393779, dif_neg h]
  exact cast_heq _ _

theorem w736924 {N : κ → ℕ} (w046264 : ∀ α, w131897 → w778835 D (N α)) (α₀ : κ) {M : ℕ} (X : w131897 → w778835 D M) :
    HEq (w393779 w046264 α₀ X α₀) X := by
  simp only [w393779, dif_pos (rfl : α₀ = α₀)]
  exact cast_heq _ _

theorem w577335 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {N : κ → ℕ} (w046264 : ∀ α, w131897 → w778835 D (N α))
    (α₀ : κ) {M : ℕ} (X : w131897 → w778835 D M) :
    (fun o => w136914 b (w393779 w046264 α₀ X α₀ o)) = fun o => w136914 b (X o) := by
  funext o
  exact w555665.w288940 b (Function.update_self α₀ M N)
    (w555665.w073144 (Function.update_self α₀ M N) (w736924 w046264 α₀ X) o)

theorem w263571 {N : κ → ℕ} [∀ α, NeZero (N α)] {w046264 : ∀ α, w131897 → w778835 D (N α)} (α₀ : κ)
    (h : w369767 fun o α => w046264 α o) : w369767 (v908891 (w046264 α₀) (v926624 w046264 α₀)) :=
  w063112.w523873 h (Equiv.piSplitAt α₀ fun α => w778835 D (N α))

theorem w022944 {N : κ → ℕ} [∀ α, NeZero (N α)] (w046264 : ∀ α, w131897 → w778835 D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : w131897 → w778835 D M} {Γ : Type} [Fintype Γ] {Z : w131897 → Γ} (h : w369767 (v908891 (v908891 X Z) (v926624 w046264 α₀))) :
    haveI := w076951 N α₀ M
    w369767 fun o => ((fun α => w393779 w046264 α₀ X α o), Z o) := by
  haveI := w076951 N α₀ M
  have hM : w778835 D M = w778835 D (Function.update N α₀ M α₀) := by rw [Function.update_self]
  have hO : ∀ α : {α // α ≠ α₀}, w778835 D (N α) = w778835 D (Function.update N α₀ M α) := fun α => by
    rw [Function.update_of_ne α.2]
  let E : (w778835 D M × Γ) × (∀ α : {α // α ≠ α₀}, w778835 D (N α)) ≃
      (∀ α, w778835 D (Function.update N α₀ M α)) × Γ :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.cast hM) (Equiv.piCongrRight fun α => Equiv.cast (hO α))).trans
          (Equiv.piSplitAt α₀ fun α => w778835 D (Function.update N α₀ M α)).symm) (Equiv.refl _))))
  have h' := w063112.w523873 h E
  convert h' using 1
  funext o
  refine Prod.ext ?_ rfl
  funext α
  apply eq_of_heq
  by_cases hα : α = α₀
  · subst hα
    refine (w555665.w073144 (Function.update_self α M N) (w736924 w046264 α X) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_pos (rfl : α = α)]
    exact (cast_heq _ _).symm
  · refine (w555665.w073144 (Function.update_of_ne hα M N) (w800893 w046264 α₀ X hα) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_neg hα, Equiv.piCongrRight_apply]
    exact (cast_heq _ _).symm

theorem w338005 {N : κ → ℕ} [∀ α, NeZero (N α)] (w046264 : ∀ α, w131897 → w778835 D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : w131897 → w778835 D M} (h : w369767 (v908891 X (v926624 w046264 α₀))) :
    haveI := w076951 N α₀ M
    w369767 fun o α => w393779 w046264 α₀ X α o := by
  haveI := w076951 N α₀ M
  have w512847 : w369767 (v908891 (v908891 X fun _ => ()) (v926624 w046264 α₀)) := by
    have := w063112.w523873 h
      ((Equiv.prodCongr (Equiv.prodPUnit (w778835 D M)).symm (Equiv.refl _)))
    exact this
  have := w063112.w523873 (w022944 w046264 α₀ (Z := fun _ => ()) w512847)
    (Equiv.prodPUnit (∀ α, w778835 D (Function.update N α₀ M α)))
  exact this

theorem w571633 {N : κ → ℕ} [∀ α, NeZero (N α)] (w046264 : ∀ α, w131897 → w778835 D (N α)) (α₀ : κ)
    {X : w131897 → w778835 D (N α₀)} (h : w369767 (v908891 X (v926624 w046264 α₀))) :
    w369767 fun o α => Function.update w046264 α₀ X α o := by
  have h' := w063112.w523873 h (Equiv.piSplitAt α₀ fun α => w778835 D (N α)).symm
  convert h' using 1
  funext o α
  by_cases hα : α = α₀
  · subst hα
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hα, v926624, Function.update_of_ne hα]

end w883580.Field.v690086.w993584.w984843
