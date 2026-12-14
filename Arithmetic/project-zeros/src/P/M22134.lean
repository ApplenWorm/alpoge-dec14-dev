module
public import P.M61814
public import P.M01060

@[expose] public section

namespace w357961.v810778.w617791
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma w016061 {p : Prop} : (v777704 p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [v777704, h]
lemma w853954 {p : Prop} : (v777704 p : F) = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [v777704, h]

def v657578 (t : w599270) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => v777704 (t = some c)) fun r => v777704 (∃ j, e j = r)

lemma w042307 {t t' : w599270} {e : J → R} : w933563 (v657578 t e) t' ↔ t = t' := by
  simp only [w933563, v657578, Sum.elim_inl]
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have h1 := h false
  have h2 := h true
  rcases t with _ | _ | _ <;> rcases t' with _ | _ | _ <;> simp_all [v777704]
lemma w812218 {J' : Type} {t t' : w599270} {e : J → R} {e' : J' → R} (h : v657578 t e = v657578 t' e') : t = t' := by
  exact (w042307.1 (h ▸ (w042307.2 rfl : w933563 (v657578 t e) t))).symm
lemma w628751 (e : J → R) : w573381 (v657578 none e) = 0 := by
  simp [w573381, wt, v657578, v777704]
lemma w768856 (b : Bool) (e : J → R) : w573381 (v657578 (some b) e) = 1 := by
  simp only [w573381, wt, v657578, Sum.elim_inl, w016061, Option.some.injEq]
  exact Finset.card_eq_one.2 ⟨b, by ext; simp [eq_comm]⟩
lemma w305756 [Fintype R] [Fintype J] (t : w599270) {e : J → R} (he : e.Injective) :
    wt (v657578 t e) = w573381 (v657578 t e) + card J := by
  simp only [wt, w573381, Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  simp only [v657578, Sum.elim_inr, w016061, ← Finset.card_filter]
  rw [← Finset.card_univ (α := J), ← Finset.card_image_of_injective _ he]
  congr 1; ext r; simp

def w550917 (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma w753171 [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, w843220 (a · k))
    (hθ : ∀ k, w843220 (θ · k)) : w892023 D i ((2 + card R) * w) fun z => v777704 (w550917 (a z) (θ z)) := by
  unfold w550917
  exact w892023.v017853 (w550935 (w624417 fun q => w722664 (ha q.1) (hθ q) (ha q.1) fun u v _ => u = 0 ∨ q.1.isLeft → v = 0)
    (by simp [Fintype.card_sum, Fintype.card_prod]))

def w381627 (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma w656708 [Fintype R] [Fintype J] (t : w599270) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → w654877) :
    ∑ θ, v777704 (w550917 (v657578 t e) θ) * H (w381627 e θ) = ∑ z, H z := by
  rw [← w605539 (0 : F) (Prod.map (Sum.inr ∘ e) id : J × Fin w → (Bool ⊕ R) × Fin w)
    (by
      rintro ⟨a, k⟩ ⟨a', k'⟩ h
      simp only [Prod.map, Function.comp, id, Prod.mk.injEq, Sum.inr.injEq] at h
      rw [he h.1, h.2]) H]
  refine Finset.sum_congr rfl fun θ _ => congrArg (· * H (w381627 e θ)) (w279204 (forall_congr' fun ⟨q, k⟩ => ?_))
  refine imp_congr_left ?_
  rcases q with c | r <;> simp [v657578, w853954]

def v918387 [Fintype M] (w142773 : M → K → F) (a : K → F) (B : M → w654877) : w654877 := ∑ m, v777704 (a = w142773 m) * B m

section
variable [Fintype M] {w142773 : M → K → F} {a : K → F} {B : M → w654877}
lemma w139670 (h : w142773.Injective) (m : M) : v918387 w142773 (w142773 m) B = B m := by
  simp only [v918387, h.eq_iff, w963056]
lemma w493101 (h : v918387 w142773 a B ≠ 0) : ∃ m, a = w142773 m := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, w703454 (left_ne_zero_of_mul hm)⟩
lemma w877298 [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → w654877} (ha : ∀ k, w843220 (a · k))
    (h : ∀ m, w892023 D i s (B · m)) :
    w892023 D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => v918387 w142773 (a z) (B z) := by
  refine w892023.v678372 fun m => w892023.mul (s := card K) ?_ (h m)
  refine w892023.v017853 (p := fun z => a z = w142773 m) (w987486 (w550935 (w624417 fun k =>
    w722664 (ha k) (ha k) (ha k) fun u _ _ => u = w142773 m k) (by simp)) fun z => w279204 funext_iff)
lemma w972998 [Fintype K] (h : w142773.Injective) {f : (K → F) → w654877} (hf : ∀ a, f a ≠ 0 → ∃ m, a = w142773 m) :
    ∑ a, f a = ∑ m, f (w142773 m) := by
  refine (Fintype.sum_of_injective w142773 h _ f (fun a ha => ?_) fun _ => rfl).symm
  by_contra w713276
  obtain ⟨m, rfl⟩ := hf a w713276
  exact ha ⟨m, rfl⟩
end

lemma w023484 {n : ℕ} (t : w599270) (f : Fin n → w654877) (g : Bool → w654877) :
    ∑ c, v777704 (none = t) * f c + ∑ b, v777704 (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma w839760 [Fintype A] {T : (A → F) → (Λ → F) → w654877} (h : ∀ u, v468098 sd b (T u)) :
    v468098 sd (b + card A) fun x => ∑ u, T u x := by
  exact v468098.w982453 (by simp) h
lemma w671581 (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → w654877) :
    v468098 sd 0 fun x => T fun a => x (r a) := by
  exact v468098.v807956 p fun x y hxy => congrArg T (funext fun a => hxy _ (hr a))
lemma w803855 {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → w654877) : v468098 sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) := by
  exact v468098.v807956 p fun x y hxy => congrArg₂ T (funext fun a => hxy _ (hr a)) (funext fun a => hxy _ (hr' a))
lemma w524225 {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (w240091 : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → w654877) :
    v468098 sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) := by
  refine v468098.v807956 p fun x y hxy => ?_
  have e : ∀ {B : Type} (q : B → Λ), (∀ a, sd (q a) = p) → (fun a => x (q a)) = fun a => y (q a) :=
    fun q hq => funext fun a => hxy _ (hq a)
  rw [e r hr, e r' hr', e r'' w240091]
lemma w038252 [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → w654877}
    (h : ∀ u, v468098 sd 0 (T u)) : v468098 sd (card A) fun x => T (fun a => x (r a)) x := by
  refine ((w839760 fun u => (w671581 r p hr fun v => v777704 (u = v)).mul (h u)).mono (by simp)).congr fun x => ?_
  exact (w967944 _ fun u => T u x).symm
end

end
end w357961.v810778.w617791
