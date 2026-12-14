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

lemma w016061 {p : Prop} : (v777704 p : F) = 1 ↔ p := by by_cases q : p <;> simp [q]
lemma w853954 {p : Prop} : (v777704 p : F) = 0 ↔ ¬ p := by by_cases q : p <;> simp [q]

def v657578 (t : w599270) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => v777704 (t = some c)) fun r => v777704 (∃ j, e j = r)

lemma w042307 {t t' : w599270} {e : J → R} : w933563 (v657578 t e) t' ↔ t = t' := by
  refine ⟨fun h => ?_, fun h c => h ▸ rfl⟩
  have k : ∀ c, t = some c ↔ t' = some c := fun c => by
    rw [← w016061 (p := t = some c), ← w016061 (p := t' = some c), ← h c]; rfl
  rcases t with _ | c
  · rcases t' with _ | c
    exacts [rfl, (k c).2 rfl]
  · exact ((k c).1 rfl).symm
lemma w812218 {J' : Type} {t t' : w599270} {e : J → R} {e' : J' → R} (h : v657578 t e = v657578 t' e') : t = t' :=
  (w042307 (e := e)).1 (by rw [h]; exact w042307.2 rfl)
lemma w628751 (e : J → R) : w573381 (v657578 none e) = 0 := by simp [w573381, wt, v657578]
lemma w768856 (b : Bool) (e : J → R) : w573381 (v657578 (some b) e) = 1 := by
  simp [w573381, wt, v657578, w016061, filter_eq]
lemma w305756 [Fintype R] [Fintype J] (t : w599270) {e : J → R} (he : e.Injective) :
    wt (v657578 t e) = w573381 (v657578 t e) + card J := by
  have : #{r | ∃ j, e j = r} = card J := by
    rw [← card_univ, ← card_image_of_injective univ he]; congr 1; ext; simp
  rw [w573381, wt, wt, ← this, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  simp only [v657578, Sum.elim_inr, w016061]

def w550917 (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma w753171 [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, w843220 (a · k))
    (hθ : ∀ k, w843220 (θ · k)) : w892023 D i ((2 + card R) * w) fun z => v777704 (w550917 (a z) (θ z)) :=
  .v017853 ((w624417 fun q => w722664 (ha q.1) (hθ q) (hθ q) fun a b _ => a = 0 ∨ q.1.isLeft → b = 0).mono (by simp)
    fun _ => rfl)

def w381627 (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma w656708 [Fintype R] [Fintype J] (t : w599270) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → w654877) :
    ∑ θ, v777704 (w550917 (v657578 t e) θ) * H (w381627 e θ) = ∑ z, H z := by
  rw [← w605539 0 (fun q : J × Fin w => ((.inr (e q.1), q.2) : (Bool ⊕ R) × Fin w))
    fun q q' h => Prod.ext (he (by simpa using congrArg Prod.fst h)) (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun θ _ => congrArg (· * _) (w279204 (forall_congr' ?_))
  rintro ⟨c | r, k⟩ <;> simp [v657578, w853954]

def v918387 [Fintype M] (w142773 : M → K → F) (a : K → F) (B : M → w654877) : w654877 := ∑ m, v777704 (a = w142773 m) * B m

section
variable [Fintype M] {w142773 : M → K → F} {a : K → F} {B : M → w654877}
lemma w139670 (h : w142773.Injective) (m : M) : v918387 w142773 (w142773 m) B = B m := by
  simp only [v918387, h.eq_iff, w963056]
lemma w493101 (h : v918387 w142773 a B ≠ 0) : ∃ m, a = w142773 m :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ k => w703454 (left_ne_zero_of_mul k.2)
lemma w877298 [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → w654877} (ha : ∀ k, w843220 (a · k))
    (h : ∀ m, w892023 D i s (B · m)) :
    w892023 D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => v918387 w142773 (a z) (B z) :=
  .v678372 fun m => (w892023.v017853 ((w624417 fun k => w722664 (ha k) (ha k) (ha k) fun u _ _ => u = w142773 m k).mono (by simp)
    fun _ => w279204 funext_iff.symm)).mul (h m)
lemma w972998 [Fintype K] (h : w142773.Injective) {f : (K → F) → w654877} (hf : ∀ a, f a ≠ 0 → ∃ m, a = w142773 m) :
    ∑ a, f a = ∑ m, f (w142773 m) :=
  (Fintype.sum_of_injective w142773 h _ _ (fun a ha => by_contra fun k => ha ((hf a k).imp fun _ => Eq.symm))
    fun _ => rfl).symm
end

lemma w023484 {n : ℕ} (t : w599270) (f : Fin n → w654877) (g : Bool → w654877) :
    ∑ c, v777704 (none = t) * f c + ∑ b, v777704 (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma w839760 [Fintype A] {T : (A → F) → (Λ → F) → w654877} (h : ∀ u, v468098 sd b (T u)) :
    v468098 sd (b + card A) fun x => ∑ u, T u x := v468098.w982453 (by simp) h
lemma w671581 (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → w654877) :
    v468098 sd 0 fun x => T fun a => x (r a) := .v807956 p fun _ _ h => congrArg T (funext fun a => h _ (hr a))
lemma w803855 {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → w654877) : v468098 sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) :=
  .v807956 p fun _ _ h => congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a))
lemma w524225 {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (w240091 : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → w654877) :
    v468098 sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) :=
  .v807956 p fun _ _ h => congr (congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a)))
    (funext fun a => h _ (w240091 a))
lemma w038252 [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → w654877}
    (h : ∀ u, v468098 sd 0 (T u)) : v468098 sd (card A) fun x => T (fun a => x (r a)) x :=
  ((w839760 fun u => (w671581 r p hr fun v => v777704 (u = v)).mul (h u)).mono (by simp)).congr fun x =>
    (w967944 _ (T · x)).symm
end

end
end w357961.v810778.w617791
