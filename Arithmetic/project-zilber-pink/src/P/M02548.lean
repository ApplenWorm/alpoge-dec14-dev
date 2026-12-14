module

public import P.M72975
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma v516095 (α : Type) [Fintype α] : ∃ c : Equiv.Perm α,
    ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, hc, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := hc.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

lemma w188748 {Y Z : Type} [Fintype Y] (v : Y → Z) : ∃ σ : Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β : Type) (w : Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z : Z => v516095 {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c _ _).2,
    fun β w hw p q hq => ?_⟩
  have key z (s t : {p // v p = z}) : w s = w t :=
    hc z β (fun s => w s.1) (by rintro ⟨y, rfl⟩; exact hw y) s t
  exact key _ ⟨p, rfl⟩ ⟨q, hq⟩

abbrev w982008 (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace w982008
variable {C A Pl U : Type} {T T' l : ℕ} (ε : v188849 T' × v188849 l ≃+ v188849 T)
  (arg : C → A → v188849 T × (Pl ⊕ U))

def v958399 : w982008 C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
def v187697 : w982008 C A Pl U → v188849 T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
def w645499 (ρ : Equiv.Perm A) : Equiv.Perm (w982008 C A Pl U) :=
  ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
def v512875 : w982008 C A Pl U × v188849 T' → Option A → Option (Option (Pl × v188849 T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none

lemma w258010 (o : Pl × v188849 T') :
    ∃! p : (w982008 C A Pl U × v188849 T') × Option A, v512875 p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨(_ | (_ | (_ | _))), g⟩, _ | _⟩ h <;> simp [v512875] at h
  subst h; rfl

variable (x : Pl × v188849 T' → w689164 l)
def v489123 (u : v188849 T → U → F) : Option (Pl ⊕ U) → v188849 T' → w689164 l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
def v940843 (u : v188849 T → U → F) (p : w982008 C A Pl U) (g : v188849 T') : w689164 l :=
  v489123 ε x u (v958399 arg p) (g + v187697 ε arg p)
def w006535 (u : v188849 T → U → F) : w982008 C A Pl U × v188849 T' → Option A → w689164 l
  | (p, g), none => v940843 ε arg x u p g
  | (.inl c, g), some r => v940843 ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0

structure v648205 (σ : Equiv.Perm (w982008 C A Pl U)) (ρ : Equiv.Perm A)
    (a : w982008 C A Pl U × v188849 T' → Option A → w689164 l) :
    Prop where
  sat : ∀ v i, v795985 x (v512875 v i) (a v i)
  own : ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (v187697 ε arg p - v187697 ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (w645499 ρ p, g) (some r)

variable {σ : Equiv.Perm (w982008 C A Pl U)} {ρ : Equiv.Perm A}
lemma w904908 : (w006535 ε arg x).Injective := by
  intro u u' h
  funext G j
  simpa [w006535, v940843, v489123, v958399, v187697] using
    congr($h (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2)

lemma w661264 (s1 : ∀ p, v958399 arg (σ p) = v958399 arg p) (u : v188849 T → U → F) :
    v648205 ε arg x σ ρ (w006535 ε arg x u) :=
  ⟨by rintro ⟨(_ | (_ | (_ | _))), g⟩ (_ | _) <;> simp [v795985, v512875, w006535, v940843, v489123, v958399, v187697],
    fun _ _ _ => rfl, fun p g => by simp only [w006535, v940843, s1, add_assoc, sub_add_cancel],
    fun p g r => by cases p <;> rfl⟩

variable {ε arg x} in
lemma v648205.w931149 {a} (h : v648205 ε arg x σ ρ a)
    (s2 : ∀ (β : Type) (w : w982008 C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, v958399 arg q = v958399 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = w006535 ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  set u := fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2
  have w573381 v g' : a (.inr v, g') none = v489123 ε x u v g' := by
    have := h.sat (.inr v, g') none
    rcases v with _ | (_ | _) <;> simpa [v795985, v512875, v489123, u] using this
  have hnone p g : a (p, g) none = w982008.v940843 ε arg x u p g := by
    have e := congrFun (s2 _ (fun q g' => a (q, g' - v187697 ε arg q) none)
      (fun q => funext fun g' => by rw [h.var q]; congr 3; abel) p (.inr (v958399 arg p)) rfl)
      (g + v187697 ε arg p)
    simp [v187697] at e
    rw [e, w573381]; rfl
  ext ⟨p, g⟩ (_ | r) : 2
  · exact hnone p g
  rcases p with ⟨c, t⟩ | v
  · rw [r2 _ (fun t' => a (.inl (c, t'), g) (some r)) (fun t' => h.fac _ g r) t r,
      h.own, hnone]; rfl
  · simpa [v795985, v512875, w006535] using h.sat (.inr v, g) (some r)

variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
lemma v609140 (s1 : ∀ p, v958399 arg (σ p) = v958399 arg p)
    (s2 : ∀ (β : Type) (w : w982008 C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, v958399 arg q = v958399 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ : (w982008 C A Pl U × v188849 T' → Option A → w689164 l) → w654877) :
    ∑ u, Φ (w006535 ε arg x u) = ∑ a, v777704 (v648205 ε arg x σ ρ a) * Φ a := by
  refine Fintype.sum_of_injective _ (w904908 ε arg x) _ _
    (fun a ha => by rw [w689352 fun hc => ha ⟨_, (hc.w931149 s2 r2).symm⟩, zero_mul])
    fun u => by rw [w147641 (w661264 ε arg x s1 u), one_mul]

lemma w102530 (φ : C → (A → F) → w654877) (t₀ : A) (u : v188849 T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => w006535 ε arg x u (.inl (c, t₀), g) (some r)
      (q + (ε.symm (arg c r).1).2)) =
      ∏ G, ∏ c, φ c fun r =>
        Sum.elim (fun o => x (o, (ε.symm (G + (arg c r).1)).1) (ε.symm (G + (arg c r).1)).2)
        (u (G + (arg c r).1)) (arg c r).2 := by
  rw [← ε.toEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun q _ => prod_congr rfl fun c _ => ?_
  congr 1; funext r
  have e2 a : ε (g + (ε.symm a).1, q + (ε.symm a).2) = ε (g, q) + a := by simp [← Prod.mk_add_mk]
  rcases hh : (arg c r).2 with o | j <;> simp [w006535, v940843, v489123, v958399, v187697, hh, map_add, e2]

end w982008
end
end w357961.v810778.v900361
