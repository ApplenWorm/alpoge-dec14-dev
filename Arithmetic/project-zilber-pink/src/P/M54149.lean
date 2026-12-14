module

public import P.M03968

@[expose] public section

namespace w357961.v810778.v518328
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J]

structure w142759 (π : Equiv.Perm J) where
  a : J → Fin 3 → ℕ
  σ : Bool → J → J
  lt : ∀ y i, a y i < card J
  w501155 : ∀ b : J → Fin 3 → ℕ, (∀ y, w527648 (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma w580267 (π : Equiv.Perm J) : Nonempty (w142759 π) := by
  obtain ⟨a, σ, h1, h2, h3, h4, h5⟩ := v516095 π (fun y => (Fintype.equivFin J y : ℕ))
    (fun _ _ e => (Fintype.equivFin J).injective (Fin.ext e)) fun y => (Fintype.equivFin J y).isLt
  exact ⟨⟨a, σ, h1, h2, h3, fun s y => (h4 s y).1, fun s y => (h4 s y).2.1,
    fun s y => (h4 s y).2.2.1, fun s y => (h4 s y).2.2.2, h5⟩⟩

namespace w142759
variable {π : Equiv.Perm J} (C : w142759 π) {k : ℕ}

def w723876 (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := w687516 k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma w852767 (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 :=
  ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma w347821 {s y} (h : C.w723876 s y) : C.σ s y ≠ y :=
  fun e => by simp [w723876, e] at h
lemma w674029 {s y} (h : C.σ s y ≠ y) : C.w723876 s (C.σ s y) ↔ ¬ C.w723876 s y := by
  have := (C.w852767 s y).not.1 h
  simp only [w723876, C.inv]; omega
lemma w527875 (s y) : (v777704 (C.w723876 s y) + v777704 (C.w723876 s (C.σ s y)) : F) = v777704 (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · simp [h, w689352 fun r => C.w347821 r h]
  · rw [w147641 (p := C.σ s y ≠ y) h, w279204 (C.w674029 h)]
    by_cases r : C.w723876 s y <;> simp [r]
lemma w080588 (hk : card J ≤ 2 ^ k) (y b i) : v983668 (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  by simp only [v983668, w142759.u]; exact w042790 ((C.lt _ _).trans_le hk)
lemma w651210 (hk : card J ≤ 2 ^ k) (e s y b) :
    w246440 e (C.u k y) (some (s, b)) = v777704 (C.w723876 s (cond b y (C.σ s y))) := by
  cases b <;> simp [w246440, C.w080588 hk, w723876, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)

private lemma w669062 (hk : card J ≤ 2 ^ k) {y z : J} {i j : Fin 3} :
    w687516 k (C.a y i) = w687516 k (C.a z j) ↔ C.a y i = C.a z j :=
  ⟨fun e => by rw [← w042790 ((C.lt y i).trans_le hk), e, w042790 ((C.lt z j).trans_le hk)], congrArg _⟩

private lemma w254723 (s y) : w972127 e₁ (C.u k y) s (v777704 (C.w723876 s y)) =
    Function.extend e₁ (fun q => w687516 k (C.a (cond q.1 (if C.w723876 s y then y else C.σ s y) y)
      (cond q.1 1 0)) q.2) 0 := by
  funext i
  by_cases r : C.w723876 s y <;>
    simp only [w972127, r, w841908, w864118, ↓reduceIte, eq_self_iff_true, zero_ne_one] <;>
    congr 1 <;> ext ⟨_ | _, j⟩ <;> simp [w142759.u, C.pos]
lemma w488758 (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    w972127 e₁ (C.u k y) s (v777704 (C.w723876 s y)) = w972127 e₁ (C.u k z) s (v777704 (C.w723876 s z)) ↔ z = y ∨ z = C.σ s
        y := by
  have := (C.w852767 s y).not.1 n
  have := C.w674029 n
  rw [C.w254723 e₁, C.w254723 e₁]
  refine (funext_iff.trans (w286000 e₁ _ _)).trans ?_
  simp only [Prod.forall, Bool.forall_bool, cond_false, cond_true]
  simp only [← funext_iff, C.w669062 hk]
  have := C.inj; have := C.lead s; have := C.inv s
  by_cases r1 : C.w723876 s y <;> by_cases r2 : C.w723876 s z <;> simp only [r1, r2, ↓reduceIte] <;> grind

end w142759

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 ×
    Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure w851305 (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔
      z = π y)

lemma w851305.v089970 {c : J → Option (Bool × Fin τ) → F} (h : w851305 c π) (y) : c (π y) none = 1 ↔ c y
    none = 1 := by
  rw [← not_iff_not]
  exact ⟨fun a => by rwa [← π.injective (h.idle _ a)], fun a => by rwa [h.idle y a]⟩

def v135461 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × w468266 R w → F) (p : (J × w812906 R) × w809348 R τ
    w) : F :=
  w238639 e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (w246440 (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma w171431 (h : w851305 c π) (C : w142759 π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool ×
    w468266 R w → F}
    (h1 : ∀ j, w527648 (Fintype.equivFin J j) (v983668 (u j) true) (v983668 (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : w682678 (v135461 e₁ e₂ e₃ c u m)
        ≠ 0) :
    u = C.u k := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  rw [w005883] at h3; replace h3 := w357961.v810778.w703454 h3
  have w265582 : ∀ z p, u (π z) (true, p) = u z (false, p) := by
    intro z p
    by_cases a : c z none = 1
    · obtain ⟨⟨j, (_ | _) | ⟨s, o⟩⟩, b, t, r, v, -⟩ := h3 (z, .inl false) a
      · exact (r rfl).elim
      · obtain rfl := (h.tag z j a b).1 fun i => congrFun t (.inr i)
        exact ((w286000 e₂ (fun p => u z (false, p)) fun p => u (π z) (true, p)).1 (congrFun v)
            p).symm
      · simpa [v135461, w238639] using congrFun t (.inl (some (s, o)))
    · rw [h.idle z a]; exact h2 z a p
  have hb := (C.w501155 fun z => v983668 (u z) false).1 fun y => by
    have := h1 (π y)
    rwa [show v983668 (u (π y)) true = v983668 (u y) false from
      funext fun i => congrArg w733006 (funext fun j => w265582 y (i, j))] at this
  have hl : ∀ z b i, v983668 (u z) b i = C.a (cond b (π⁻¹ z) z) i := by
    intro z b i; cases b
    · exact congrFun (congrFun hb z) i
    · conv_lhs => rw [← hi z]
      simp only [v983668, w265582, cond_true]; exact congrFun (congrFun hb _) i
  funext z ⟨b, i, j⟩; exact congrFun (w348184 (hl z b i)) j

lemma w353484 (h : w851305 c π) (C : w142759 π) :
    w394501 (fun p : J × Bool => c p.1 none = 1) (fun p => v777704 p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (v777704 (none = i) : F)) fun i => c p.1
          (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  have ih : ∀ x, π⁻¹ (π x) = x := π.symm_apply_apply
  have A : ∀ y, c y none = 1 → c (π⁻¹ y) none = 1 :=
    fun y a => (h.v089970 _).1 (by rwa [hi])
  refine (w805292 (fun p : J × Bool => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 ?_
  swap
  · rintro ⟨y, b⟩ -; cases b <;> simp [w142759.u]
  rintro ⟨y, b⟩ a
  refine ⟨by cases b; exacts [(h.v089970 y).2 a, A y a], by cases b <;> simp, fun ⟨z, b'⟩ a' => ?_⟩
  have ay := (h.v089970 y).2 a
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, eq_self_iff_true, implies_true,
    true_and, Prod.mk.injEq]
  cases b <;> cases b' <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false,
    eq_self_iff_true, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, or_false,
        false_or]
  · exact ⟨fun e => (π.injective ((h.tag z (π y) a' ay).1 fun i =>
      (e i).symm.trans ((h.tag y (π y) a ay).2 rfl i))).symm, by rintro rfl i; rfl⟩
  · exact h.tag y z a a'
  · exact (forall_congr' fun i => eq_comm).trans ((h.tag z y a' a).trans
      ⟨fun e => by rw [e, ih], fun e => by rw [e, hi]⟩)
  · refine ⟨fun e => ?_, by rintro rfl i; rfl⟩
    have := (h.tag (π⁻¹ y) z (A y a) a').1 fun i =>
      ((h.tag (π⁻¹ y) y (A y a) a).2 (hi y).symm i).trans (e i)
    rwa [hi] at this

lemma w536235 (hk : card J ≤ 2 ^ k) (C : w142759 π) (m : J → Bool × w468266 R w → F) (s : Bool) (o : Option
    R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type}
        (w161593 : J → V) :
    w394501 (fun y => v777704 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => v777704 (C.w723876
            s y))
      (fun y => Sum.elim (fun i => (v777704 (some (s, o) = i) : F)) (w972127 e₁ (C.u k y) s (v777704 (C.w723876 s
          y)))) w161593 ↔
    ∀ y, v777704 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → w161593 y = w161593 (C.σ s y) := by
  have n : ∀ y, v777704 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → C.σ s y ≠ y :=
    fun y a => w357961.v810778.w703454 (left_ne_zero_of_mul_eq_one a)
  refine w805292 (C.σ s) fun y a => ⟨?_, ?_, fun z _ => ?_⟩
  · have e : o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = o.elim 1 (fun j => m y (s, .inl j)) := by
      cases o
      · rfl
      · exact (t y _ (n y a) rfl).symm
    show v777704 (C.σ s (C.σ s y) ≠ C.σ s y) * o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = 1
    rw [C.inv, e, ne_comm]; exact a
  · by_cases r : C.w723876 s y <;> simp [r, C.w674029 (n y a)]
  · rw [← C.w488758 e₁ hk z (n y a)]
    exact ⟨fun e => funext fun i => congrFun e (.inr i), fun e => congrArg _ e⟩

lemma w209336 (hk : card J ≤ 2 ^ k) (h : w851305 c π) (C : w142759 π) (m : J → Bool × w468266 R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    w682678 (v135461 e₁ e₂ e₃ c (C.u k) m) = v777704 (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  have st : ∀ y s o k', v135461 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inr k')) =
      Sum.elim (fun i => (v777704 (some (s, o) = i) : F)) (w972127 e₁ (C.u k y) s (v777704 (C.w723876 s y))) k' :=
          by
    intro y s o k'; cases k' <;> simp [v135461, w238639, C.w651210 hk]
  have w537118 : ∀ y s o, v135461 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      v777704 (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
    intro y s o; simp [v135461, w238639, C.w651210 hk, C.w527875]
  have sr : ∀ y s o, v135461 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) =
      v777704 (C.w723876 s y) := by
    intro y s o; simp [v135461, w238639, C.w651210 hk]
  let I : Option (Bool × Option R) → Type := fun | none => J × Bool | some _ => J
  let E : ∀ κ, I κ → J × w812906 R :=
    fun κ => match κ with
    | none => fun p => (p.1, .inl p.2)
    | some p => fun y => (y, .inr p)
  have he : ∀ κ, (E κ).Injective := by
    rintro (_ | p) a b e
    · simp only [E, Prod.mk.injEq, Sum.inl.injEq] at e; exact Prod.ext e.1 e.2
    · exact (Prod.mk.inj e).1
  rw [w005883]; refine w279204 ((w343378 E he
    (fun j _ => by rcases j with ⟨y, b | p⟩; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    fun κ i κ' i' e => ?_).trans ?_)
  · have := congrFun e (.inl κ)
    cases κ <;> cases κ' <;> simp [E, v135461, w238639] at this ⊢
    first | exact (w357961.v810778.w831236.1 this.symm).symm | exact (w357961.v810778.w831236.1
        this).symm
  refine ⟨fun H s y j => ?_, fun H κ => ?_⟩
  · have H0 := H (some (s, none))
    simp only [Function.comp_def, E, w537118, sr, st] at H0
    have mk : ∀ y j, m y (s, .inl j) = m (C.σ s y) (s, .inl j) := fun y j => by
      by_cases n : C.σ s y = y
      · rw [n]
      exact (w286000 e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1 (congrFun
        ((w536235 e₁ hk C m s none (fun _ _ _ e => nomatch e) _).1 H0 y (by simp [n]))) j
    rcases j with j | ⟨j, i⟩
    · exact mk y j
    by_cases n : C.σ s y = y
    · rw [n]
    by_cases q : m y (s, .inl j) = 1
    · have H1 := H (some (s, some j))
      simp only [Function.comp_def, E, w537118, sr, st] at H1
      exact congrFun ((w536235 e₁ hk C m s (some j) (fun y j' _ e => by cases e; exact mk y _)
          _).1
        H1 y (by simp [n, q])) i
    · rw [sp s y j i q, sp s _ j i fun e => q (by rw [mk y j, e])]
  · rcases κ with _ | ⟨s, o⟩
    · exact w353484 e₂ h C
    simp only [Function.comp_def, E, w537118, sr, st]
    refine (w536235 e₁ hk C m s o (fun y j _ _ => H s y (.inl j)) _).2 fun y _ => funext fun k'
        => ?_
    cases o with
    | none => exact congrArg (Function.extend e₃ · 0 k') (funext fun j => H s y (.inl j))
    | some j => exact H s y (.inr (j, k'))

lemma w124655 (hk : card J ≤ 2 ^ k) (C : w142759 π) (m : J → Bool × w468266 R w → F) (y s o) :
    v135461 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      v777704 (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp [v135461, w238639, C.w651210 hk, C.w527875]
lemma w420628 (hk : card J ≤ 2 ^ k) (C : w142759 π) (m : J → Bool × w468266 R w → F) (y s o) :
    v135461 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = v777704 (C.w723876 s y) := by
  simp [v135461, w238639, C.w651210 hk]
lemma w925248 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × w468266 R w → F) (y b) :
    v135461 e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end w357961.v810778.v518328
