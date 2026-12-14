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
  obtain ⟨a, σ, a1, a2, a3, w560602, w531508⟩ := v516095 π (Fintype.equivFin J ·) (fun _ _ h => Equiv.injective _ (Fin.ext h))
    fun _ => Fin.is_lt _
  exact ⟨a, σ, a1, a2, a3, fun s y => (w560602 s y).1, fun s y => (w560602 s y).2.1, fun s y => (w560602 s y).2.2.1,
    fun s y => (w560602 s y).2.2.2, w531508⟩

namespace w142759
variable {π : Equiv.Perm J} (C : w142759 π) {k : ℕ}

def w723876 (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := w687516 k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma w852767 (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 := ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma w347821 {s y} (h : C.w723876 s y) : C.σ s y ≠ y := fun e => by simp [w723876, e] at h
lemma w674029 {s y} (h : C.σ s y ≠ y) : C.w723876 s (C.σ s y) ↔ ¬ C.w723876 s y := by
  simp only [w723876, C.inv, Ne, C.w852767] at h ⊢; omega
lemma w527875 (s y) : (v777704 (C.w723876 s y) + v777704 (C.w723876 s (C.σ s y)) : F) = v777704 (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · have : ¬ C.w723876 s y := fun t => C.w347821 t h
    simp [h, this]
  · by_cases t : C.w723876 s y <;> simp [C.w674029 h, h, t]
lemma w080588 (hk : card J ≤ 2 ^ k) (y b i) : v983668 (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  w042790 ((C.lt (cond b (π⁻¹ y) y) i).trans_le hk)
lemma w651210 (hk : card J ≤ 2 ^ k) (e s y b) :
    w246440 e (C.u k y) (some (s, b)) = v777704 (C.w723876 s (cond b y (C.σ s y))) := by
  cases b <;> simp [w246440, C.w080588 hk, w723876, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
lemma w488758 (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    w972127 e₁ (C.u k y) s (v777704 (C.w723876 s y)) = w972127 e₁ (C.u k z) s (v777704 (C.w723876 s z)) ↔ z = y ∨ z = C.σ s y := by
  have v : ∀ i j i' j', (∀ t, w687516 k (C.a i j) t = w687516 k (C.a i' j') t) ↔ C.a i j = C.a i' j' := fun i j i' j' => by
    rw [← funext_iff, ← w323031.eq_iff, w042790 ((C.lt ..).trans_le hk), w042790 ((C.lt ..).trans_le hk)]
  have := C.inv s y; have := C.inv s z; have := C.lead s y; have := C.lead s z; have := C.pos s y
  have := C.pos s z; have := C.w852767 s y
  have := C.inj y z; have := C.inj y (C.σ s z); have := C.inj (C.σ s y) z; have := C.inj (C.σ s y) (C.σ s z)
  by_cases a : C.w723876 s y <;> by_cases b : C.w723876 s z <;>
    simp only [funext_iff, w972127, w831236, a, b, ite_true, ite_false, w286000, Prod.forall, Bool.forall_bool,
      Bool.cond_true, Bool.cond_false, u, v] <;> unfold w723876 at a b <;> grind

end w142759

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure w851305 (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔ z = π y)

lemma w851305.v089970 {c : J → Option (Bool × Fin τ) → F} (h : w851305 c π) (y) : c (π y) none = 1 ↔ c y none = 1 :=
  not_iff_not.1 ⟨fun t => by rwa [π.injective (h.idle _ t)] at t, fun t => by rwa [h.idle y t]⟩

def v135461 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × w468266 R w → F) (p : (J × w812906 R) × w809348 R τ w) : F :=
  w238639 e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (w246440 (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma w171431 (h : w851305 c π) (C : w142759 π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool × w468266 R w → F}
    (h1 : ∀ j, w527648 (Fintype.equivFin J j) (v983668 (u j) true) (v983668 (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : w682678 (v135461 e₁ e₂ e₃ c u m) ≠ 0) :
    u = C.u k := by
  rw [w005883] at h3
  have link : ∀ z p, u (π z) (true, p) = u z (false, p) := fun z p => by
    by_cases t : c z none = 1
    · obtain ⟨⟨j, s⟩, w747348, w583709, w462446, w810668, -⟩ := w703454 h3 (z, .inl false) t
      rw [funext_iff] at w583709 w810668
      rcases s with (_ | _) | s
      · exact absurd rfl w462446
      · rw [← (h.tag z j t w747348).1 fun i => w583709 (.inr i)]
        exact ((w286000 e₂ (fun p => u z (false, p)) fun p => u j (true, p)).1 w810668 p).symm
      · simpa [v135461, w238639] using w583709 (.inl none)
    · rw [h.idle z t]; exact h2 z t p
  have := congrFun₂ ((C.w501155 fun z => v983668 (u z) false).1 fun z => by
    convert h1 (π z) using 1; ext; simp only [v983668, link])
  ext z ⟨_ | _, i, j⟩
  · exact congrFun (w348184 (this z i)) j
  · exact (by simpa using link (π⁻¹ z) (i, j) : u z _ = _).trans (congrFun (w348184 (this _ i)) j)

lemma w353484 (h : w851305 c π) (C : w142759 π) :
    w394501 (fun p : J × Bool => c p.1 none = 1) (fun p => v777704 p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (v777704 (none = i) : F)) fun i => c p.1 (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  refine (w805292 (fun p => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 (by rintro ⟨y, _ | _⟩ - <;> simp [w142759.u])
  rintro ⟨y, b⟩ t
  have t' := (h.v089970 (π⁻¹ y)).1 (by simpa using t)
  refine ⟨by cases b; exacts [(h.v089970 y).2 t, t'], by cases b <;> simp, fun ⟨z, b'⟩ t₁ => ?_⟩
  have := h.tag y z t t₁; have := h.tag z y t₁ t; have := h.tag y _ t ((h.v089970 y).2 t)
  have := h.tag z _ t₁ ((h.v089970 y).2 t); have := h.tag _ y t' t; have := h.tag _ z t' t₁
  have := π.injective.eq_iff (a := y) (b := z)
  have : π (π⁻¹ y) = y := by simp
  have : π⁻¹ (π z) = z := by simp
  simp only [Sum.elim_eq_iff, true_and, ← funext_iff, Prod.ext_iff] at *
  cases b <;> cases b' <;> grind

lemma w536235 (hk : card J ≤ 2 ^ k) (C : w142759 π) (m : J → Bool × w468266 R w → F) (s : Bool) (o : Option R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type} (w161593 : J → V) :
    w394501 (fun y => v777704 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => v777704 (C.w723876 s y))
      (fun y => Sum.elim (fun i => (v777704 (some (s, o) = i) : F)) (w972127 e₁ (C.u k y) s (v777704 (C.w723876 s y)))) w161593 ↔
    ∀ y, v777704 (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → w161593 y = w161593 (C.σ s y) := by
  refine w805292 (C.σ s) fun y n => ?_
  have n' : C.σ s y ≠ y := w703454 (left_ne_zero_of_mul_eq_one n)
  refine ⟨?_, ?_, fun z _ => Sum.elim_eq_iff.trans ((and_iff_right rfl).trans (C.w488758 e₁ hk z n'))⟩
  · rw [C.inv, ne_comm]; cases o; exacts [n, (congrArg _ (t y _ n' rfl)).symm.trans n]
  · by_cases a : C.w723876 s y <;> simp [C.w674029 n', a]

lemma w209336 (hk : card J ≤ 2 ^ k) (h : w851305 c π) (C : w142759 π) (m : J → Bool × w468266 R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    w682678 (v135461 e₁ e₂ e₃ c (C.u k) m) = v777704 (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  rw [w005883]
  refine w279204 ?_
  rw [w343378 (I := fun κ : Option (Bool × Option R) => κ.rec (J × Bool) fun _ => J)
    (fun κ => κ.rec (Prod.map id .inl) fun p y => (y, .inr p))
    (by rintro (_ | _); exacts [Function.injective_id.prodMap Sum.inl_injective, fun _ _ h => congrArg Prod.fst h])
    (by rintro ⟨y, b | p⟩ -; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    (fun κ i κ' i' h => by
      have := congrFun h (.inl κ)
      cases κ <;> cases κ' <;> exact (w831236.1 (this.symm.trans (w831236.2 rfl))).symm), Option.forall]
  refine (and_iff_right (w353484 e₂ h C)).trans ?_
  simp only [Function.comp_def, v135461, w238639, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
    C.w651210 hk, C.w527875, Prod.forall]
  refine forall_congr' fun s => ⟨fun H y => ?_, fun H o =>
    (w536235 e₁ hk C m s o (fun y j _ _ => H y _) _).2 fun y _ => by simp only [H y]⟩
  have mask := fun y (n : C.σ s y ≠ y) => (w286000 e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1
    (congrFun ((w536235 e₁ hk C m s none (by simp) _).1 (H none) y (by simp [n])))
  by_cases n : C.σ s y = y
  · simp [n]
  rintro (j | ⟨j, i⟩)
  · exact mask y n j
  by_cases t : m y (s, .inl j) = 1
  · exact congrFun ((w536235 e₁ hk C m s j (fun y j' n e => mask y n j') _).1 (H j) y (by simp [n, t])) i
  · exact (sp _ _ _ _ t).trans (sp _ _ _ _ (mask y n j ▸ t)).symm

lemma w124655 (hk : card J ≤ 2 ^ k) (C : w142759 π) (m : J → Bool × w468266 R w → F) (y s o) :
    v135461 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      v777704 (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp only [v135461, w238639, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.w651210 hk, C.w527875]
lemma w420628 (hk : card J ≤ 2 ^ k) (C : w142759 π) (m : J → Bool × w468266 R w → F) (y s o) :
    v135461 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = v777704 (C.w723876 s y) := by
  simp only [v135461, w238639, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.w651210 hk]
lemma w925248 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × w468266 R w → F) (y b) :
    v135461 e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end w357961.v810778.v518328
