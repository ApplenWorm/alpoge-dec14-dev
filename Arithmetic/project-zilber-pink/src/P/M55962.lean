module
public import P.M76425
public import P.M19577

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961.w145762
open v747052 v747052.Sub
universe u
variable {R : Type} [CommRing R] {M : v747052.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def v569334 (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev v844389 : Type u := ∀ q, M.W ⧸ v569334 P q

def v105279 (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → v844389 P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem w246391 : Function.Surjective (v105279 P ι) := fun x => by
  choose y hy using fun k q => Submodule.Quotient.mk_surjective (v569334 P q) (x k q)
  exact ⟨fun q k => y k q, funext₂ hy⟩

def w122806 (A : ℕ → M.Sub ι) : Submodule R (ι → v844389 P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (v105279 P ι)

theorem w292895 {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : v105279 P ι y ∈ w122806 P A :=
  Submodule.mem_map_of_mem (Submodule.mem_pi.2 fun q _ => h q)

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem w787049 (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    v089970 (v844389 P) t (v105279 P ι y) = v105279 P κ fun q => v089970 M.W t (y q) := by
  funext k q
  simp [v105279, w830422, ← Submodule.mkQ_apply, map_sum]

theorem w482613 {y z : ℕ → ι → M.W} : v105279 P ι y = v105279 P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  refine ⟨fun h q => v998217.2 fun k => (Submodule.Quotient.eq (v569334 P q)).1 (congrFun (congrFun h k) q),
    fun h => funext₂ fun k q => (Submodule.Quotient.eq (v569334 P q)).2 (v998217.1 (h q) k)⟩

theorem w518970 {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    v105279 P ι y ∈ w122806 P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  refine ⟨fun ⟨x, hx, e⟩ q => ?_, fun h => ?_⟩
  · exact Submodule.mem_sup.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, y q - x q,
       (w482613 P).1 e.symm q, add_sub_cancel _ _⟩
  · choose a ha b hb e using fun q => Submodule.mem_sup.1 (h q)
    refine ⟨a, Submodule.mem_pi.2 fun q _ => ha q, ((w482613 P).2 fun q => ?_).symm⟩
    simpa only [← e q, add_sub_cancel_left] using hb q

theorem w612540 {A B : ℕ → M.Sub ι} : w122806 P A ≤ w122806 P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q a ha
    simpa using (w518970 P).1 (h (w292895 P (y := Pi.single q a) fun q' => by
      by_cases e : q' = q <;> simp [e, ha])) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (w518970 P).2 fun q => h q (Submodule.mem_pi.1 hy q trivial)

theorem w590232 (A : ℕ → M.Sub ι) : w122806 P (fun q => A q ⊔ (P q).pow ι) = w122806 P A :=
  le_antisymm ((w612540 P).2 fun _ => le_rfl) ((w612540 P).2 fun _ => le_sup_left.trans le_sup_left)

theorem w123403 : w122806 P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by simp [w122806]

theorem w499040 (A B : ℕ → M.Sub ι) : w122806 P (fun q => A q ⊔ B q) = w122806 P A ⊔ w122806 P B := by
  refine le_antisymm ?_ (sup_le ((w612540 P).2 fun _ => le_sup_left.trans le_sup_left)
    ((w612540 P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => Submodule.mem_sup.1 (Submodule.mem_pi.1 hy q trivial)
  obtain rfl : a + b = y := funext e
  rw [map_add]
  exact Submodule.add_mem_sup (w292895 P ha) (w292895 P hb)

theorem w177720 (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    w122806 P (fun q => (A q).map t) = (w122806 P A).map (v089970 (v844389 P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose x hx e using fun q => Sub.v501117.1 (Submodule.mem_pi.1 hy q trivial)
    rw [← funext e, ← w787049]
    exact Submodule.mem_map_of_mem (w292895 P hx)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [w787049]
    exact w292895 P fun q => Sub.v501117.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, rfl⟩

structure w505237 (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem w505237.w914642 (hA : w505237 P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)
theorem w505237.v467638 (hA : w505237 P A) (hB : w505237 P B) : w505237 P fun q => A q ⊓ B q :=
  ⟨fun _ _ h => inf_le_inf (hA.anti h) (hB.anti h), fun q => le_inf (hA.ge q) (hB.ge q)⟩
theorem w505237.v663963 (t : Matrix κ ι R) (hC : w505237 P C) : w505237 P fun q => (C q).v663963 t :=
  ⟨fun _ _ h => Sub.v698166 t (hC.anti h), fun q => w122697.1 ((w458927 t _).trans (hC.ge q))⟩
theorem w518117 (hP : Antitone P) (hA : Antitone A) : w505237 P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (Sub.w671133 (hP h)), fun _ => le_sup_right⟩

private theorem w496630 (hB : w505237 P B) : w122806 P A ≤ w122806 P B ↔ ∀ q, A q ≤ B q := by
  simp only [w612540, hB.w914642]

private theorem w883870 (hA : w505237 P A) {y : ℕ → ι → M.W} : v105279 P ι y ∈ w122806 P A ↔ ∀ q, y q ∈ (A q).1 := by
  simp only [w518970, hA.w914642]

theorem w175940 (hA : w505237 P A) (hB : w505237 P B) :
    w122806 P (fun q => A q ⊓ B q) = w122806 P A ⊓ w122806 P B := by
  refine le_antisymm (le_inf ((w496630 hA).2 fun _ => inf_le_left)
    ((w496630 hB).2 fun _ => inf_le_right)) ?_
  rintro x ⟨h₁, h₂⟩
  obtain ⟨y, rfl⟩ := w246391 P x
  exact w292895 P fun q => Submodule.mem_inf.2 ⟨(w883870 hA).1 h₁ q, (w883870 hB).1 h₂ q⟩

theorem w002384 (t : Matrix κ ι R) (hC : w505237 P C) :
    w122806 P (fun q => (C q).v663963 t) = (w122806 P C).comap (v089970 (v844389 P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.mem_comap, w787049]
    exact w292895 P fun q => Submodule.mem_pi.1 hy q trivial
  · intro x hx
    obtain ⟨y, rfl⟩ := w246391 P x
    rw [Submodule.mem_comap, w787049, w883870 hC] at hx
    exact w292895 P hx

variable (P) in
def v282432 (ι : Type) : Set (Submodule R (ι → v844389 P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ w122806 P A = S}

theorem w188608 (hP : Antitone P) {S : Submodule R (ι → v844389 P)} (h : S ∈ v282432 P ι) :
    ∃ A, w505237 P A ∧ w122806 P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, w518117 hP fun _ _ h => hA h, w590232 P A⟩

theorem w627219 (hP : Antitone P) : w520108 R (v844389 P) (v282432 P) where
  bot_mem ι _ := ⟨fun _ => ⊥, antitone_const, w123403 P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := w188608 hP hS
    obtain ⟨B, hB, rfl⟩ := w188608 hP hT
    exact ⟨_, fun _ _ h => (hA.v467638 hB).anti h, w175940 hA hB⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, fun _ _ h => sup_le_sup (hA h) (hB h), w499040 P A B⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => Sub.v146988 t (hA h), w177720 P t A⟩
  w570603 t _ hS := by
    obtain ⟨C, hC, rfl⟩ := w188608 hP hS
    exact ⟨_, fun _ _ h => (hC.v663963 t).anti h, w002384 t hC⟩

abbrev v956908 (hP : Antitone P) : v747052.{u} R := v747052.v376620 (v844389 P) (v282432 P) (w627219 hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (v956908 hP).Sub ι := ⟨w122806 P A, A, hA, rfl⟩

def tow (S : (v956908 hP).Sub ι) : ℕ → M.Sub ι := (w188608 hP S.2).choose

theorem w745775 (S : (v956908 hP).Sub ι) : w505237 P (tow hP S) := (w188608 hP S.2).choose_spec.1
theorem w892411 (S : (v956908 hP).Sub ι) : w122806 P (tow hP S) = S.1 := (w188608 hP S.2).choose_spec.2
theorem w239539 {S : (v956908 hP).Sub ι} (h : w122806 P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  have hT := w745775 hP S
  exact le_antisymm ((w612540 P).1 ((w892411 hP S).trans h.symm).le q)
    (sup_le ((w496630 hT).1 (h.trans (w892411 hP S).symm).le q) (hT.ge q))
theorem w439133 {S T : (v956908 hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  exact (w496630 (w745775 hP T)).1 (by rwa [w892411, w892411]) q
private theorem w641244 (hA : w505237 P A) {S : (v956908 hP).Sub ι} (h : w122806 P A = S.1) (q : ℕ) : tow hP S q = A q :=
  (w239539 hP h q).trans (hA.w914642 q)
theorem w375624 (S T : (v956908 hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q :=
  w641244 hP ((w745775 hP S).v467638 (w745775 hP T))
    (by rw [w175940 (w745775 hP S) (w745775 hP T), w892411, w892411]; rfl) q
theorem w241576 (t : Matrix κ ι R) (T : (v956908 hP).Sub κ) (q : ℕ) :
    tow hP (T.v663963 t) q = (tow hP T q).v663963 t :=
  w641244 hP ((w745775 hP T).v663963 t) (by rw [w002384 t (w745775 hP T), w892411]; rfl) q
theorem w819820 (t : Matrix κ ι R) (S : (v956908 hP).Sub ι) (T : (v956908 hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [w239539 hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [w499040, w177720, w892411, w892411]; rfl) q,
    sup_assoc, (w745775 hP T).w914642]

end w357961.w145762
