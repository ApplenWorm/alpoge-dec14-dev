module

public import P.M41889
public import P.M65327
public import P.M48366
public import P.M31082
public import P.M88703
public import P.M20407
public import P.M38826
public import P.M44888
public import P.M52599
public import P.M81169

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w402820

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

abbrev w006770 : Type := (Unit × Fin 2) ⊕ Empty

def e₂ : w561867 Unit Empty w006770 := Equiv.refl _

section Blocks

variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805]
  [DecidableEq w776805] (e : w561867 Pl w776805 σ)

def inj (π : Pl) (α : w006770) : σ :=
  e (Sum.elim (fun p : Unit × Fin 2 => (Sum.inl (π, p.2) : (Pl × Fin 2) ⊕ w776805)) (fun x : Empty => x.elim) α)

abbrev w340002 (Q : σ → ℕ) (π : Pl) : w006770 → ℕ := fun α => Q (inj e π α)

theorem w897329 (Q : σ → ℕ) (a : ℕ) (π : Pl) (α : w006770) :
    e.w342685 a Q (inj e π α) = e₂.w342685 a (w340002 e Q π) α := by
  rcases α with ⟨u, i⟩ | x
  · simp [w561867.w342685, inj, e₂, w340002]
  · exact x.elim

instance w051747 (Q : σ → ℕ) (a : ℕ) [∀ α, NeZero (e.w342685 a Q α)] (π : Pl) (α : w006770) :
    NeZero (e₂.w342685 a (w340002 e Q π) α) :=
  ⟨by rw [← w897329]; exact NeZero.ne _⟩

def w036615 (Q : σ → ℕ) : Pl ⊕ w776805 → Type :=
  Sum.elim (fun π => Box (w340002 e Q π)) (fun i => ZMod (Q (e (Sum.inr i))))

def w753355 (a : ℕ) (Q : σ → ℕ) : Pl ⊕ w776805 → Type :=
  Sum.elim (fun π => Box (e₂.w342685 a (w340002 e Q π))) (fun i => ZMod (e.w342685 a Q (e (Sum.inr i))))

instance w003662 (Q : σ → ℕ) [∀ α, NeZero (Q α)] : ∀ β, Fintype (w036615 e Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

instance w103191 (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.w342685 a Q α)] : ∀ β, Fintype (w753355 e a Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

def v453658 (Q : σ → ℕ) (X : Box Q) : ∀ β, w036615 e Q β
  | .inl π => fun α => X (inj e π α)
  | .inr i => X (e (Sum.inr i))

def w249556 (Q : σ → ℕ) (Z : ∀ β, w036615 e Q β) : Box Q := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (w340002 e Q π)) (.inl ((), i))).val : ZMod (Q α))
  | .inr i => ((Z (.inr i) : ZMod (Q (e (Sum.inr i)))).val : ZMod (Q α))

def w026424 (Q : σ → ℕ) [∀ α, NeZero (Q α)] : Box Q ≃ ∀ β, w036615 e Q β where
  toFun := v453658 e Q
  invFun := w249556 e Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [w249556, v453658, inj, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
    · simp only [w249556, v453658, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · simp only [w249556, v453658, inj, Sum.elim_inl, Equiv.symm_apply_apply]
        exact ZMod.natCast_zmod_val (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (Q (e (Sum.inl (π, i)))))
      · exact x.elim
    · simp only [w249556, v453658, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (Q (e (Sum.inr i))))

theorem w924353 {n m : ℕ} (h : n = m) (x : ZMod n) : ((x.val : ZMod m)).val = x.val := by
  subst h
  rw [ZMod.val_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    exact Nat.mod_eq_of_lt (ZMod.val_lt x)

def w794158 (a : ℕ) (Q : σ → ℕ) (X' : Box (e.w342685 a Q)) : ∀ β, w753355 e a Q β
  | .inl π => fun α => ((X' (inj e π α)).val : ZMod (e₂.w342685 a (w340002 e Q π) α))
  | .inr i => X' (e (Sum.inr i))

def w230420 (a : ℕ) (Q : σ → ℕ) (Z : ∀ β, w753355 e a Q β) : Box (e.w342685 a Q) := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) (.inl ((), i))).val : ZMod (e.w342685 a Q α))
  | .inr i => ((Z (.inr i) : ZMod (e.w342685 a Q (e (Sum.inr i)))).val : ZMod (e.w342685 a Q α))

def w376926 (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.w342685 a Q α)] : Box (e.w342685 a Q) ≃ ∀ β, w753355 e a Q β where
  toFun := w794158 e a Q
  invFun := w230420 e a Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [w230420, w794158, Equiv.symm_apply_apply]
      rw [w924353 (w897329 e Q a π (Sum.inl ((), i)))]
      exact ZMod.natCast_zmod_val _
    · simp only [w230420, w794158, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · have h := w924353 (w897329 e Q a π (Sum.inl ((), i))).symm
          (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (e₂.w342685 a (w340002 e Q π) (Sum.inl ((), i))))
        show ((w230420 e a Q Z (e (Sum.inl (π, i)))).val : ZMod (e₂.w342685 a (w340002 e Q π) (Sum.inl ((), i)))) = _
        simp only [w230420, Equiv.symm_apply_apply]
        erw [h]
        exact ZMod.natCast_zmod_val _
      · exact x.elim
    · simp only [w230420, w794158, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (e.w342685 a Q (e (Sum.inr i))))

theorem w305608 {Q : σ → ℕ} {a : ℕ} (ha : e.w077896 a Q) (π : Pl) : e₂.w077896 a (w340002 e Q π) := by
  exact ⟨ha.1, fun _ => ha.2 π⟩

theorem w635576 (Q : σ → ℕ) (v : ℤ) (X : Box Q) (π : Pl) :
    v453658 e Q (e.w381272 v X) (.inl π) = e₂.w381272 v (v453658 e Q X (.inl π) : Box (w340002 e Q π)) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.w013313 v X (e (Sum.inl (π, i))) = e₂.w013313 v (v453658 e Q X (Sum.inl π)) (Sum.inl ((), i))
    simp only [w561867.w013313, Equiv.symm_apply_apply, e₂, Equiv.refl_symm, Equiv.refl_apply]
    rfl
  · exact x.elim

theorem w052175 (Q : σ → ℕ) (v : ℤ) (X : Box Q) (i : w776805) :
    v453658 e Q (e.w381272 v X) (.inr i) = v453658 e Q X (.inr i) := by
  show e.w013313 v X (e (Sum.inr i)) = X (e (Sum.inr i))
  simp only [w561867.w013313, Equiv.symm_apply_apply]

theorem w043186 (a : ℕ) (Q : σ → ℕ) (X' : Box (e.w342685 a Q)) (π : Pl) (α : w006770) :
    ((w794158 e a Q X' (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) α).val = (X' (inj e π α)).val :=
  w924353 (w897329 e Q a π α) _

theorem w801356 (a : ℕ) (Q : σ → ℕ) (X' : Box (e.w342685 a Q)) (π : Pl) :
    e₂.w146183 a (w794158 e a Q X' (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) () = e.w146183 a X' π := by
  unfold w561867.w146183
  rw [w043186, w043186]
  rfl

theorem w995414 (a : ℕ) (Q : σ → ℕ) (wi : ℤ) (X' : Box (e.w342685 a Q)) (π : Pl) :
    e₂.w779102 a wi (w794158 e a Q X' (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) () = e.w779102 a wi X' π := by
  unfold w561867.w779102
  rw [w801356, w043186, w043186]
  rfl

theorem w749388 (Q : σ → ℕ) [∀ α, NeZero (Q α)] (a : ℕ) (wi : ℤ) (X' : Box (e.w342685 a Q)) (π : Pl) :
    v453658 e Q (e.ex a wi X') (.inl π) = e₂.ex a wi (w794158 e a Q X' (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.ex a wi X' (e (Sum.inl (π, i))) = e₂.ex a wi (w794158 e a Q X' (Sum.inl π)) (Sum.inl ((), i))
    have hs : e₂.symm (Sum.inl ((), i)) = Sum.inl ((), i) := rfl
    simp only [w561867.ex, Equiv.symm_apply_apply, hs]
    rw [w995414, w801356]
    rfl
  · exact x.elim

theorem w634736 (Q : σ → ℕ) (a : ℕ) (wi : ℤ) (X' : Box (e.w342685 a Q)) (i : w776805) :
    v453658 e Q (e.ex a wi X') (.inr i) =
      (((w794158 e a Q X' (.inr i) : ZMod (e.w342685 a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
  show e.ex a wi X' (e (Sum.inr i)) = _
  simp only [w561867.ex, Equiv.symm_apply_apply]
  rfl

end Blocks

end w920300.w402820
