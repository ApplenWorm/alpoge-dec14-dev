module

public import P.M12190
public import P.M38654

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w243668
open v746865
variable {A : v746865} {σ : w584766}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem w805911 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (v639631 e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, w357961.v089970 A.M.W (w223589 ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [w830422, w223589, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩

theorem w013190 (d : v622112 A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.v968609 S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.w921249 S' t' = d.w921249 S t := by
  have h₁ : S' = v639631 e S := v747052.Sub.ext fun x => (hm x).trans w805911.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.w135930 e (Equiv.refl κ) hS]

def w891620 (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, w357961.v089970 A.M.W g x ∈ S.1 ∧ w357961.v089970 A.M.W t' x = w357961.v089970 A.M.W t (w357961.v089970 A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem w175631 {g : Matrix ι ι' ℚ} : w891620 g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ v747052.Sub.v663963 (t' - t * g) ⊥ := by
  rw [v747052.Sub.w122697]
  simp only [w891620, v747052.Sub.w432579, v747052.Sub.v205885, v747052.Sub.v860310, w234840, w963817, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem w402078 (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    w891620 g (v639631 e S') (t'.submatrix id e.symm) S t ↔ w891620 (g.submatrix id e) S' t' S t := by
  simp only [w891620, w805911, w041254, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx

theorem w484252 (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    w891620 g S' t' (v639631 e S) (t.submatrix id e.symm) ↔ w891620 (g.submatrix e id) S' t' S t := by
  simp only [w891620, w805911, w041254, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm

section w098372
variable {ι ι' κ κ' : ℕ → Type}

def v721114 (σ : w584766) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), w027489 (g J) (Real.exp (ε * σ.u J))

theorem _root_.w357961.w584766.v543941 (σ : w584766) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.w578772.eventually_gt_atTop 0

theorem w776030 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : v721114 σ g := by
  intro ε hε
  filter_upwards [σ.v543941] with J w513829 k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))

theorem w315006 (f : ∀ J, ι J → ι' J) : v721114 σ fun J => w996693 ℚ (f J) :=
  w776030 fun J k i => by unfold w996693; split_ifs <;> simp

theorem v281080 : v721114 σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := w776030 fun J k i => by simp

theorem v721114.v480196 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : v721114 σ g) : v721114 σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J w513829 k i => by simpa using w513829 k i

theorem v721114.v325429 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : v721114 σ g)
    (h' : v721114 σ g') : v721114 σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J w513829 hJ' k i
  cases k with
  | inl k => exact w513829 k i
  | inr k => exact hJ' k i

theorem v721114.v265413 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : v721114 σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : v721114 σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ w513829 _ _ => w513829 _ _

variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def w098372 (σ : w584766) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, v721114 σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), w891620 (g J) (S' J) (t' J) (S J) (t J)

theorem w444716 {l' l : w243668 A σ} : l' ≤ l ↔ w098372 σ l'.S l'.t l.S l.t := by
  simp only [w098372, w175631]
  rfl

variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem w584627 (e : ∀ J, ι' J ≃ κ' J) :
    w098372 σ (fun J => v639631 (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ w098372 σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.v265413 (fun _ => id) fun J => e J, h.mono fun J => (w402078 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.v265413 (fun _ => id) fun J => (e J).symm, h.mono fun J w513829 => (w402078 (e J)).2 ?_⟩
    simpa using w513829

theorem w966192 (e : ∀ J, ι J ≃ κ J) :
    w098372 σ S' t' (fun J => v639631 (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ w098372 σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.v265413 (fun J => e J) fun _ => id, h.mono fun J => (w484252 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.v265413 (fun J => (e J).symm) fun _ => id, h.mono fun J w513829 => (w484252 (e J)).2 ?_⟩
    simpa using w513829

theorem w397705 {w r n} {l : w243668 A σ} : v376620 S t w r n ≤ l ↔ w098372 σ S t l.S l.t :=
  w444716.trans (w584627 _)

theorem w744365 {w r n} {l : w243668 A σ} : l ≤ v376620 S t w r n ↔ w098372 σ l.S l.t S t :=
  w444716.trans (w966192 _)

theorem w411676 {w r n w' r' n'} : (v376620 S' t' w' r' n' : w243668 A σ) ≤ v376620 S t w r n ↔ w098372 σ S' t' S t :=
  w397705.trans (w966192 _)

theorem v940827 {φ : ℝ} {l : w243668 A σ} : v156606 (-φ) o ≤ l ↔
    w098372 σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => w990057 (σ.u J) (-φ) • 1) l.S l.t :=
  w444716.trans (w584627 (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => w990057 (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)

theorem w187835 {φ : ℝ} {w r n} : v156606 (-φ) o ≤ (v376620 S t w r n : w243668 A σ) ↔
    w098372 σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => w990057 (σ.u J) (-φ) • 1) S t :=
  v940827.trans (w966192 _)

theorem w232475 (d : v622112 A) {w r n} (J : ℕ) :
    d.w921249 ((v376620 S t w r n : w243668 A σ).S J) ((v376620 S t w r n : w243668 A σ).t J) = d.w921249 (S J) (t J) :=
  d.w135930 (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end w098372

section Window
variable {κ : Type} [Fintype κ]

theorem w942781 (l : κ → w243668 A σ) (J : ℕ) (x) :
    x ∈ (w048506 Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [w048506, v747052.Sub.w509559, ← Finset.inf_univ_eq_iInf, and_iff_left (v747052.Sub.v900321 _)]
  refine (v747052.Sub.w942522 (M := A.M.tov747052)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine v747052.Sub.v205885.trans ?_
  congr! 1
  funext a
  simp [w357961.v089970]

variable {d : v622112 A} (R : (v956908 d σ).Real)

theorem w258003 (φ : ℝ) (l : κ → w243668 A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.w921249 (w550236 (S J) ⊤) (Matrix.fromCols (t J) (w990057 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.tow738040.w907786 (R.C.w247121 φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : v747052.Sub.v814383 (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => v747052.Sub.v117787 (R.U (l i)) ▸ congrArg (v747052.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (w407785 d φ _ l).congr fun J => ?_
  congr 1
  refine (w013190 d ((e J).sumCongr (Equiv.refl Unit)) (w764861 l J) (fun x => ?_) ?_).symm
  · rw [w942781, v747052.Sub.w509559, and_iff_left (v747052.Sub.v900321 _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [w966182, ht, Matrix.fromCols]

theorem w442988 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.w921249 (w550236 (S J) ⊤) (Matrix.fromCols (t J) (w990057 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.tow738040.w907786 (R.C.w247121 φ (R.U (v376620 S t w r n))))) := by
  have h := w258003 R φ (fun _ : Unit => v376620 S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ w805911.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm

theorem w593141 (φ : ℝ) (l l' : w243668 A σ) :
    Tendsto (fun J => d.w921249 (w550236 (w550236 (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (w990057 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.tow738040.w907786 (R.C.w247121 φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := w258003 R φ (fun b => cond b l l') e (fun J => w550236 (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window

end w243668
end w357961
