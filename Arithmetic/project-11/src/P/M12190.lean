module

public import P.M22145
public import P.M47425
public import P.M65319
import P.M74341

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

theorem w997806 (u ϑ : ℝ) : 0 < w990057 u ϑ := w113337.w317509 u ϑ
theorem w409156 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (w990057 u ϑ) - ϑ * u| ≤ Real.log 2 :=
  w113337.w120709 hu ϑ

structure w243668 (A : v746865) (σ : w584766) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.v968609 (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), w027489 (t J) (Real.exp (c * σ.u J))

namespace w243668
open v746865 w113337
variable {A : v746865} {σ : w584766}

def Le (l' l : w243668 A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), w027489 (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ v747052.Sub.v663963 (l'.t J - l.t J * g J) ⊥

private theorem w456294 (l : w243668 A σ) : w113337.w493815 σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa only [Fintype.card_fin, w113337.w493815] using l.rank
private abbrev v657442 (l : w243668 A σ) : w467740 A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.w456294⟩
private theorem w471854 {l' l : w243668 A σ} : Le l' l ↔ w197264 0 l'.v657442 l'.t l.v657442 l.t := by
  refine exists_congr fun g => and_congr (by simp only [w771498, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [v747052.Sub.w122697]
  simp only [v747052.Sub.w432579, v747052.Sub.v205885, v747052.Sub.v860310, w234840, w963817, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
private theorem w716348 (l : w243668 A σ) : ∃ c, w771498 σ c l.t := l.norm.imp fun _ => w727943

theorem Le.v419109 (l : w243668 A σ) : Le l l := w471854.2 (.v419109 _ _)
theorem Le.trans {l₁ l₂ l₃ : w243668 A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  w471854.2 ((w471854.1 h).trans (w471854.1 h'))
instance : Preorder (w243668 A σ) where
  le := Le
  le_refl := Le.v419109
  le_trans _ _ _ := Le.trans

theorem v376669 {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), w027489 (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      w027489 ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  h.imp fun _ hc => hc.mono fun _ w513829 k _ => w513829 k _
def v376620 {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.v968609 (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), w027489 (t J) (Real.exp (c * σ.u J))) : w243668 A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => v639631 (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => w807091 _ (word J), rank, v376669 norm⟩

theorem w150322 (σ : w584766) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := w363778 σ _
theorem w804050 (σ : w584766) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    w027489 (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
def v121055 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.v968609 (S J)) : w243668 A σ :=
  v376620 (ι := fun _ => Unit) S (fun _ => 1) h (w150322 σ) (w804050 σ)
def o : w243668 A σ := v121055 (fun _ => ⊤) fun _ => w515103

theorem w568523 (ϑ : ℝ) (l : w243668 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    w027489 (w990057 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.w716348
  ⟨_, h.smul (w730006 σ ϑ) 1 one_pos⟩
def v156606 (ϑ : ℝ) (l : w243668 A σ) : w243668 A σ :=
  ⟨l.m, l.S, fun J => w990057 (σ.u J) ϑ • l.t J, l.word, l.rank, w568523 ϑ l⟩
def v481252 (g : ℕ → w354531 v642603) (l : w243668 A σ) : w243668 A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => w450670 _ (l.word J), l.rank, l.norm⟩
def w909248 (l : w243668 A σ) : Prop := ∃ φ, v156606 (-φ) o ≤ l

private theorem w660472 (φ : ℝ) :
    w197264 0 (v156606 (-φ) (o : w243668 A σ)).v657442 (v156606 (-φ) o).t (w467740.top A σ Unit) (w893033 σ Unit φ) :=
  .w014386 (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨v747052.Sub.v900321 _, by
    rw [w808132]
    exact (w744018 _ _ x).trans (congrArg _ ((w041254 _ _ _ x).trans (v834731 _)))⟩
private theorem w999608 (φ : ℝ) :
    w197264 0 (w467740.top A σ Unit) (w893033 σ Unit φ) (v156606 (-φ) (o : w243668 A σ)).v657442 (v156606 (-φ) o).t :=
  .w014386 (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, v747052.Sub.v900321 _, w216599 (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [w808132]
      refine ((w744018 _ _ _).trans (congrArg _ ((w041254 _ _ _ _).trans ?_))).symm
      exact v834731 (R := ℚ) x⟩

section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def w048506 (ρ : Type) [Fintype ρ] (l : κ → w243668 A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
  w550236 (⨅ i, ((l i).S J).v663963 fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def w966182 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (w990057 (σ.u J) (-φ) • 1)
variable (d : v622112 A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) : ℝ :=
  Fintype.card ρ * φ + w973788 σ.𝒰 fun J => d.w921249 (w048506 ρ l J) (w966182 φ v l J) / σ.u J
theorem w764861 (l : κ → w243668 A σ) (J : ℕ) : A.v968609 (w048506 ρ l J) :=
  w999643 (w259242 fun i => w258868 _ ((l i).word J)) w515103

private abbrev w960374 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) : ℕ → ℝ :=
  w907786 d (w127307 ρ fun i => (l i).v657442) (w247121 φ v fun i => (l i).t)
private theorem w107346 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) (J : ℕ) :
    d.w921249 (w048506 ρ l J) (w966182 φ v l J) = w960374 d φ v l J := by
  have : w048506 ρ l J = (w127307 ρ fun i => (l i).v657442).S J := by
    refine congrArg (w550236 · ⊤) (iInf_congr fun i => congrArg (v747052.Sub.v663963 · _) ?_)
    ext a p
    simp [w996693]
  rw [this]
  rfl
private theorem w231984 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) :
    Tendsto (fun J => w960374 d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).w716348
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, w107346]
  exact w963898 d (w268176 φ v) (w204033 (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
private theorem v250108 {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → w243668 A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → w243668 A σ} (h : w197264 a (w127307 ρ fun i => (l' i).v657442) (w247121 φ' v' fun i => (l' i).t)
      (w127307 ρ fun i => (l i).v657442) (w247121 φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.v414092 d (w875387 φ' v') (w231984 d φ' v' l') (w231984 d φ v l)]

theorem w407785 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) :
    Tendsto (fun J => d.w921249 (w048506 ρ l J) (w966182 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [w107346] using w231984 d φ v l
theorem w797348 (g : ℕ → w354531 v642603) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) :
    r d φ v (fun i => v481252 g (l i)) = r d φ v l := by
  have sub : ∀ J, w048506 ρ (fun i => v481252 g (l i)) J = (A.act.hom (g J)).app _ (w048506 ρ l J) := fun J => by
    rw [w048506, w048506, v747052.Hom.w077665, v747052.Hom.w922136, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (w550236 · ⊤) (((A.act.hom (g J)).w801567 _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).w884161 _ _
  refine congrArg (_ + w973788 σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.w605089 (g J) (w764861 l J) _
end Family

theorem w342038 {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * w894435 (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine w780586 (f := fun _ => 0) (fun ε hε => ?_) (w493815.w374935 h) (by simp)
  filter_upwards [w027654 σ 0 hε] with J w513829 using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (w075866 _)) w513829

private theorem w253027 (ϑ : ℝ) (l : w243668 A σ) : w197264 ϑ (v156606 ϑ l).v657442 (v156606 ϑ l).t l.v657442 l.t :=
  .v464556 (X := l.v657442) (w730006 σ ϑ) fun _ => rfl
private theorem w923466 (ϑ : ℝ) (l : w243668 A σ) : w197264 (-ϑ) l.v657442 l.t (v156606 ϑ l).v657442 (v156606 ϑ l).t :=
  .v464556 (X := l.v657442) (w153428 σ ϑ) fun _ => (inv_smul_smul₀ (w997806 _ _).ne' _).symm

variable (d : v622112 A)
theorem w005267 (ϑ : ℝ) : Monotone (v156606 ϑ : w243668 A σ → w243668 A σ) :=
  fun _ _ h => w471854.2 ((w471854.1 h).smul _)
theorem w806064 (ϑ w769879 : ℝ) (l : w243668 A σ) : v156606 w769879 (v156606 ϑ l) ≤ v156606 (ϑ + w769879) l ∧ v156606 (ϑ + w769879) l ≤ v156606 w769879 (v156606 ϑ l) :=
  ⟨w471854.2 ((((w253027 w769879 _).trans' (w253027 ϑ l)).trans' (w923466 (ϑ + w769879) l)).mono (by linarith)),
    w471854.2 ((((w253027 (ϑ + w769879) l).trans' (w923466 ϑ l)).trans' (w923466 w769879 _)).mono (by linarith))⟩
theorem w842307 (l : w243668 A σ) : v156606 0 l ≤ l := w471854.2 (w253027 0 l)
theorem w836975 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : w243668 A σ) : l ≤ v156606 ϑ l := w471854.2 ((w923466 ϑ l).mono (neg_nonpos.2 h))

private theorem w303218 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → w243668 A σ}
    (h : ∀ i, w771498 σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := w231984 d φ v l
  have h₁ := (w268176 φ v).v414092 d (w748652 φ) (w409249 d φ) lim
  have h₂ := (w204033 (X := fun i => (l i).v657442) v h (neg_neg φ).le).v414092 d (w875387 φ v) lim
    (w409249 d _)
  linarith
theorem w469113 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) :
    r d φ v l = 0 := w303218 d v isEmptyElim
theorem w859505 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → w243668 A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => v156606 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := w062427 (X := fun i => (Sum.elim l (fun _ => v156606 (-φ) o) i).v657442)
    (t := fun i => (Sum.elim l (fun _ => v156606 (-φ) o) i).t) h v (fun _ => w660472 φ) fun _ => w999608 φ
  linarith [v250108 d (l := l) h₁, v250108 d (l' := l) h₂]
theorem w243488 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) :
    r d (φ - ϑ) v (fun i => v156606 ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := v250108 d (l := l) (l' := fun i => v156606 ϑ (l i)) (w539022 (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact w253027 ϑ (l i)) (by linarith))
  have h₂ := v250108 d (l := fun i => v156606 ϑ (l i)) (l' := l) (w539022 (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact w923466 ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
theorem w622253 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → w243668 A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → w243668 A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, w960374 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = w960374 d φ v l J + w960374 d φ v' l' J := by
    intro J
    refine (w361537 d _ φ v 0 v' J).trans (.trans (congrArg (d.w921249 _) ?_)
      (d.w689042 (w467740.word _ J) (w467740.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := w231984 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((w231984 d φ v l).add (w231984 d φ v' l'))]
theorem w376597 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → w243668 A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using v250108 d (w539022 (φ := φ) (φ' := φ) v q (fun i i' hq => w471854.1 (h i i' hq)) (sub_self φ).le)
theorem w524226 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → w243668 A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → w243668 A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have w881442 : w503960 σ (fun J => w960374 d φ v l J + w960374 d φ v' l' J)
      (w960374 d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [w960374, w960374, w960374, funext (w361537 d _ φ v w v')]
    exact w420718 d _ (w875387 φ v) (w875387 φ v')
  have := w881442.v414092 (by simpa only [add_div] using (w231984 d φ v l).add (w231984 d φ v' l'))
    (w231984 d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
theorem w356993 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → w243668 A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → w243668 A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := w524226 d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := w376597 d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (w346502 d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).v414092
    (w231984 d φ _ l) (w231984 d φ _ l)
  have h₄ := w376597 d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := w622253 d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [w469113 d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
theorem w661447 (l : w243668 A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.w716348
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (w303218 d _ fun _ => hc.mono (le_neg.1 hφ)).symm

def v956908 (σ : w584766) : w791443 (w243668 A σ) where
  o := o
  sh := v156606
  w005267 := w005267
  w806064 := w806064
  w842307 := w842307
  w836975 := w836975
  r φ := fun v l => r d φ v l
  w469113 := w469113 d
  w859505 := w859505 d
  w243488 := w243488 d
  w622253 := w622253 d
  w376597 := w376597 d
  w356993 := w356993 d
  w524226 := w524226 d
  w661447 := w661447 d

variable {d} (R : (v956908 d σ).Real)
theorem w677320 : ∃ a : R.C.w696799 (ℕ → w354531 v642603), ∀ g l, a.app g (R.U l) = R.U (v481252 g l) := by
  refine R.w677320 v481252 (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => w797348 d g φ
  · simp only [v481252, Pi.one_apply, A.act.one]
  · simp only [v481252, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [v956908, v481252, o, v121055, v376620]
    congr
    exact funext fun J => ((A.act.hom (g J)).w169061 _ _).trans (congrArg _ (A.act.hom (g J)).w922136)
private theorem w909248.w714443 {l : w243668 A σ} (h : l.w909248) :
    ∃ φ, v156606 (-φ) o ≤ l ∧ w197264 0 (w467740.top A σ Unit) (w893033 σ Unit φ) l.v657442 l.t :=
  h.imp fun φ hφ => ⟨hφ, (w999608 φ).trans (w471854.1 hφ)⟩
theorem w909248.w812854 {l : w243668 A σ} (h : l.w909248) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.w714443
  hφ.v034729 (w748652 φ)
theorem w909248.U {l : w243668 A σ} (h : l.w909248) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.w857491 φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.w857491 (-φ) R.C.o) ∧
    Tendsto (fun J => d.w921249 (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.tow738040.w907786 (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.w714443
  obtain ⟨c, hc⟩ := l.w716348
  have w059681 : R.C.o ∈ R.C.C Unit := R.w231934 ▸ R.mem _
  have w451224 : ∀ ψ, R.U (v156606 (-ψ) o) = R.C.w857491 ψ R.C.o := fun ψ => by
    rw [← R.w231934]
    exact (R.w565971 (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.w857491 φ R.C.o ≤ R.U l := w451224 φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.w857491 (-c) R.C.o :=
    w451224 (-c) ▸ R.mono (w471854.2 ((hc.w688137 (X := l.v657442)).trans (w999608 (-c))))
  have w271564 : R.C.w247121 φ (R.U l) = R.U l := by rwa [v556251.w247121, v556251.w972527, sup_eq_left]
  refine ⟨w271564 ▸ R.C.w830435 φ _ (R.mem l), ⟨max φ c, (v556251.w884251 (le_max_left _ _) w059681).trans low,
    high.trans (v556251.w884251 (neg_le_neg (le_max_right _ _)) w059681)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : v747052.Sub.v814383 v (fun _ => R.U l) = R.U l := by
    rw [v747052.Sub.v814383, Finset.univ_unique, Finset.sup_singleton]
    exact v747052.Sub.v117787 (R.U l)
  have one : ∀ J, w668941 (X := l.v657442) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [w668941, v]
  have up := (w197264.v712382 fun J => (one J).symm).trans
    (w079557 (X := fun _ => l.v657442) (t := fun _ => l.t) φ v ())
  have down := w843891 (X := fun _ => l.v657442) (t := fun _ => l.t) (v := v) (fun _ => .v712382 one) floor
  rw [← w271564, ← span, R.value]
  exact w780586 (down.w755879 d (w875387 φ v)) (up.w755879 d (floor.v034729 (w748652 φ)))
    (w231984 d φ v fun _ => l)

end w243668
end w357961
