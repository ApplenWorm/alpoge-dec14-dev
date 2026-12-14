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

theorem w997806 (u ϑ : ℝ) : 0 < w990057 u ϑ :=
  w113337.w317509 u ϑ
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
  simpa [w113337.w493815] using l.rank
private abbrev v657442 (l : w243668 A σ) : w467740 A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.w456294⟩
private theorem w471854 {l' l : w243668 A σ} : Le l' l ↔ w197264 0 l'.v657442 l'.t l.v657442 l.t := by
  refine exists_congr fun g => and_congr (by simp [w771498]) (eventually_congr (.of_forall
      fun J => ?_))
  rw [v747052.Sub.v750146]
  exact ⟨fun h x hx => ⟨h.1 hx,
    sub_eq_zero.1 (by simpa [v747052.Sub.v205885, v747052.Sub.v860310, w234840, w963817] using h.2 hx)⟩,
    fun h => ⟨fun x hx => (h x hx).1, fun x hx => by
      simp [v747052.Sub.v205885, v747052.Sub.v860310, w234840, w963817, (h x hx).2]⟩⟩
private theorem w716348 (l : w243668 A σ) : ∃ c, w771498 σ c l.t :=
  let ⟨c, h⟩ := l.norm; ⟨c, w727943 h⟩
theorem Le.v419109 (l : w243668 A σ) : Le l l :=
  w471854.2 (.v419109 _ _)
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
  let ⟨c, h⟩ := h; ⟨c, h.mono fun _ w513829 _ _ => w513829 _ _⟩
def v376620 {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.v968609 (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), w027489 (t J) (Real.exp (c * σ.u J))) : w243668 A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => v639631 (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => w807091 _ (word J), rank,
        v376669 norm⟩

theorem w150322 (σ : w584766) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J :=
  ⟨1, w027654 σ _ one_pos⟩
theorem w804050 (σ : w584766) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    w027489 (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) :=
  ⟨0, .of_forall fun _ ⟨⟩ ⟨⟩ => by simp⟩
def v121055 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.v968609 (S J)) : w243668 A σ :=
  v376620 (ι := fun _ => Unit) S (fun _ => 1) h (w150322 σ) (w804050 σ)
def o : w243668 A σ := v121055 (fun _ => ⊤) fun _ => w515103

theorem w568523 (ϑ : ℝ) (l : w243668 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    w027489 (w990057 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := l.norm; ⟨ϑ + c + 1, w771498.smul (w730006 σ ϑ) (w727943 h) 1 one_pos⟩
def v156606 (ϑ : ℝ) (l : w243668 A σ) : w243668 A σ :=
  ⟨l.m, l.S, fun J => w990057 (σ.u J) ϑ • l.t J, l.word, l.rank, w568523 ϑ l⟩
def v481252 (g : ℕ → w354531 v642603) (l : w243668 A σ) : w243668 A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => w450670 _ (l.word J),
      l.rank, l.norm⟩
def w909248 (l : w243668 A σ) : Prop := ∃ φ, v156606 (-φ) o ≤ l

private theorem w660472 (φ : ℝ) :
    w197264 0 (v156606 (-φ) (o : w243668 A σ)).v657442 (v156606 (-φ) o).t (w467740.top A σ Unit) (w893033 σ Unit φ) :=
  .w014386 (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨v747052.Sub.v900321 _, by
    simp only [v156606, o, v121055, v376620]; erw [w744018, w041254, v834731, w808132]; rfl⟩
private theorem w999608 (φ : ℝ) :
    w197264 0 (w467740.top A σ Unit) (w893033 σ Unit φ) (v156606 (-φ) (o : w243668 A σ)).v657442 (v156606 (-φ) o).t :=
  .w014386 (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, v747052.Sub.v900321 _, w216599 _ (w223589 ℚ (Fintype.equivFin Unit)) (fun _ => if_pos
        (Equiv.apply_symm_apply _ _))
      (fun _ _ h => if_neg fun h' => h ((Equiv.eq_symm_apply _).2 h')) x⟩, by
      simp only [v156606, o, v121055, v376620]; erw [w808132, w744018, w041254, v834731]; simp
          [Function.comp_def]⟩
section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def w048506 (ρ : Type) [Fintype ρ] (l : κ → w243668 A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m
    J)) ⊕ ρ) :=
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
  unfold w960374 w907786 w048506 w966182 w247121 w002935 w270753 w668941
  congr!
  congr 1; ext a p; simp [w996693]
private theorem w231984 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) :
    Tendsto (fun J => w960374 d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => (w716348 (l i)).choose
  unfold r; rw [add_sub_cancel_left]; simp only [w107346]
  exact w963898 d (w268176 φ v) (w204033 v (fun i => (w716348 (l i)).choose_spec.mono
    ((hC i).trans (le_max_left _ (-φ)))) (neg_le.2 (le_max_right _ _)))
private theorem v250108 {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → w243668 A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → w243668 A σ} (h : w197264 a (w127307 ρ fun i => (l' i).v657442) (w247121 φ' v' fun
        i => (l' i).t)
      (w127307 ρ fun i => (l i).v657442) (w247121 φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  have := h.v414092 d (w875387 φ' v') (w231984 d φ' v' l') (w231984 d φ v l)
  linarith
theorem w407785 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) :
    Tendsto (fun J => d.w921249 (w048506 ρ l J) (w966182 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [w107346] using w231984 d φ v l
theorem w797348 (g : ℕ → w354531 v642603) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) :
    r d φ v (fun i => v481252 g (l i)) = r d φ v l := by
  unfold r; congr 2; funext J; congr 1
  rw [← d.w605089 (g J) (w764861 l J)]
  congr 1
  simp only [w048506, v481252, w550236, v747052.Hom.w077665, v747052.Hom.w922136]
  rw [← Finset.inf_univ_eq_iInf, v747052.Hom.w801567]
  simp only [Function.comp_def, Finset.inf_univ_eq_iInf]
  exact congrArg (v747052.Sub.w530411 · ⊤) (iInf_congr fun i => ((A.act.hom (g J)).w884161 _ _).symm)
end Family

theorem w342038 {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * w894435 (m J) / σ.u J) σ.𝒰 (𝓝 0) :=
  w780586 (f := fun _ => 0) (fun ε hε => (w580555 σ).mono fun J w513829 =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (w075866 _)) (mul_pos hε w513829).le) (w493815.w374935
        h) (by simp)
private theorem w253027 (ϑ : ℝ) (l : w243668 A σ) : w197264 ϑ (v156606 ϑ l).v657442 (v156606 ϑ l).t l.v657442 l.t :=
  .v464556 (w730006 σ ϑ) fun _ => rfl
private theorem w923466 (ϑ : ℝ) (l : w243668 A σ) : w197264 (-ϑ) l.v657442 l.t (v156606 ϑ l).v657442 (v156606 ϑ l).t :=
  .v464556 (w153428 σ ϑ) fun _ => (inv_smul_smul₀ (w317509 _ _).ne' _).symm
variable (d : v622112 A)
theorem w005267 (ϑ : ℝ) : Monotone (v156606 ϑ : w243668 A σ → w243668 A σ) :=
  fun _ _ h => w471854.2 ((w471854.1 h).smul fun J => w990057 (σ.u J) ϑ)
theorem w806064 (ϑ w769879 : ℝ) (l : w243668 A σ) : v156606 w769879 (v156606 ϑ l) ≤ v156606 (ϑ + w769879) l ∧ v156606 (ϑ + w769879) l ≤ v156606 w769879
    (v156606 ϑ l) :=
  ⟨w471854.2 ((((w253027 w769879 _).trans' (w253027 ϑ l)).trans' (w923466 _ l)).mono (by linarith)),
    w471854.2 ((((w253027 _ l).trans' (w923466 ϑ l)).trans' (w923466 w769879 _)).mono (by linarith))⟩
theorem w842307 (l : w243668 A σ) : v156606 0 l ≤ l :=
  w471854.2 (w253027 0 l)
theorem w836975 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : w243668 A σ) : l ≤ v156606 ϑ l :=
  w471854.2 ((w923466 ϑ l).mono (by linarith))
private theorem w303218 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ
    → w243668 A σ}
    (h : ∀ i, w771498 σ (-φ) (l i).t) : r d φ v l = 0 := by
  have h1 := (w268176 φ v).v414092 d (w748652 φ) (w409249 d φ)
      (w231984 d φ v l)
  have h2 := (w204033 v h (neg_neg φ).le).v414092 d (w875387 φ v) (w231984 d φ v l)
    (w409249 d _)
  linarith
theorem w469113 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ →
    w243668 A σ) :
    r d φ v l = 0 :=
  w303218 d v isEmptyElim
theorem w859505 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v :
    Matrix ρ κ ℤ)
    (l : κ → w243668 A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ =>
        v156606 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h1, h2⟩ := w062427 (X := fun i => (Sum.elim l (fun _ => v156606 (-φ) o) i).v657442)
    (t := fun i => (Sum.elim l (fun _ => v156606 (-φ) o) i).t) h v (fun _ => w660472 φ) fun _ =>
        w999608 φ
  linarith [v250108 d (l := l) h1, v250108 d (l' := l) h2]
theorem w243488 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ →
    w243668 A σ) :
    r d (φ - ϑ) v (fun i => v156606 ϑ (l i)) = r d φ v l := by
  linarith [v250108 d (l := l)
    (w843891 (fun i => ((w253027 ϑ (l i)).w668941 (v · i)).trans
      (w079557 (X := fun i => (l i).v657442) (t := fun i => (l i).t) φ v i))
      (((w088014 φ (φ - ϑ)).mono (by linarith)).trans (w268176 φ v))),
    v250108 d (l' := l)
    (w843891 (fun i => ((w923466 ϑ (l i)).w668941 (v · i)).trans
      (w079557 (X := fun i => (v156606 ϑ (l i)).v657442) (t := fun i => (v156606 ϑ (l i)).t) (φ - ϑ) v i))
      (((w088014 (φ - ϑ) φ).mono (by linarith)).trans (w268176 (φ - ϑ) v)))]
theorem w622253 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → w243668 A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → w243668 A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have z : ∀ (Y : κ' → w467740 A σ) s J, Matrix.fromCols (w002935 (X := Y) (0 : Matrix ρ κ' ℤ) s J) (0 :
      Matrix ρ ρ' ℚ) = 0 := fun _ _ _ => by
    ext _ (_ | _) <;> simp [w002935, w270753, w668941]
  have e : ∀ J, w960374 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J =
      w960374 d φ v l J + w960374 d φ v' l' J := fun J => by
    unfold w960374; rw [w361537]; simp only [z]
    exact d.w689042 (w467740.word _ J) (w467740.word _ J) _ _
  have := tendsto_nhds_unique (w231984 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l'))
    (((w231984 d φ v l).add (w231984 d φ v' l')).congr fun J => by rw [e, add_div])
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
theorem w376597 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → w243668 A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → w243668 A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using v250108 d (w539022 v q (fun i i' hq => w471854.1 (h i i' hq)) (sub_self φ).le)
theorem w524226 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → w243668 A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → w243668 A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have := (w420718 d (X := w127307 ρ fun i => (l i).v657442) (X' := w127307 ρ' fun i => (l' i).v657442)
    (fun J => Matrix.fromCols (w002935 w (fun i => (l' i).t) J) 0) (w875387 φ v) (w875387 φ
        v')).v414092
    (((w231984 d φ v l).add (w231984 d φ v' l')).congr fun J => by rw [add_div])
    ((w231984 d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')).congr fun J => by
      unfold w960374; rw [w361537]; rfl)
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
private theorem w669046 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {p p' : Matrix ρ ρ ℤ}
    (hp : p * p' = 1) (det : p.det = 1) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w243668 A σ) :
    r d φ (p * v) l ≤ r d φ v l := by
  have := (w346502 d φ hp det v).v414092 (w231984 d φ (p * v) l)
      (w231984 d φ v l)
  linarith
theorem w356993 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ)
    (v : Matrix ρ κ ℤ)
    (l : κ → w243668 A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  have t := w524226 d φ (0 : Matrix ρ Empty ℤ) Empty.elim v (p * v) l
  have m := w376597 d φ (Matrix.fromBlocks v 0 (p * v) (0 : Matrix ρ' Empty ℤ)) (Sum.elim l
      Empty.elim)
    (Matrix.fromBlocks 0 1 0 0) (Sum.elim Empty.elim l) (by rintro (a | a) (b | b) h <;> simp_all
        [Matrix.one_apply])
  have e := w669046 d (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp [Matrix.det_fromBlocks_zero₁₂]) φ
    (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l Empty.elim)
  simp [Matrix.fromBlocks_multiply, w622253, w469113] at t m e
  linarith
theorem w661447 (l : w243668 A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) :=
  let ⟨c, hc⟩ := w716348 l
  tendsto_const_nhds.congr' ((eventually_le_atBot (-c)).mono fun φ h =>
    (w303218 d _ fun _ => hc.mono (by linarith)).symm)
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
  exact R.w677320 v481252 (fun l => .of_eq (by cases l; simp [v481252, A.act.one]))
    (fun g h l => .of_eq (by cases l; simp [v481252, A.act.mul] <;> rfl)) (fun g => .of_eq (by
      simp only [v481252, o, v121055, v376620]; congr 1; funext J
      exact ((A.act.hom (g J)).w169061 _ _).trans (congrArg _ (A.act.hom (g J)).w922136)))
    (fun _ _ _ => .rfl) fun g φ _ _ _ _ => w797348 d g φ
private theorem w909248.w714443 {l : w243668 A σ} (h : l.w909248) :
    ∃ φ, v156606 (-φ) o ≤ l ∧ w197264 0 (w467740.top A σ Unit) (w893033 σ Unit φ) l.v657442 l.t :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ, (w999608 φ).trans (w471854.1 hφ)⟩
theorem w909248.w812854 {l : w243668 A σ} (h : l.w909248) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨_, _, h⟩ := h.w714443; h.v034729 (w748652 _)
theorem w909248.U {l : w243668 A σ} (h : l.w909248) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.w857491 φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.w857491 (-φ) R.C.o) ∧
    Tendsto (fun J => d.w921249 (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.tow738040.w907786 (R.U l))) := by
  obtain ⟨φ, hφ, hb⟩ := h.w714443
  obtain ⟨c, hc⟩ := w716348 l
  have w510724 : ∀ ϑ l, R.U (v156606 ϑ l) = R.C.w857491 (-ϑ) (R.U l) := R.w565971
  have uo : R.U o = R.C.o := R.w231934
  have om : R.C.o ∈ R.C.L Unit := v747052.Sub.w972527 R.C.o ▸ R.C.w217317 Unit
  have lo : R.C.w857491 φ R.C.o ≤ R.U l := by simpa [w510724, uo] using R.mono hφ
  have hi : R.U l ≤ R.C.w857491 (-c) R.C.o := by
    simpa [w510724, uo] using R.mono (w471854.2 ((w771498.w688137 (X := l.v657442) hc).trans
        (w999608 (-c))))
  have sp : v747052.Sub.v814383 (fun _ _ : Unit => (1 : ℤ)) (fun _ => R.U l) = R.U l := by
    simp [v747052.Sub.v814383, v747052.Sub.v345744]
    convert v747052.Sub.v117787 (R.U l); ext ⟨⟩ ⟨⟩; simp
  have w107972 : _ = r d φ _ (fun _ => l) - _ := R.value φ (fun _ _ : Unit => (1 : ℤ)) _
  simp only [sp] at w107972
  rw [show R.C.w247121 φ (R.U l) = R.U l from sup_eq_left.2 (by rwa [v747052.Sub.w972527])] at w107972
  refine ⟨(v556251.w440715 (R.mem l)).2 (ne_top_of_le_ne_top
    (R.C.fin _ (v556251.w366062 φ om)).2 (R.C.tow924590.w895721 _ lo)),
    ⟨max φ c, (v556251.w884251 (le_max_left _ _) (R.C.w455080 _ om)).trans lo,
    hi.trans (v556251.w884251 (neg_le_neg (le_max_right _ _)) (R.C.w455080 _ om))⟩, ?_⟩
  rw [w107972]
  exact w780586 ((w843891 (fun _ => w197264.v712382 fun J => by ext ⟨⟩; simp [w668941])
      hb).w755879 d
    (w875387 φ (fun _ _ : Unit => (1 : ℤ)))) (((w197264.v712382 fun J => by ext ⟨⟩; simp [w668941]).trans
      (w079557 (X := fun _ : Unit => l.v657442) (t := fun _ => l.t) φ (fun _ _ => 1) ())).w755879 d
        (hb.v034729 (w748652 φ))) (w231984 d φ _ fun _ => l)
end w243668
end w357961
