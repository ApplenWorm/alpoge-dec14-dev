module

public import P.M69624
public import P.M15592

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961
universe u
open v747052 v747052.Sub w801853

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem w636791 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    v814383 (Matrix.fromCols v v') (Sum.elim U U') = v814383 v U ⊔ v814383 v' U' := by
  rw [v814383, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem w066300 (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    v814383 v (fun i => U i ⊔ U' i) = v814383 v U ⊔ v814383 v U' := by
  rw [w579179, w579179, w579179, w875400]
  exact Sub.v732127 _ _ _

theorem w597600 {v : Matrix ρ κ R} (h : w446596 v) (V : M.Sub Unit) : v814383 v (fun _ => V) = V.pow ρ := by
  have hpi : v361912 (fun _ : κ => V) = V.pow (Unit × κ) :=
    w998530 fun x => by simp only [v089462, v998217, Prod.forall, Unique.forall_iff]
  obtain ⟨s, hs⟩ := h
  rw [w579179, hpi]
  refine w645768 ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩ V
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_unique _)
end v747052.Sub

namespace w791443
variable {T : Type} [Preorder T] {τ : w791443 T}

def w461657 (τ : w791443 T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace w166518
variable (R : τ.w166518) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def v129527 (φ : ℝ) : R.N.tov747052.Sub Unit := R.U (τ.sh (-φ) τ.o)
def v570375 (p : T × ℝ) : R.N.tov747052.Sub Unit := R.U p.1 ⊔ R.v129527 p.2

theorem w760539 (ϑ w769879 : ℝ) (l : T) : R.U (τ.sh w769879 (τ.sh ϑ l)) = R.U (τ.sh (ϑ + w769879) l) :=
  le_antisymm (R.mono (τ.w806064 ϑ w769879 l).1) (R.mono (τ.w806064 ϑ w769879 l).2)

theorem w791040 (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.w842307 l)) (R.mono (τ.w836975 0 le_rfl l))

theorem w107859 (φ ϑ : ℝ) : R.v129527 (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [w760539, v129527, neg_sub, sub_eq_neg_add]

theorem w316881 : Antitone R.v129527 := fun φ φ' h => by
  have := R.mono (τ.w836975 (φ' - φ) (sub_nonneg.2 h) (τ.sh (-φ') τ.o))
  rwa [← w107859, sub_sub_cancel] at this

theorem w025274 (ϑ : ℝ) (p : T × ℝ) : R.v570375 (τ.w461657 ϑ p) = R.U (τ.sh ϑ p.1) ⊔ R.v129527 (p.2 - ϑ) := rfl

theorem w111086 (ϑ : ℝ) : R.v570375 (τ.w461657 ϑ (τ.o, 0)) = R.v129527 (-ϑ) := by
  rw [w025274, zero_sub, v129527, neg_neg, sup_idem]

theorem w056889 : R.v570375 (τ.o, 0) = R.v129527 0 := by
  rw [v570375, v129527, neg_zero, w791040, sup_idem]

theorem w317171 {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (v814383 v (fun i => R.U (l i)) ⊔ (R.v129527 φ).pow ρ) ((R.v129527 φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  rw [← τ.w859505 φ φ' h, ← R.value, ← w597600 (v := 1) (w671664.2 ⟨1, one_mul _⟩),
    ← w636791]
  congr 2
  funext i
  cases i <;> rfl

theorem w221807 {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.v129527 φ).pow ρ) ((R.v129527 φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  simpa [v814383, τ.w469113] using R.w317171 h (0 : Matrix ρ Empty ℤ) Empty.elim

theorem w330168 {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.v129527 φ) (R.v129527 φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [w972527] using R.w221807 (ρ := Unit) h

theorem w525847 (φ φ' : ℝ) : R.N.rel (R.v129527 φ) (R.v129527 φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · rw [R.w330168 h]; exact ENNReal.ofReal_ne_top
  · rw [R.N.w644840 (R.w316881 h)]; exact ENNReal.zero_ne_top

theorem w000566 (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.v129527 φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h : w446596 (Matrix.of fun _ _ : Unit => (1 : ℤ)) := ⟨Matrix.of fun _ _ => 1, by simp [Matrix.mul_apply]⟩
  have w573381 := R.value φ (Matrix.of fun _ _ : Unit => (1 : ℤ)) fun _ => l
  rwa [w597600 h, w972527, w972527] at w573381

theorem w717928 (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (v814383 v fun i => R.v570375 (τ.w461657 ϑ (a i))) ((R.v129527 (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v) (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  rw [← τ.w243488 φ ϑ, ← R.value]
  simp only [w025274, w066300, ← w636791]
  congr 2
  funext i
  cases i
  exacts [rfl, R.w107859 _ _]

theorem w872458 (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.v129527 (φ - ϑ) ≤ R.v570375 (τ.w461657 ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => (R.w316881 (sub_le_sub_right h ϑ)).trans le_sup_right

theorem w141303 (e : w801853 ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.v570375 ∘ τ.w461657 ϑ)) ((R.v129527 (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, w018716, he⟩ := e.v666667.{0}
  have w477261 : ∀ {μ : Type} [Fintype μ] (v : Matrix μ (Unit × Fin n) ℤ), ∃ c : ℝ → ℝ, ∀ ϑ φ,
      R.N.rel ((v361912 fun j => R.v570375 (τ.w461657 ϑ (a j))).map v) ((R.v129527 (φ - ϑ)).pow μ) = ENNReal.ofReal (c φ) :=
    fun v => ⟨_, fun ϑ φ => (congrArg (R.N.rel · _) (w579179 (fun j i => v j ((), i)) _).symm).trans
      (R.w717928 ϑ φ _ a)⟩
  obtain ⟨c, hc⟩ := w477261 (Matrix.fromRows k p)
  obtain ⟨c', hc'⟩ := w477261 k
  refine ⟨fun φ => ENNReal.ofReal (c φ) - ENNReal.ofReal (c' φ), fun ϑ => ?_⟩
  refine (eventually_all.2 fun j => R.w872458 ϑ (a j)).mono fun φ hφ =>
    ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hle : (R.v129527 (φ - ϑ)).pow (Unit × Fin n) ≤ v361912 fun j => R.v570375 (τ.w461657 ϑ (a j)) :=
    fun x hx => v089462.2 fun j => hφ j (v998217.1 hx ((), j))
  have h := R.N.w036450 w018716 hle
  rw [hc, hc'] at h
  rw [he]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans h.symm)

theorem w983117 (ϑ w769879 : ℝ) (e e' : w801853 ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.v570375 ∘ τ.w461657 ϑ)) (e'.eval (R.v570375 ∘ τ.w461657 ϑ)) =
      R.N.rel (e.eval (R.v570375 ∘ τ.w461657 w769879)) (e'.eval (R.v570375 ∘ τ.w461657 w769879)) := by
  classical
  obtain ⟨c, hc⟩ := R.w141303 e
  obtain ⟨c', hc'⟩ := R.w141303 (.w636857 1 e e')
  have key : ∀ ϑ, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.v570375 ∘ τ.w461657 ϑ)) (e'.eval (R.v570375 ∘ τ.w461657 ϑ)) = c φ - c' φ := fun ϑ => by
    filter_upwards [hc ϑ, hc' ϑ, (w801853.w636857 1 e e').w242316 (U := fun _ => R.v570375 ∘ τ.w461657 ϑ)
      (R.w872458 ϑ)] with φ h h' hle
    rw [eval, Sub.w814341] at h' hle
    rw [← h.2, R.N.rel_add hle inf_le_left, h'.2, ENNReal.add_sub_cancel_right h'.1, R.N.w961613]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key w769879)).exists
  rw [h, h']

theorem w709022 (p : T × ℝ) : R.v570375 (τ.w461657 0 p) = R.v570375 p := by
  rw [w025274, w791040, sub_zero, v570375]

def v027228 : v000409 R.N (T × ℝ) where
  U := R.v570375
  o := (τ.o, 0)
  σ := τ.w461657
  isom s _ _ e e' := by
    rw [R.w983117 s 0, show R.v570375 ∘ τ.w461657 0 = R.v570375 from funext R.w709022]
  w005072 s t p := by
    simp only [v570375, w461657, w760539, sub_sub, add_comm s t]
  w871329 := R.w709022
  fin p := by
    rw [w056889]
    refine ⟨ne_top_of_le_ne_top ?_ (by simpa [v570375] using R.N.w168318 (R.U p.1) (R.v129527 0) (R.v129527 p.2) (R.v129527 0)),
      ne_top_of_le_ne_top (R.w525847 0 p.2) (R.N.w895721 _ le_sup_right)⟩
    exact ENNReal.add_ne_top.2 ⟨R.w000566 0 p.1 ▸ ENNReal.ofReal_ne_top, R.w525847 _ _⟩
  chain s hs p := sup_le_sup (R.mono (τ.w836975 s hs _)) (R.w316881 (sub_le_self _ hs))
  w682768 s hs := by rw [w111086, w056889, R.w330168 (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem w278784 (p : T × ℝ) : R.N.w623087 atTop (fun _ => R.v570375 p) fun φ : ℝ => R.v129527 (-φ) := by
  refine w924590.w623087.v281426 ?_ (.v558824 ((eventually_ge_atTop (-p.2)).mono fun φ h => R.w316881 (neg_le.1 h)))
  simpa only [w924590.w623087, w000566, ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.tendsto_ofReal ((τ.w661447 p.1).comp tendsto_neg_atTop_atBot)

theorem w050328 : R.v027228.w333826.w733139 := by
  refine R.v027228.w050328 (fun p => ?_) fun p => .v558824 ((eventually_ge_atTop p.2).mono fun φ h => ?_)
  · simpa only [v027228, w111086] using R.w278784 p
  · simp only [v027228, w111086, neg_neg]
    exact (R.w316881 h).trans le_sup_right

theorem w543586 (φ : ℝ) (ρ : Type) [Fintype ρ] : R.v027228.w333826.w206993 φ ρ = (R.v129527 φ).pow ρ := by
  refine (R.v027228.w543586 φ ρ).trans (congrArg (pow ρ) ?_)
  simp only [v027228, w111086, neg_neg]

theorem w778348 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.v027228.w333826.w907786 (v814383 v (fun i => R.U (l i)) ⊔ (R.v129527 φ).pow ρ) = τ.r φ v l - Fintype.card ρ * φ := by
  set S := v814383 v (fun i => R.U (l i)) ⊔ (R.v129527 φ).pow ρ
  set ψ := max φ 0
  have hφ : φ ≤ ψ := le_max_left _ _
  have h₀ : 0 ≤ ψ := le_max_right _ _
  have hle : (R.v129527 ψ).pow ρ ≤ S ⊓ (R.v129527 0).pow ρ :=
    le_inf ((w671133 (R.w316881 hφ)).trans le_sup_right) (w671133 (R.w316881 h₀))
  have h₁ := (R.w317171 hφ v l).symm.trans (R.N.rel_add hle inf_le_left)
  have h₂ := (R.w221807 h₀).symm.trans (R.N.rel_add hle inf_le_right)
  rw [R.N.w961613] at h₁
  rw [inf_comm S, R.N.w961613, inf_comm] at h₂
  obtain ⟨f₁, f⟩ := ENNReal.add_ne_top.1 (h₁ ▸ ENNReal.ofReal_ne_top)
  obtain ⟨f₂, -⟩ := ENNReal.add_ne_top.1 (h₂ ▸ ENNReal.ofReal_ne_top)
  have e₁ := congrArg ENNReal.toReal h₁
  have e₂ := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add f₁ f, ENNReal.toReal_ofReal
    (add_nonneg (τ.w798958 φ v l) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hφ)))] at e₁
  rw [ENNReal.toReal_add f₂ f, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h₀))] at e₂
  change (R.N.rel S ((R.v570375 (τ.o, 0)).pow ρ)).toReal - (R.N.rel ((R.v570375 (τ.o, 0)).pow ρ) S).toReal = _
  rw [w056889]
  linarith
end w166518
end w791443

end w357961
