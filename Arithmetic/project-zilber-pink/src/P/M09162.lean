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

theorem w636791 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit)
    (U' : κ' → M.Sub Unit) :
    v814383 (Matrix.fromCols v v') (Sum.elim U U') = v814383 v U ⊔ v814383 v' U' := by
  simp only [v814383, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem w066300 (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    v814383 v (fun i => U i ⊔ U' i) = v814383 v U ⊔ v814383 v U' := by
  simp only [v814383, v345744, v732127]
  rw [← Finset.sup_sup]
  rfl

theorem w597600 {v : Matrix ρ κ R} (h : w446596 v) (V : M.Sub Unit) : v814383 v (fun _ => V) =
    V.pow ρ := by
  have e : Sub.v361912 (fun _ : κ => V) = V.pow (Unit × κ) := w998530 fun x => by
    rw [v089462, v998217, Prod.forall]
    exact ⟨fun hx _ j => hx j, fun hx j => hx () j⟩
  obtain ⟨s, hs⟩ := h
  rw [w579179, e]
  refine w645768 ⟨fun q j => s q.2 j, fun j j' => ?_⟩ V
  simp [← hs j j', Fintype.sum_prod_type, HMul.hMul, dotProduct]

private theorem w350081 (v : Matrix ρ κ R) (V : M.Sub Unit) : v814383 v (fun _ => V) ≤ V.pow ρ :=
  Finset.sup_le fun i _ => by
    have h := w458927 (M := M) (Matrix.of fun j (_ : Unit) => v j i) V
    rwa [w972527] at h

private theorem w437880 {α β γ δ : Type} (f : γ → δ) (g : α → γ) (h : β → γ) :
    (fun i => f (Sum.elim g h i)) = Sum.elim (fun i => f (g i)) fun i => f (h i) := by
  funext i
  cases i <;> rfl

private theorem w933829 [DecidableEq ρ] : w446596 (1 : Matrix ρ ρ R) :=
  ⟨1, fun j j' => by by_cases h : j = j' <;> simp [h]⟩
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
  rw [R.w760539, neg_add_eq_sub, ← neg_sub φ ϑ]; rfl

theorem w316881 : Antitone R.v129527 := fun φ φ' h => by
  rw [← sub_sub_cancel φ' φ, R.w107859]
  exact R.mono (τ.w836975 _ (sub_nonneg.2 h) _)

theorem w025274 (ϑ : ℝ) (p : T × ℝ) : R.v570375 (τ.w461657 ϑ p) =
    R.U (τ.sh ϑ p.1) ⊔ R.v129527 (p.2 - ϑ) := rfl

theorem w111086 (ϑ : ℝ) : R.v570375 (τ.w461657 ϑ (τ.o, 0)) = R.v129527 (-ϑ) := by
  simp [v570375, w461657, v129527]

theorem w056889 : R.v570375 (τ.o, 0) = R.v129527 0 := by
  simp [v570375, v129527, w791040]

theorem w317171 {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (v814383 v (fun i => R.U (l i)) ⊔ (R.v129527 φ).pow ρ) ((R.v129527 φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  have w573381 := R.value φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => τ.sh (-φ) τ.o)
  rwa [τ.w859505 φ φ' h v l, w437880, w636791, w597600 w933829] at w573381

theorem w221807 {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.v129527 φ).pow ρ) ((R.v129527 φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  have h' := R.w317171 h (0 : Matrix ρ Empty ℤ) Empty.elim
  rwa [τ.w469113, zero_add, v814383, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq] at h'

theorem w330168 {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.v129527 φ) (R.v129527 φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [w972527] using R.w221807 (ρ := Unit) h

theorem w525847 (φ φ' : ℝ) : R.N.rel (R.v129527 φ) (R.v129527 φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · simp [R.w330168 h]
  · simp [R.N.w644840 (R.w316881 h)]

theorem w000566 (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.v129527 φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h := R.value φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l
  have ho : w446596 (fun _ _ : Unit => (1 : ℤ)) := ⟨1, fun _ _ => by
    simp [HMul.hMul, dotProduct]
    rfl⟩
  rwa [w597600 ho, w972527, w972527] at h

theorem w717928 (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (v814383 v fun i => R.v570375 (τ.w461657 ϑ (a i))) ((R.v129527 (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v)
          (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  have w573381 := R.value (φ - ϑ) (Matrix.fromCols v v)
    fun i => τ.sh ϑ (Sum.elim (fun i => (a i).1) (fun i => τ.sh (-(a i).2) τ.o) i)
  rw [τ.w243488, w437880 (fun x => R.U (τ.sh ϑ x)), w636791, ← w066300] at w573381
  simp only [← R.w107859] at w573381
  exact w573381

theorem w872458 (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.v129527 (φ - ϑ) ≤ R.v570375 (τ.w461657 ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => le_sup_of_le_right
      (R.w316881 (sub_le_sub_right h ϑ))

private theorem w133598 (ϑ φ : ℝ) {μ ν : Type} [Fintype μ] [Fintype ν]
    (t : Matrix μ (Unit × ν) ℤ)
    (a : ν → T × ℝ) :
        R.N.rel ((Sub.v361912 fun j => R.v570375 (τ.w461657 ϑ (a j))).map t) ((R.v129527 (φ - ϑ)).pow μ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols (fun j i => t j ((), i)) fun j i => t j ((), i))
        (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) :=
  w579179 (M := R.N.tov747052) (fun j i => t j ((), i)) _ ▸ R.w717928 ϑ φ _ a

theorem w141303 (e : w801853 ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.v570375 ∘ τ.w461657 ϑ)) ((R.v129527 (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, hkp, he⟩ := e.v666667
  constructor
  intro ϑ
  filter_upwards [eventually_all.2 fun j => R.w872458 ϑ (a j)] with φ hφ
  have hV : (R.v129527 (φ - ϑ)).pow (Unit × Fin n) ≤ Sub.v361912 fun j => R.v570375 (τ.w461657 ϑ (a j)) :=
    fun x hx => v089462.2 fun j => hφ j (v998217.1 hx ((), j))
  have h := R.N.w036450 hkp hV
  rw [w133598 R, w133598 R] at h
  rw [he]
  exact ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top,
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (h.trans (add_comm _ _)).symm⟩

theorem w983117 (ϑ w769879 : ℝ) (e e' : w801853 ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.v570375 ∘ τ.w461657 ϑ)) (e'.eval (R.v570375 ∘ τ.w461657 ϑ)) =
      R.N.rel (e.eval (R.v570375 ∘ τ.w461657 w769879)) (e'.eval (R.v570375 ∘ τ.w461657 w769879)) := by
  classical
  obtain ⟨c, hc⟩ := R.w141303 e
  obtain ⟨d, hd⟩ := R.w141303 (.w636857 1 e e')
  have key : ∀ s, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.v570375 ∘ τ.w461657 s)) (e'.eval (R.v570375 ∘ τ.w461657 s)) = c φ - d φ :=
          fun s => by
    filter_upwards [hc s, hd s, w801853.w242316 (V := fun φ => R.v129527 (φ - s))
      (U := fun _ => R.v570375 ∘ τ.w461657 s) (fun p => R.w872458 s p) (.w636857 1 e e')]
      with φ hc' hd' hle
    simp only [w801853.eval, w814341] at hd' hle
    have h := R.N.rel_add hle inf_le_left
    rw [hc'.2, hd'.2] at h
    rw [← R.N.w961613, ENNReal.eq_sub_of_add_eq hd'.1 h.symm]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key w769879)).exists
  rw [h, h']

theorem w709022 (p : T × ℝ) : R.v570375 (τ.w461657 0 p) = R.v570375 p := by
  rw [R.w025274, R.w791040, sub_zero]
  rfl

def v027228 : v000409 R.N (T × ℝ) where
  U := R.v570375
  o := (τ.o, 0)
  σ := τ.w461657
  isom s _ _ e e' := by
    simpa only [Function.comp_def, R.w709022] using R.w983117 s 0 e e'
  w005072 s t p := by
    simp only [v570375, w461657, R.w760539, sub_sub, add_comm t s]
  w871329 := R.w709022
  fin p := by
    rw [R.w056889, v570375]
    refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, R.w525847 p.2 0⟩)
      (by simpa only [sup_idem] using R.N.w168318 (R.U p.1) (R.v129527 0) (R.v129527 p.2) (R.v129527 0)),
      ne_top_of_le_ne_top (R.w525847 0 p.2) (R.N.w895721 _ le_sup_right)⟩
    rw [R.w000566]; exact ENNReal.ofReal_ne_top
  chain s hs p := sup_le_sup (R.mono (τ.w836975 s hs p.1)) (R.w316881 (sub_le_self _ hs))
  w682768 s hs := by
    rw [R.w111086, R.w056889, R.w330168 (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem w278784 (p : T × ℝ) : R.N.w623087 atTop (fun _ => R.v570375 p) fun φ : ℝ => R.v129527 (-φ) := by
  refine w924590.w623087.w848808
      (f := fun φ => ENNReal.ofReal (τ.r (-φ) (fun _ _ : Unit => 1) fun _ => p.1)) ?_ ?_
  · simpa [Function.comp_def] using (ENNReal.tendsto_ofReal (τ.w661447 p.1)).comp
      tendsto_neg_atTop_atBot
  · filter_upwards [eventually_ge_atTop (-p.2)] with φ h
    have h' := R.N.w168318 (R.U p.1) (R.v129527 (-φ)) (R.v129527 p.2) (R.v129527 (-φ))
    rwa [sup_idem, R.N.w644840 (R.w316881 (show -φ ≤ p.2 by linarith)), add_zero, R.w000566] at h'

theorem w050328 : R.v027228.w333826.w733139 := by
  refine R.v027228.w050328 (fun p => (R.w278784 p).mono (.of_forall fun _ => le_rfl)
    (.of_forall fun φ => (R.w111086 φ).ge)) fun p => w924590.w623087.v558824 ?_
  filter_upwards [eventually_ge_atTop p.2] with φ h
  exact (R.w111086 _).trans_le (le_sup_of_le_right ((neg_neg φ).symm ▸ R.w316881 h))

theorem w543586 (φ : ℝ) (ρ : Type) [Fintype ρ] : R.v027228.w333826.w206993 φ ρ = (R.v129527 φ).pow ρ := by
  rw [v000409.w543586]
  exact congrArg _ ((R.w111086 _).trans (by rw [neg_neg]))

theorem w778348 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.v027228.w333826.w907786 (v814383 v (fun i => R.U (l i)) ⊔ (R.v129527 φ).pow ρ) =
        τ.r φ v l - Fintype.card ρ * φ := by
  classical
  have hO : R.v570375 (τ.sh (-φ) τ.o, φ) = R.v129527 φ := sup_idem _
  have hA : v814383 v (fun i => R.U (l i)) ⊔ (R.v129527 φ).pow ρ ∈ R.v027228.w333826.L ρ := by
    have e := w636791 (M := R.N.tov747052) v (1 : Matrix ρ ρ ℤ) (fun i => R.U (l i) ⊔ R.v129527 φ)
        fun _ => R.v129527 φ
    rw [w597600 w933829, w066300, sup_assoc, sup_eq_right.2 (w350081 v _)]
        at e
    rw [← e]
    exact R.v027228.w333826.w119062 (w611291 v)
      (Sum.rec (fun i => R.v027228.gen.1 (l i, φ)) fun _ => hO ▸ R.v027228.gen.1 _)
  have hB : (R.v129527 φ).pow ρ ∈ R.v027228.w333826.L ρ := by
    rw [← R.w543586]; exact (R.v027228.w333826.shift (-φ) ρ ⟨_, R.v027228.w333826.w217317 ρ⟩).2
  have w847921 : R.v027228.w333826.w907786 ((R.v129527 φ).pow ρ) = -φ * Fintype.card ρ := by
    rw [← R.w543586, w738040.w206993, w738040.w645241, w738040.w464316, zero_add]
  have h := w738040.w585891 ⟨_, hA⟩ ⟨_, hB⟩
  dsimp only at h
  erw [R.w317171 le_rfl, R.N.w644840 le_sup_right, sub_self, mul_zero, add_zero,
    ENNReal.toReal_ofReal (τ.w798958 φ v l), ENNReal.toReal_zero, w847921] at h
  linear_combination (norm := ring1!) h
end w166518
end w791443

end w357961
