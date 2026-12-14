import P.M04329

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w319562

variable {p : ℕ}

def w549720 : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem w504431 : w549720 false = 0 := rfl

@[simp] theorem w337138 : w549720 true = 1 := rfl

theorem v719382 {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • v663444 (w549720 k) : w617383 p m) = v663444 (w549720 l) := by
  cases l <;> simp

theorem w281114 {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => w357546 ι (v663444 (w549720 k) : w617383 p m)) l
      (w357546 ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • v663444 (w549720 k) : w617383 p m)) =
      w523928 (w357546 ι (v663444 0 : w617383 p m)) (w357546 ι (v663444 1 : w617383 p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [w523928, Function.update]

theorem w729520 [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    w369767 (fun ω b => w523928 (w357546 ι (v663444 0 : w617383 p m)) (w357546 ι (v663444 1 : w617383 p m)) 0 b ω) := by
  have h := (w536483 (ι := ι) (1 : w234091 p m) 2).comp
    (w080701.w546029 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [w523928, w080701.v099498, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w451860 (S : w911996 D) {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ) {u : w617383 p m}
    (hu : w820074 u) : S.w966821 γ lam ι (v657442 u) = S.G γ (m + 1) (m + 1) (w357546 ι u) := by
  rw [show v657442 u = v642264 u (m + 1) from (w103036 u).symm, S.w530185 (w616680 _ _), S.w930692 hγ hu le_rfl]

end w319562

open w319562 in
theorem w524817 : w319562 := by
  intro w523955 hz p _ _ W _ D S U lam m hU hI ok o ho ξ w005195 ι w920358 hξ w474137 w418967 w578199 hunif
  classical
  have w713276 : ∀ a b, w573943 p a ι 1 ≠ w573943 p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := w357546 ι (v663444 1 : w617383 p m)
  have w660618 : w080701.w369767 w920358 := by
    have := (w080701.w834876.1 hunif).1 false
    convert this using 1
    funext ω
    simp [w523928]
  obtain ⟨I, hI1, w115432⟩ := w578199
  obtain ⟨h, w994600, hh⟩ := w080701.conj (Z := w357546 ι (v663444 0 : w617383 p m)) (Z' := w920358) (I := insert (w573943 p m ι 0) I)
    (w108994 (Finset.mem_insert_self _ _)) (w115432.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (w080701.w063112.w664926 (w308142 w884232) w660618)
  have w110546 : Disjoint ({w573943 p m ι 1} : Finset v642603) (insert (w573943 p m ι 0) I) := by
    simp [hI1, w713276]
  have hX : w080701.w205776 h X = X :=
    w080701.Renaming.w238273 w994600 w110546.symm (w108994 (Finset.mem_singleton_self _))
  obtain ⟨N, hN, w974735, hdn⟩ := hξ.1.2 ι w549720 true (fun k => if k = true then 1 else 0) (by simp)
  rw [w281114] at hN
  have hM := w523955 p W (m + 1) (S.v248192 (w868153 U) (m + 1)) ξ _ true N h (w729520 ι)
    (fun a => (S.w870895 ok.pf ok.le).w163620 _ a h (w729520 ι)) (fun w a hw => hξ.2.w163620 _ w a h (w729520 ι) hw) hN
  have heq : (fun α => w080701.w205776 h (w523928 (w357546 ι (v663444 0 : w617383 p m)) X 0 α)) = w523928 w920358 X 0 := by
    funext b ω
    cases b
    · simpa [w523928] using congrFun hh ω
    · simpa [w523928] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨w816164.map (W.w610832 h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [w974735, v719382, w337138, w451860 S ok.pf lam ι w884232,
      (S.w907751 ok.pf le_rfl).eqv h _ (w308142 w884232)]
    exact congrArg _ hX
  · change h • N.w807418 = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ w994600 w110546
  have w773217 : w080701.w369767 fun ω => w080701.v040221 p (o + 1) (X ω) := by
    have := (w080701.w834876.1 (w095198 hunif (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [w523928] using this
  obtain ⟨h', w090667, hh'⟩ := w080701.conj (Z := w357546 ι (v663444 1 : w617383 p o)) (Z' := fun ω => w080701.v040221 p (o + 1) (X ω))
    (I := {w573943 p o ι 1, w573943 p m ι 1}) (w108994 (by simp))
    (fun x y hxy => congrArg (w080701.v040221 p (o + 1)) (w108994 (I := {w573943 p o ι 1, w573943 p m ι 1}) (by simp) hxy))
    (w080701.w063112.w664926 (w308142 w884232) w773217)
  have w469865 : Disjoint ({w573943 p o ι 0} : Finset v642603) {w573943 p o ι 1, w573943 p m ι 1} := by
    simp [fun a b => (w713276 a b).symm]
  have w076856 : w080701.w205776 h' (w357546 ι (v663444 0 : w617383 p o)) = w357546 ι (v663444 0 : w617383 p o) :=
    w080701.Renaming.w238273 w090667 w469865.symm (w108994 (Finset.mem_singleton_self _))
  obtain ⟨N', hN', w821551, w719802⟩ := w474137.1.2 ι w549720 false (fun k => if k = false then 1 else 0) (by simp)
  rw [w281114] at hN'
  have hM' := w523955 p W (o + 1) (S.v248192 (w868153 U) (o + 1)) w005195 _ false N' h' (w729520 ι)
    (fun a => (S.w870895 ok.pf ok.le).w163620 _ a h' (w729520 ι))
    (fun w a hw => w474137.2.w163620 _ w a h' (w729520 ι) hw) hN'
  have heq' : (fun α => w080701.w205776 h' (w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0 α)) =
      fun b ω => w080701.v040221 p (o + 1) (w523928 w920358 X 0 b ω) := by
    funext b ω
    cases b
    · simpa [w523928] using (congrFun w076856 ω).trans (congrFun w418967 ω).symm
    · simpa [w523928] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨w816164.map (W.w610832 h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [w821551, v719382, w504431, w451860 S ok.pf lam ι w884232,
      (S.w907751 ok.pf le_rfl).eqv h' _ (w308142 w884232), w076856]
  · change h' • N'.w807418 = _
    rw [w719802]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ w090667 w469865

end w439130.w906888.w565755
