module

public import P.M66060
public import P.M10266
public import P.M92601
public import P.M68406
public import P.M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w827452.w034946

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w027627 {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (w047857.w786356 (r := r) s) := by
  have hu : IsUnit (w047857.w846005 r s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp [w047857.w846005]
    · intro i l hli
      simp [w047857.w846005, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]
  have hs : Function.Surjective (w047857.w846005 r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 hu
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem w519637 {K : Type} [Field K] (W : w058570 K) (B : Fin (0 + 1) → w036615) (ϱ : ℝ≥0)
    (y : W.M.F) : w920300.v493898.w444045 W B ϱ y = w920300.v493898.v815277 W (B 0) ϱ y := by
  first | rfl | simp [w920300.v493898.w444045, List.finRange_succ] | simp [w920300.v493898.w444045]

def w154686 (κ : Type) (r : ℕ) (D γ : Type) : (κ × Fin (r + 1) → D → γ) ≃ (Fin 1 × κ → Fin (r + 1) × D → γ) where
  toFun f x w526082 := f (x.2, w526082.1) w526082.2
  invFun g ν j := g (0, ν.1) (ν.2, j)
  left_inv f := rfl
  right_inv g := by
    funext x w526082
    rcases x with ⟨a, k⟩
    rw [Fin.fin_one_eq_zero a]

theorem w852830 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (w339513 : q₃ = q₂ * m)
    (hcard : (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) ≤ S) (w619423 : w524132 ω S n q₂)
    (w229122 : w323743 ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ)
    (Z : κ × Fin (r + 1) → w131897 → w778835 w.D q₂) (U : κ × Fin (r + 1) → w131897 → w778835 w.D m)
    (hZU : w369767 (v908891 (fun o ν => Z ν o) fun o ν => U ν o)) (w760178 : w036615) (w421561 : w760178.Is fun o ν => U ν o)
    (hoff : w760178.w490609 fun o ν => Z ν o) {P : Nat.Primes} (hP : P ∈ ω.S)
    (F₀ : κ × Fin (r + 1) → w131897 → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → w131897 → w.D → Fin (q₂ / (P : ℕ) ^ n))
    (w133356 : w369767 (v908891 (v908891 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, v780494 (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, w883580.w849085 n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (w033741 : (ϱ : ℝ) ≤ S) (w041845 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → w778835 w.D m) → ZMod ((P : ℕ) ^ n)) :
    dist (v815277 (w.A.res P) w760178 ϱ (w.v886128.v896483 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
        (fun (ν : κ × Fin (r + 1) × w.D) o =>
          w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)))
      (w.v886128.v896483 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1)) ≤
      6 * S ^ (-13 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.pos.ne'⟩
  haveI := (w.core P).dense
  let w735378 : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (w027627 r (v : ZMod ((P : ℕ) ^ n)))
  let w816339 : (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f w526082 => w735378 (fun l => f (l, w526082.2)) w526082.1
      invFun := fun f w526082 => w735378.symm (fun l => f (l, w526082.2)) w526082.1
      left_inv := fun f => by funext w526082; simp
      right_inv := fun f => by funext w526082; simp }
  let w686077 : (κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) ≃ (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f ν => w735378 (fun l => f (ν.1, l) ν.2.2) ν.2.1
      invFun := fun g ν j => w735378.symm (fun i => g (ν.1, i, j)) ν.2
      left_inv := fun f => by funext ν j; simp
      right_inv := fun g => by funext ν; simp }
  let Ψ : (κ × Fin (r + 1) → w778835 w.D m) → κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) := fun t ν => ψ ν t
  let e : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) ≃ κ × Fin (r + 1) × w.D :=
    { toFun := fun i => (i.1.2, i.2.1, i.2.2)
      invFun := fun ν => ((0, ν.1), (ν.2.1, ν.2.2))
      left_inv := by
        rintro ⟨⟨a, k⟩, l, j⟩
        rw [Fin.fin_one_eq_zero a]
      right_inv := fun _ => rfl }
  let X : Fin (0 + 1) × κ → w131897 → Fin (r + 1) × w.D → ZMod q₂ := fun x o w526082 => Z (x.2, w526082.1) o w526082.2
  let T : w131897 → (κ × Fin (r + 1) → w778835 w.D m) := fun o ν => U ν o
  let w730715 : Fin (0 + 1) × κ → w131897 → Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) :=
    fun x o w526082 => F₀ (x.2, w526082.1) o w526082.2
  let Q' : Fin (0 + 1) × κ → w131897 → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n) :=
    fun x o w526082 => Q (x.2, w526082.1) o w526082.2
  let A' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ℕ → ℝ → ℝ≥0 := fun i => A i.1.2 i.2.1
  let φ' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → (κ × Fin (r + 1) → w778835 w.D m) →
      ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n)) →
      (Fin (0 + 1) × κ → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n) :=
    fun i t _ _ => ψ (e i) t
  have w420806 : Loc T := hZU.1.comp Prod.snd
  have hU' : w369767 (v908891 (fun o x => X x o) T) := by
    have h := w063112.w523873 hZU ((w154686 κ r w.D (ZMod q₂)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have w329375 : w369767 (v908891 (v908891 (fun o x => w730715 x o) fun o x => Q' x o) T) := by
    have h := w063112.w523873 w133356
      (((w154686 κ r w.D _).prodCongr (w154686 κ r w.D _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have w439582 : (Fintype.card ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D)) : ℝ) ≤ S := by
    rw [Fintype.card_congr e]
    exact hcard
  have w837062 : H (v908891 (fun o x => X x o) T) ≤ S ^ 2 := by
    refine (w883580.w340130 hU'.1).trans ?_
    have w133564 : Fintype.card ((Fin (0 + 1) × κ → Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → w778835 w.D m)) =
        q₃ ^ Fintype.card (κ × Fin (r + 1) × w.D) := by
      rw [w339513]
      simp only [w778835, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring
    rw [w133564, Nat.cast_pow, Real.log_pow]
    have w308160 : 0 ≤ Real.log (q₃ : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    by_cases w713276 : Nonempty (κ × Fin (r + 1) × w.D)
    · have hl : Real.log (q₃ : ℝ) ≤ S := (w229122 w713276.some).1
      calc (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) * Real.log q₃ ≤ S * S :=
            mul_le_mul hcard hl w308160 (by linarith)
        _ = S ^ 2 := by ring
    · rw [Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 w713276)]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  have hB' : ∀ l : Fin (0 + 1), w760178.Is (v908891 T fun o (x : {x : Fin (0 + 1) × κ // x.1 < l}) => X x o) := by
    intro l
    unfold w036615.Is at w421561 ⊢
    rw [← w421561]
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      exact congrArg Prod.fst h
    · intro h
      refine Prod.ext h (funext fun x => absurd x.2 ?_)
      have h1 : x.1.1 = l := Fin.ext (by have := x.1.1.isLt; have := l.isLt; omega)
      rw [h1]
      exact lt_irrefl _
  have w325487 : ∀ l : Fin (0 + 1), w760178.w490609 fun o (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) => X x o := by
    intro l
    refine ⟨hoff.1.comp (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (w526082 : Fin (r + 1) × w.D) =>
      z (x.1.2, w526082.1) w526082.2), fun a b hab => ?_⟩
    have h := hoff.2 hab
    rw [Setoid.ker_def] at h ⊢
    exact congrArg (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (w526082 : Fin (r + 1) × w.D) =>
      z (x.1.2, w526082.1) w526082.2) h
  have w359813 := w720570 (w.v886128.sys P h7) hS (w619423 P hP) w439582 X hU' w837062 (fun _ => w760178) hB' w325487
    w730715 Q' w329375 (fun x j => hX (x.2, j.1) j.2) w816339 A' (fun i => hA (e i)) ϱ w033741 (fun i μ _ => w041845 (e i) μ)
    (fun _ => 1) φ' (fun _ _ _ _ _ _ _ _ => rfl)
  rw [w519637] at w359813
  simp only [Units.val_one, one_mul] at w359813
  have w266278 : ∀ E : w131897 → (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n),
      w.v886128.v896483 P n A' (fun i o => E o i) = (w.v886128.core P).v133105 (w883580.Cone.v896483 (w.v886128.sys P h7) n A' E) := by
    intro E
    simp only [w883580.w178017.v896483, w883580.Cone.v896483, w883580.w544622]
    congr 1
    funext i
    simp only [w883580.w178017.v439092, dif_pos h7]
  have w346005 : w369767 fun o (ν : κ × Fin (r + 1) × w.D) =>
      w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 :=
    w063112.w523873 w133356.v206528.v206528 w686077
  have w361726 : w369767 fun o (ν : κ × Fin (r + 1) × w.D) =>
      w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o := by
    let Φ : ((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → w778835 w.D m) ≃
        ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → w778835 w.D m) :=
      { toFun := fun z => ((w686077 z.1.1 + Ψ z.2, z.1.2), z.2)
        invFun := fun z => ((w686077.symm (z.1.1 - Ψ z.2), z.1.2), z.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp }
    have h := w063112.w523873 w133356 Φ
    have h2 : w369767 (v908891 (v908891 (fun o (ν : κ × Fin (r + 1) × w.D) =>
        w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        fun o x => Q x o) T) := by
      convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
    exact h2.v206528.v206528
  have L1 : w.v886128.v896483 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o) =
      (w.v886128.core P).v133105 (w883580.Cone.v896483 (w.v886128.sys P h7) n A' fun o i =>
        w816339 (w730715 i.1 o) i.2 + φ' i (T o) (fun j => w816339 (w730715 j.1 o) j.2) fun x => Q' x o) := by
    rw [← w883580.w178017.w186621 w.v886128 P n e hA w361726]
    exact w266278 (fun o i =>
        w816339 (w730715 i.1 o) i.2 + φ' i (T o) (fun j => w816339 (w730715 j.1 o) j.2) fun x => Q' x o)
  have L2 : w.v886128.v896483 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      (w.v886128.core P).v133105 (w883580.Cone.v896483 (w.v886128.sys P h7) n A' fun o i => w816339 (w730715 i.1 o) i.2) := by
    rw [← w883580.w178017.w186621 w.v886128 P n e hA w346005]
    exact w266278 (fun o i => w816339 (w730715 i.1 o) i.2)
  rw [L1, L2]
  show dist (v815277 (w.v886128.A.res P) w760178 ϱ _) _ ≤ _
  rw [← w189320.w660924 (w.v886128.core P) w421561 w420806 ϱ, (w.v886128.core P).w188693.dist_eq]
  exact w359813.trans_eq (by norm_num)

end w920300.v493898.w827452.w034946
